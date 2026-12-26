//! A small CDCL SAT solver, and bounded natural numbers on top of it.
//!
//! [`Solver`] is the textbook conflict-driven loop: two watched literals per
//! clause, first-UIP learning with clause minimisation, activity-ordered
//! decisions with saved phases, Luby restarts, and learnt clauses dropped by
//! literal block distance. It is incremental (clauses may be added between
//! calls, and a call may assume literals) and total: [`Solver::solve`] takes a
//! conflict budget and answers [`Outcome::Unknown`] when it runs out.
//!
//! [`Nat`] is a natural number with a known upper bound in the order
//! encoding: one literal per threshold, `value ≥ 1`, `value ≥ 2`, …. Sums,
//! products and comparisons of such numbers are a few short clauses each
//! while the bounds are small, which is the case the rank search of
//! [`crate::rank`] is in (matrix entries `0..=1` or `0..=2`).
//!
//! Nothing downstream trusts the solver. A model is read back as numbers and
//! re-checked with exact arithmetic by its caller.

use std::ops::Not;

/// A variable or its negation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Lit(u32);

impl Lit {
    #[inline]
    fn new(var: usize, negated: bool) -> Lit {
        Lit((var as u32) << 1 | negated as u32)
    }

    #[inline]
    pub fn var(self) -> usize {
        (self.0 >> 1) as usize
    }

    #[inline]
    pub fn negated(self) -> bool {
        self.0 & 1 == 1
    }

    #[inline]
    fn code(self) -> usize {
        self.0 as usize
    }
}

impl Not for Lit {
    type Output = Lit;
    #[inline]
    fn not(self) -> Lit {
        Lit(self.0 ^ 1)
    }
}

/// What [`Solver::solve`] found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// A model; read it with [`Solver::value`].
    Sat,
    /// No model under the assumptions given.
    Unsat,
    /// The conflict budget ran out.
    Unknown,
}

const NONE: u32 = u32::MAX;
/// High bit of `reason[v]` marks a binary implication whose single other
/// literal is stored directly in the low 31 bits (`reason & CREF_MASK`).
const BIN_FLAG: u32 = 1 << 31;
const CREF_MASK: u32 = !BIN_FLAG;
/// Words before a clause's literals: length, `lbd << 1 | learnt`, activity.
const HDR: usize = 3;

#[derive(Clone, Copy)]
enum Conflict {
    Clause(u32),
    Binary(Lit, Lit),
}

#[derive(Clone, Copy)]
struct Watch {
    cref: u32,
    /// Some other literal of the clause; if it is true the clause is skipped.
    blocker: Lit,
}

/// A CDCL solver over clauses added with [`Solver::add_clause`].
pub struct Solver {
    arena: Vec<u32>,
    arena_tmp: Vec<u32>,
    originals: Vec<u32>,
    num_orig_clauses: usize,
    learnts: Vec<u32>,
    /// `bin_watches[p]`: other literals `q` of binary clauses `(¬p ∨ q)`, visited when `p` becomes true.
    bin_watches: Vec<Vec<Lit>>,
    /// `watches[p]`: clauses of length ≥ 3 watching `¬p`, visited when `p` becomes true.
    watches: Vec<Vec<Watch>>,
    /// Per literal: `1` true, `-1` false, `0` unassigned.
    val: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    activity: Vec<f64>,
    var_inc: f64,
    cla_inc: f32,
    heap: Vec<u32>,
    heap_pos: Vec<u32>,
    phase: Vec<bool>,
    seen: Vec<bool>,
    stack: Vec<Lit>,
    toclear: Vec<Lit>,
    learnt: Vec<Lit>,
    lbd_seen: Vec<u32>,
    lbd_stamp: u32,
    ok: bool,
    model: Vec<bool>,
    max_learnts: usize,
    truth: Option<Lit>,
    /// Conflicts over the solver's whole life.
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
    /// When set, [`Solver::solve`] answers [`Outcome::Unknown`] once this
    /// moment has passed, as it does when the conflict budget runs out. It
    /// looks at the clock every few hundred conflicts.
    pub deadline: Option<std::time::Instant>,
}

impl Default for Solver {
    fn default() -> Self {
        Solver::new()
    }
}

/// The Luby sequence `1, 1, 2, 1, 1, 2, 4, …`, from index `0`.
fn luby(mut i: u64) -> u64 {
    let (mut size, mut seq) = (1u64, 0u32);
    while size < i + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != i {
        size = (size - 1) >> 1;
        seq -= 1;
        i %= size;
    }
    1 << seq
}

impl Solver {
    pub fn new() -> Self {
        Solver {
            arena: Vec::new(),
            arena_tmp: Vec::new(),
            originals: Vec::new(),
            num_orig_clauses: 0,
            learnts: Vec::new(),
            bin_watches: Vec::new(),
            watches: Vec::new(),
            val: Vec::new(),
            level: Vec::new(),
            reason: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            activity: Vec::new(),
            var_inc: 1.0,
            cla_inc: 1.0,
            heap: Vec::new(),
            heap_pos: Vec::new(),
            phase: Vec::new(),
            seen: Vec::new(),
            stack: Vec::new(),
            toclear: Vec::new(),
            learnt: Vec::new(),
            lbd_seen: Vec::new(),
            lbd_stamp: 0,
            ok: true,
            model: Vec::new(),
            max_learnts: 4000,
            truth: None,
            conflicts: 0,
            decisions: 0,
            propagations: 0,
            deadline: None,
        }
    }

    /// Whether the deadline, if any, has passed.
    fn out_of_time(&self) -> bool {
        self.deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
    }

    /// A fresh variable, as its positive literal.
    pub fn new_var(&mut self) -> Lit {
        let v = self.level.len();
        self.bin_watches.push(Vec::new());
        self.bin_watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.val.push(0);
        self.val.push(0);
        self.level.push(0);
        self.reason.push(NONE);
        self.activity.push(0.0);
        let pos = self.heap.len() as u32;
        self.heap.push(v as u32);
        self.heap_pos.push(pos);
        self.phase.push(false);
        self.seen.push(false);
        Lit::new(v, false)
    }

    pub fn num_vars(&self) -> usize {
        self.level.len()
    }

    pub fn num_clauses(&self) -> usize {
        self.num_orig_clauses
    }

    /// Whether the clauses added so far are still possibly satisfiable;
    /// `false` once a contradiction has been derived without assumptions.
    pub fn consistent(&self) -> bool {
        self.ok
    }

    /// The value of `l` if it is settled without any decision.
    pub fn fixed(&self, l: Lit) -> Option<bool> {
        match self.val[l.code()] {
            0 => None,
            v if self.level[l.var()] == 0 => Some(v > 0),
            _ => None,
        }
    }

    /// Have decisions on `l`'s variable try making `l` true first, until a
    /// search assigns it otherwise.
    pub fn prefer(&mut self, l: Lit) {
        self.phase[l.var()] = !l.negated();
    }

    /// Move `l`'s variable ahead in the decision order.
    pub fn prioritize(&mut self, l: Lit) {
        self.bump_var(l.var());
    }

    /// The value of `l` in the model of the last [`Outcome::Sat`].
    pub fn value(&self, l: Lit) -> bool {
        self.model[l.var()] != l.negated()
    }

    // ---- activity heap ----

    fn heap_less(&self, a: u32, b: u32) -> bool {
        self.activity[a as usize] > self.activity[b as usize]
    }

    fn heap_up(&mut self, mut i: usize) {
        let x = self.heap[i];
        while i > 0 {
            let parent = (i - 1) / 2;
            let p = self.heap[parent];
            if !self.heap_less(x, p) {
                break;
            }
            self.heap[i] = p;
            self.heap_pos[p as usize] = i as u32;
            i = parent;
        }
        self.heap[i] = x;
        self.heap_pos[x as usize] = i as u32;
    }

    fn heap_down(&mut self, mut i: usize) {
        let x = self.heap[i];
        let len = self.heap.len();
        loop {
            let mut child = 2 * i + 1;
            if child >= len {
                break;
            }
            if child + 1 < len && self.heap_less(self.heap[child + 1], self.heap[child]) {
                child += 1;
            }
            let c = self.heap[child];
            if !self.heap_less(c, x) {
                break;
            }
            self.heap[i] = c;
            self.heap_pos[c as usize] = i as u32;
            i = child;
        }
        self.heap[i] = x;
        self.heap_pos[x as usize] = i as u32;
    }

    fn heap_insert(&mut self, v: u32) {
        if self.heap_pos[v as usize] != NONE {
            return;
        }
        self.heap.push(v);
        self.heap_pos[v as usize] = (self.heap.len() - 1) as u32;
        self.heap_up(self.heap.len() - 1);
    }

    fn heap_pop(&mut self) -> Option<u32> {
        let top = *self.heap.first()?;
        let last = self.heap.pop().unwrap();
        self.heap_pos[top as usize] = NONE;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.heap_pos[last as usize] = 0;
            self.heap_down(0);
        }
        Some(top)
    }

    fn bump_var(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 {
            for a in self.activity.iter_mut() {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        let pos = self.heap_pos[v];
        if pos != NONE {
            self.heap_up(pos as usize);
        }
    }

    fn bump_clause(&mut self, cref: u32) {
        let i = cref as usize + 2;
        let a = f32::from_bits(self.arena[i]) + self.cla_inc;
        self.arena[i] = a.to_bits();
        if a > 1e20 {
            for &c in &self.learnts {
                let j = c as usize + 2;
                self.arena[j] = (f32::from_bits(self.arena[j]) * 1e-20).to_bits();
            }
            self.cla_inc *= 1e-20;
        }
    }

    // ---- clauses ----

    #[inline]
    fn alloc(&mut self, lits: &[Lit], learnt: bool, lbd: u32) -> u32 {
        let cref = self.arena.len() as u32;
        debug_assert!(cref < BIN_FLAG);
        self.arena.push(lits.len() as u32);
        self.arena.push(lbd << 1 | learnt as u32);
        self.arena.push(0f32.to_bits());
        self.arena.extend(lits.iter().map(|l| l.0));
        cref
    }

    #[inline]
    fn attach(&mut self, cref: u32) {
        let c = cref as usize;
        let base = c + HDR;
        let (a, b) = (Lit(self.arena[base]), Lit(self.arena[base + 1]));
        self.watches[(!a).code()].push(Watch { cref, blocker: b });
        self.watches[(!b).code()].push(Watch { cref, blocker: a });
    }

    #[inline]
    fn attach_binary(&mut self, a: Lit, b: Lit) {
        self.bin_watches[(!a).code()].push(b);
        self.bin_watches[(!b).code()].push(a);
    }

    #[inline]
    fn decision_level(&self) -> usize {
        self.trail_lim.len()
    }

    #[inline(always)]
    fn enqueue(&mut self, l: Lit, reason: u32) {
        debug_assert_eq!(self.val[l.code()], 0);
        let c = l.code();
        // SAFETY: `l` and `!l` have valid literal codes `< self.val.len()`, `l.var() < self.level.len()`.
        unsafe {
            *self.val.get_unchecked_mut(c) = 1;
            *self.val.get_unchecked_mut(c ^ 1) = -1;
            *self.level.get_unchecked_mut(l.var()) = self.trail_lim.len() as u32;
            *self.reason.get_unchecked_mut(l.var()) = reason;
        }
        self.trail.push(l);
    }

    /// Add a clause. Returns `false` once the clauses are contradictory.
    /// Not to be called while a `solve` is running, which nothing outside
    /// this type can do.
    pub fn add_clause(&mut self, lits: &[Lit]) -> bool {
        debug_assert_eq!(self.decision_level(), 0);
        if !self.ok {
            return false;
        }
        // Fast stack path for short clauses (covers >99% of order-encoding clauses).
        if lits.len() <= 8 {
            let mut buf = [Lit(0); 8];
            let mut out_len = 0usize;
            for &l in lits {
                let v = self.val[l.code()];
                if v == 1 {
                    return true;
                }
                if v == -1 {
                    continue;
                }
                let mut dup = false;
                for &prev in &buf[..out_len] {
                    if prev == !l {
                        return true;
                    }
                    if prev == l {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    buf[out_len] = l;
                    out_len += 1;
                }
            }
            match out_len {
                0 => self.ok = false,
                1 => {
                    self.enqueue(buf[0], NONE);
                    self.ok = self.propagate().is_none();
                }
                2 => {
                    self.num_orig_clauses += 1;
                    self.attach_binary(buf[0], buf[1]);
                }
                _ => {
                    self.num_orig_clauses += 1;
                    let cref = self.alloc(&buf[..out_len], false, 0);
                    self.originals.push(cref);
                    self.attach(cref);
                }
            }
            return self.ok;
        }
        let mut c: Vec<Lit> = lits.to_vec();
        c.sort_unstable();
        c.dedup();
        let mut out: Vec<Lit> = Vec::with_capacity(c.len());
        for (i, &l) in c.iter().enumerate() {
            if self.val[l.code()] == 1 || (i > 0 && c[i - 1] == !l) {
                return true;
            }
            if self.val[l.code()] == 0 {
                out.push(l);
            }
        }
        match out.len() {
            0 => self.ok = false,
            1 => {
                self.enqueue(out[0], NONE);
                self.ok = self.propagate().is_none();
            }
            2 => {
                self.num_orig_clauses += 1;
                self.attach_binary(out[0], out[1]);
            }
            _ => {
                self.num_orig_clauses += 1;
                let cref = self.alloc(&out, false, 0);
                self.originals.push(cref);
                self.attach(cref);
            }
        }
        self.ok
    }

    fn propagate(&mut self) -> Option<Conflict> {
        let mut props = 0u64;
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            props += 1;
            let false_lit = !p;
            let val_ptr = self.val.as_mut_ptr();

            // 1. Read-only binary watches first (4 bytes/watch, zero arena reads, zero write-back).
            {
                let bins = &self.bin_watches[p.code()];
                let bins_len = bins.len();
                let bins_ptr = bins.as_ptr();
                let bin_reason = BIN_FLAG | false_lit.0;
                for k in 0..bins_len {
                    // SAFETY: `bins_ptr` is not mutated during `propagate`; `other.code() < val.len()`.
                    unsafe {
                        let other = *bins_ptr.add(k);
                        let vb = *val_ptr.add(other.code());
                        if vb == 1 {
                            continue;
                        }
                        if vb == -1 {
                            self.qhead = self.trail.len();
                            self.propagations += props;
                            return Some(Conflict::Binary(false_lit, other));
                        }
                        *val_ptr.add(other.code()) = 1;
                        *val_ptr.add(other.code() ^ 1) = -1;
                        *self.level.get_unchecked_mut(other.var()) = self.trail_lim.len() as u32;
                        *self.reason.get_unchecked_mut(other.var()) = bin_reason;
                        self.trail.push(other);
                    }
                }
            }

            // 2. Long watches (length ≥ 3).
            if self.watches[p.code()].is_empty() {
                continue;
            }
            let mut ws = std::mem::take(&mut self.watches[p.code()]);
            let ws_len = ws.len();
            let ws_ptr = ws.as_mut_ptr();
            let arena_ptr = self.arena.as_mut_ptr();
            let mut i = 0usize;
            let mut j = 0usize;
            let mut conflict = None;
            while i < ws_len {
                // SAFETY: `i < ws_len`, `j <= i < ws_len`; `val` and `arena` do not reallocate during `propagate`.
                unsafe {
                    let w = *ws_ptr.add(i);
                    i += 1;
                    if *val_ptr.add(w.blocker.code()) == 1 {
                        *ws_ptr.add(j) = w;
                        j += 1;
                        continue;
                    }
                    let c = w.cref as usize;
                    let base = c + HDR;
                    let mut l0 = Lit(*arena_ptr.add(base));
                    let l1 = Lit(*arena_ptr.add(base + 1));
                    if l0 == false_lit {
                        *arena_ptr.add(base) = l1.0;
                        *arena_ptr.add(base + 1) = l0.0;
                        l0 = l1;
                    }
                    let keep = Watch {
                        cref: w.cref,
                        blocker: l0,
                    };
                    let v0 = *val_ptr.add(l0.code());
                    if v0 == 1 {
                        *ws_ptr.add(j) = keep;
                        j += 1;
                        continue;
                    }
                    let len = *arena_ptr.add(c) as usize;
                    let mut moved = false;
                    for k in 2..len {
                        let l = Lit(*arena_ptr.add(base + k));
                        if *val_ptr.add(l.code()) != -1 {
                            *arena_ptr.add(base + 1) = l.0;
                            *arena_ptr.add(base + k) = false_lit.0;
                            self.watches.get_unchecked_mut((!l).code()).push(keep);
                            moved = true;
                            break;
                        }
                    }
                    if moved {
                        continue;
                    }
                    *ws_ptr.add(j) = keep;
                    j += 1;
                    if v0 == -1 {
                        conflict = Some(Conflict::Clause(w.cref));
                        self.qhead = self.trail.len();
                        let rem = ws_len - i;
                        if rem > 0 {
                            std::ptr::copy(ws_ptr.add(i), ws_ptr.add(j), rem);
                            j += rem;
                        }
                        break;
                    } else {
                        self.enqueue(l0, w.cref);
                    }
                }
            }
            ws.truncate(j);
            self.watches[p.code()] = ws;
            if conflict.is_some() {
                self.propagations += props;
                return conflict;
            }
        }
        self.propagations += props;
        None
    }

    fn cancel_until(&mut self, level: usize) {
        if self.decision_level() <= level {
            return;
        }
        let keep = self.trail_lim[level];
        for i in (keep..self.trail.len()).rev() {
            let l = self.trail[i];
            let c = l.code();
            let v = l.var();
            self.val[c] = 0;
            self.val[c ^ 1] = 0;
            self.phase[v] = !l.negated();
            self.heap_insert(v as u32);
        }
        self.trail.truncate(keep);
        self.trail_lim.truncate(level);
        self.qhead = keep;
    }

    /// Whether `p`, a literal of the learnt clause, is implied by the others:
    /// every path back from it through reasons ends in literals already seen.
    fn redundant(&mut self, p: Lit, levels: u64) -> bool {
        self.stack.clear();
        self.stack.push(p);
        let top = self.toclear.len();
        while let Some(q) = self.stack.pop() {
            let r = self.reason[q.var()];
            if (r & BIN_FLAG) != 0 {
                let l = Lit(r & CREF_MASK);
                let v = l.var();
                if self.seen[v] || self.level[v] == 0 {
                    continue;
                }
                if self.reason[v] != NONE && (1u64 << (self.level[v] & 63)) & levels != 0 {
                    self.seen[v] = true;
                    self.stack.push(l);
                    self.toclear.push(l);
                } else {
                    for j in top..self.toclear.len() {
                        self.seen[self.toclear[j].var()] = false;
                    }
                    self.toclear.truncate(top);
                    return false;
                }
                continue;
            }
            let c = r as usize;
            let len = self.arena[c] as usize;
            for k in 1..len {
                let l = Lit(self.arena[c + HDR + k]);
                let v = l.var();
                if self.seen[v] || self.level[v] == 0 {
                    continue;
                }
                if self.reason[v] != NONE && (1u64 << (self.level[v] & 63)) & levels != 0 {
                    self.seen[v] = true;
                    self.stack.push(l);
                    self.toclear.push(l);
                } else {
                    for j in top..self.toclear.len() {
                        self.seen[self.toclear[j].var()] = false;
                    }
                    self.toclear.truncate(top);
                    return false;
                }
            }
        }
        true
    }

    /// First-UIP analysis of a conflict: writes the learnt clause into
    /// `self.learnt` with its asserting literal first, and returns the level
    /// to return to and the clause's block distance.
    fn analyze(&mut self, conflict: Conflict) -> (usize, u32) {
        let mut learnt = std::mem::take(&mut self.learnt);
        learnt.clear();
        learnt.push(Lit(0));
        let mut open = 0usize;
        let mut p: Option<Lit> = None;
        let mut index = self.trail.len();
        let here = self.decision_level() as u32;
        let mut confl = match conflict {
            Conflict::Clause(c) => c,
            Conflict::Binary(a, b) => {
                for q in [a, b] {
                    let v = q.var();
                    if !self.seen[v] && self.level[v] > 0 {
                        self.bump_var(v);
                        self.seen[v] = true;
                        if self.level[v] >= here {
                            open += 1;
                        } else {
                            learnt.push(q);
                        }
                    }
                }
                loop {
                    index -= 1;
                    if self.seen[self.trail[index].var()] {
                        break;
                    }
                }
                let q = self.trail[index];
                p = Some(q);
                let next_confl = self.reason[q.var()];
                self.seen[q.var()] = false;
                open -= 1;
                next_confl
            }
        };
        while p.is_none() || open > 0 {
            if (confl & BIN_FLAG) != 0 {
                let q = Lit(confl & CREF_MASK);
                let v = q.var();
                if !self.seen[v] && self.level[v] > 0 {
                    self.bump_var(v);
                    self.seen[v] = true;
                    if self.level[v] >= here {
                        open += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            } else {
                let c = confl as usize;
                if self.arena[c + 1] & 1 == 1 {
                    self.bump_clause(confl);
                }
                let len = self.arena[c] as usize;
                for k in (p.is_some() as usize)..len {
                    let q = Lit(self.arena[c + HDR + k]);
                    let v = q.var();
                    if !self.seen[v] && self.level[v] > 0 {
                        self.bump_var(v);
                        self.seen[v] = true;
                        if self.level[v] >= here {
                            open += 1;
                        } else {
                            learnt.push(q);
                        }
                    }
                }
            }
            loop {
                index -= 1;
                if self.seen[self.trail[index].var()] {
                    break;
                }
            }
            let q = self.trail[index];
            p = Some(q);
            confl = self.reason[q.var()];
            self.seen[q.var()] = false;
            open -= 1;
        }
        learnt[0] = !p.unwrap();

        self.toclear.clear();
        self.toclear.extend_from_slice(&learnt);
        let levels = learnt[1..]
            .iter()
            .fold(0u64, |acc, l| acc | 1u64 << (self.level[l.var()] & 63));
        let mut j = 1;
        for i in 1..learnt.len() {
            let l = learnt[i];
            if self.reason[l.var()] == NONE || !self.redundant(l, levels) {
                learnt[j] = l;
                j += 1;
            }
        }
        learnt.truncate(j);
        for i in 0..self.toclear.len() {
            self.seen[self.toclear[i].var()] = false;
        }

        let mut back = 0usize;
        if learnt.len() > 1 {
            let mut at = 1;
            let mut best_lvl = self.level[learnt[1].var()];
            for i in 2..learnt.len() {
                let lvl = self.level[learnt[i].var()];
                if lvl > best_lvl {
                    best_lvl = lvl;
                    at = i;
                }
            }
            learnt.swap(1, at);
            back = best_lvl as usize;
        }
        // Block distance: count distinct decision levels with a stamp array.
        let max_lvl = here as usize + 1;
        if self.lbd_seen.len() < max_lvl {
            self.lbd_seen.resize(max_lvl, 0);
        }
        self.lbd_stamp = self.lbd_stamp.wrapping_add(1);
        if self.lbd_stamp == 0 {
            self.lbd_seen.fill(0);
            self.lbd_stamp = 1;
        }
        let stamp = self.lbd_stamp;
        let mut lbd = 0u32;
        for &l in &learnt {
            let lvl = self.level[l.var()] as usize;
            if self.lbd_seen[lvl] != stamp {
                self.lbd_seen[lvl] = stamp;
                lbd += 1;
            }
        }
        self.learnt = learnt;
        (back, lbd)
    }

    /// Drop the less useful half of the learnt clauses and everything the
    /// assignment without decisions already satisfies, then rebuild the
    /// clause store. Only at decision level 0 with propagation complete.
    fn reduce(&mut self) {
        debug_assert_eq!(self.decision_level(), 0);
        let mut order: Vec<(u32, f32, u32)> = self
            .learnts
            .iter()
            .map(|&c| {
                (
                    self.arena[c as usize + 1] >> 1,
                    f32::from_bits(self.arena[c as usize + 2]),
                    c,
                )
            })
            .collect();
        order.sort_unstable_by(|a, b| {
            a.0.cmp(&b.0)
                .then(b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal))
        });
        let half = order.len() / 2;
        for &l in &self.trail {
            self.reason[l.var()] = NONE;
        }
        let mut old = std::mem::take(&mut self.arena);
        self.arena = std::mem::take(&mut self.arena_tmp);
        self.arena.clear();
        for w in self.watches.iter_mut() {
            w.clear();
        }
        let originals = std::mem::take(&mut self.originals);
        self.learnts.clear();
        let mut buf: Vec<Lit> = Vec::new();
        let mut compact = |c: u32, learnt: bool, s: &mut Solver| {
            let c = c as usize;
            let len = old[c] as usize;
            buf.clear();
            for k in 0..len {
                let l = Lit(old[c + HDR + k]);
                match s.val[l.code()] {
                    1 => return,
                    0 => buf.push(l),
                    _ => {}
                }
            }
            if buf.len() < 2 {
                return;
            }
            if buf.len() == 2 {
                s.attach_binary(buf[0], buf[1]);
                return;
            }
            let cref = s.arena.len() as u32;
            s.arena.push(buf.len() as u32);
            s.arena.push(old[c + 1]);
            s.arena.push(old[c + 2]);
            s.arena.extend(buf.iter().map(|l| l.0));
            s.attach(cref);
            if learnt {
                s.learnts.push(cref);
            } else {
                s.originals.push(cref);
            }
        };
        for c in originals {
            compact(c, false, self);
        }
        for (i, &(lbd, _, c)) in order.iter().enumerate() {
            if i < half || lbd <= 2 {
                compact(c, true, self);
            }
        }
        for (p_code, bw) in self.bin_watches.iter_mut().enumerate() {
            if self.val[p_code] != 0 {
                bw.clear();
                continue;
            }
            bw.retain(|&other| self.val[other.code()] == 0);
            if bw.len() > 1 {
                bw.sort_unstable();
                bw.dedup();
            }
        }
        old.clear();
        self.arena_tmp = old;
    }

    /// Search for a model in which every literal of `assumptions` is true,
    /// giving up after `max_conflicts` conflicts. The solver stays usable
    /// whatever the answer: clauses learnt are kept, and more may be added.
    pub fn solve(&mut self, assumptions: &[Lit], max_conflicts: u64) -> Outcome {
        if !self.ok {
            return Outcome::Unsat;
        }
        debug_assert_eq!(self.decision_level(), 0);
        if self.propagate().is_some() {
            self.ok = false;
            return Outcome::Unsat;
        }
        if self.out_of_time() {
            return Outcome::Unknown;
        }
        let limit = self.conflicts.saturating_add(max_conflicts);
        let mut restarts = 0u64;
        let mut until_restart = 100 * luby(0);
        loop {
            if let Some(conflict) = self.propagate() {
                self.conflicts += 1;
                if self.decision_level() == 0 {
                    self.ok = false;
                    return Outcome::Unsat;
                }
                let (back, lbd) = self.analyze(conflict);
                self.cancel_until(back);
                if self.learnt.len() == 1 {
                    let u = self.learnt[0];
                    self.enqueue(u, NONE);
                } else if self.learnt.len() == 2 {
                    let (u, v) = (self.learnt[0], self.learnt[1]);
                    self.attach_binary(u, v);
                    self.enqueue(u, BIN_FLAG | v.0);
                } else {
                    let cref = self.arena.len() as u32;
                    debug_assert!(cref < BIN_FLAG);
                    self.arena.push(self.learnt.len() as u32);
                    self.arena.push(lbd << 1 | 1);
                    self.arena.push(0f32.to_bits());
                    self.arena.extend(self.learnt.iter().map(|l| l.0));
                    self.learnts.push(cref);
                    self.attach(cref);
                    self.bump_clause(cref);
                    let u = self.learnt[0];
                    self.enqueue(u, cref);
                }
                self.var_inc /= 0.95;
                self.cla_inc /= 0.999;
                until_restart = until_restart.saturating_sub(1);
                if self.conflicts >= limit || (self.conflicts & 255 == 0 && self.out_of_time()) {
                    self.cancel_until(0);
                    return Outcome::Unknown;
                }
                continue;
            }
            if self.conflicts >= limit {
                self.cancel_until(0);
                return Outcome::Unknown;
            }
            if until_restart == 0 {
                restarts += 1;
                until_restart = 100 * luby(restarts);
                self.cancel_until(0);
                if self.learnts.len() > self.max_learnts {
                    self.reduce();
                    self.max_learnts += self.max_learnts / 10;
                }
            }
            let mut next: Option<Lit> = None;
            while self.decision_level() < assumptions.len() {
                let p = assumptions[self.decision_level()];
                match self.val[p.code()] {
                    1 => self.trail_lim.push(self.trail.len()),
                    -1 => {
                        self.cancel_until(0);
                        return Outcome::Unsat;
                    }
                    _ => {
                        next = Some(p);
                        break;
                    }
                }
            }
            if next.is_none() {
                while let Some(v) = self.heap_pop() {
                    let l = Lit::new(v as usize, !self.phase[v as usize]);
                    if self.val[l.code()] == 0 {
                        next = Some(l);
                        break;
                    }
                }
            }
            let Some(l) = next else {
                self.model.clear();
                self.model
                    .extend((0..self.num_vars()).map(|v| self.val[2 * v] == 1));
                self.cancel_until(0);
                return Outcome::Sat;
            };
            self.decisions += 1;
            self.trail_lim.push(self.trail.len());
            self.enqueue(l, NONE);
        }
    }
}

const NAT_INLINE: usize = 6;

#[derive(Clone, Debug)]
enum NatRepr {
    Inline { len: u8, buf: [Lit; NAT_INLINE] },
    Heap(Vec<Lit>),
}

/// A natural number of bounded size inside a [`Solver`]: literal `k` says the
/// value is at least `k + 1`, so a value at most `max` takes `max` literals.
#[derive(Clone, Debug)]
pub struct Nat(NatRepr);

impl Default for Nat {
    fn default() -> Self {
        Nat::zero()
    }
}

impl Nat {
    #[inline]
    fn zero() -> Self {
        Nat(NatRepr::Inline {
            len: 0,
            buf: [Lit(0); NAT_INLINE],
        })
    }

    #[inline]
    fn single(l: Lit) -> Self {
        let mut buf = [Lit(0); NAT_INLINE];
        buf[0] = l;
        Nat(NatRepr::Inline { len: 1, buf })
    }

    #[inline]
    fn from_slice(s: &[Lit]) -> Self {
        if s.len() <= NAT_INLINE {
            let mut buf = [Lit(0); NAT_INLINE];
            buf[..s.len()].copy_from_slice(s);
            Nat(NatRepr::Inline {
                len: s.len() as u8,
                buf,
            })
        } else {
            Nat(NatRepr::Heap(s.to_vec()))
        }
    }

    #[inline]
    fn from_vec(v: Vec<Lit>) -> Self {
        if v.len() <= NAT_INLINE {
            Nat::from_slice(&v)
        } else {
            Nat(NatRepr::Heap(v))
        }
    }

    #[inline]
    fn as_slice(&self) -> &[Lit] {
        match &self.0 {
            NatRepr::Inline { len, buf } => &buf[..*len as usize],
            NatRepr::Heap(v) => v,
        }
    }

    /// The largest value the number can take.
    #[inline]
    pub fn max(&self) -> usize {
        match &self.0 {
            NatRepr::Inline { len, .. } => *len as usize,
            NatRepr::Heap(v) => v.len(),
        }
    }

    /// The literal saying the value is at least `k`, for `1 ≤ k ≤ max`.
    #[inline]
    pub fn at_least(&self, k: usize) -> Lit {
        self.as_slice()[k - 1]
    }
}

impl Solver {
    /// A literal that is true in every model.
    pub fn truth(&mut self) -> Lit {
        if let Some(t) = self.truth {
            return t;
        }
        let t = self.new_var();
        self.add_clause(&[t]);
        self.truth = Some(t);
        t
    }

    /// The constant `c`.
    pub fn nat_const(&mut self, c: usize) -> Nat {
        let t = self.truth();
        if c <= NAT_INLINE {
            let mut buf = [t; NAT_INLINE];
            if c == 0 {
                buf = [Lit(0); NAT_INLINE];
            }
            Nat(NatRepr::Inline { len: c as u8, buf })
        } else {
            Nat(NatRepr::Heap(vec![t; c]))
        }
    }

    /// A fresh number in `0..=max`.
    pub fn nat_var(&mut self, max: usize) -> Nat {
        if max <= NAT_INLINE {
            let mut buf = [Lit(0); NAT_INLINE];
            for slot in buf.iter_mut().take(max) {
                *slot = self.new_var();
            }
            self.chain(&buf[..max]);
            Nat(NatRepr::Inline {
                len: max as u8,
                buf,
            })
        } else {
            let v: Vec<Lit> = (0..max).map(|_| self.new_var()).collect();
            self.chain(&v);
            Nat(NatRepr::Heap(v))
        }
    }

    /// `value ≥ k + 1` implies `value ≥ k`.
    fn chain(&mut self, bits: &[Lit]) {
        for k in 1..bits.len() {
            if bits[k] != bits[k - 1] {
                self.add_clause(&[!bits[k], bits[k - 1]]);
            }
        }
    }

    /// `a` as a settled part and a free part: how many leading thresholds are
    /// already true, and the thresholds after them up to the last that is not
    /// already false.
    #[inline]
    fn split<'a>(&self, a: &'a Nat) -> (usize, &'a [Lit]) {
        let slice = a.as_slice();
        let lead = slice
            .iter()
            .take_while(|&&l| self.fixed(l) == Some(true))
            .count();
        let mut end = slice.len();
        while end > lead && self.fixed(slice[end - 1]) == Some(false) {
            end -= 1;
        }
        (lead, &slice[lead..end])
    }

    /// The sum of two numbers.
    pub fn nat_add(&mut self, a: &Nat, b: &Nat) -> Nat {
        let (ca, fa_slice) = self.split(a);
        let (cb, fb_slice) = self.split(b);
        let (x, y) = (fa_slice.len(), fb_slice.len());
        let total_len = ca + cb + x + y;
        if x == 0 || y == 0 {
            let t = self.truth();
            if total_len <= NAT_INLINE {
                let mut buf = [t; NAT_INLINE];
                let mut idx = ca + cb;
                for &l in fa_slice {
                    buf[idx] = l;
                    idx += 1;
                }
                for &l in fb_slice {
                    buf[idx] = l;
                    idx += 1;
                }
                return Nat(NatRepr::Inline {
                    len: total_len as u8,
                    buf,
                });
            }
            let mut out = Vec::with_capacity(total_len);
            out.resize(ca + cb, t);
            out.extend_from_slice(fa_slice);
            out.extend_from_slice(fb_slice);
            return Nat(NatRepr::Heap(out));
        }
        // Fast path for adding two 0/1 free variables.
        if x == 1 && y == 1 {
            let (la, lb) = (fa_slice[0], fb_slice[0]);
            let t = self.truth();
            let (s0, s1) = if la == lb {
                (la, la)
            } else if la == !lb {
                (t, !t)
            } else {
                let s0 = self.new_var();
                let s1 = self.new_var();
                self.add_clause(&[!la, s0]);
                self.add_clause(&[!lb, s0]);
                self.add_clause(&[la, lb, !s0]);
                self.add_clause(&[!la, !lb, s1]);
                self.add_clause(&[la, !s1]);
                self.add_clause(&[lb, !s1]);
                self.add_clause(&[!s1, s0]);
                (s0, s1)
            };
            if la == !lb {
                return self.nat_const(ca + cb + 1);
            }
            if total_len <= NAT_INLINE {
                let mut buf = [t; NAT_INLINE];
                buf[ca + cb] = s0;
                buf[ca + cb + 1] = s1;
                return Nat(NatRepr::Inline {
                    len: total_len as u8,
                    buf,
                });
            }
            let mut out = Vec::with_capacity(total_len);
            out.resize(ca + cb, t);
            out.push(s0);
            out.push(s1);
            return Nat(NatRepr::Heap(out));
        }
        // Copy free slices out only when needed so we can mutate `self`.
        let mut fa_buf = [Lit(0); NAT_INLINE];
        let mut fb_buf = [Lit(0); NAT_INLINE];
        let fa_vec;
        let fb_vec;
        let fa: &[Lit] = if x <= NAT_INLINE {
            fa_buf[..x].copy_from_slice(fa_slice);
            &fa_buf[..x]
        } else {
            fa_vec = fa_slice.to_vec();
            &fa_vec
        };
        let fb: &[Lit] = if y <= NAT_INLINE {
            fb_buf[..y].copy_from_slice(fb_slice);
            &fb_buf[..y]
        } else {
            fb_vec = fb_slice.to_vec();
            &fb_vec
        };
        let t = self.truth();
        let s: Vec<Lit> = (0..x + y).map(|_| self.new_var()).collect();
        let mut clause = [Lit(0); 3];
        for i in 0..=x {
            for j in 0..=y {
                if i + j >= 1 {
                    let mut n = 0;
                    if i >= 1 {
                        clause[n] = !fa[i - 1];
                        n += 1;
                    }
                    if j >= 1 {
                        clause[n] = !fb[j - 1];
                        n += 1;
                    }
                    clause[n] = s[i + j - 1];
                    self.add_clause(&clause[..n + 1]);
                }
                if i + j < x + y {
                    let mut n = 0;
                    if i < x {
                        clause[n] = fa[i];
                        n += 1;
                    }
                    if j < y {
                        clause[n] = fb[j];
                        n += 1;
                    }
                    clause[n] = !s[i + j];
                    self.add_clause(&clause[..n + 1]);
                }
            }
        }
        self.chain(&s);
        if total_len <= NAT_INLINE {
            let mut buf = [t; NAT_INLINE];
            buf[ca + cb..total_len].copy_from_slice(&s);
            Nat(NatRepr::Inline {
                len: total_len as u8,
                buf,
            })
        } else {
            let mut out = Vec::with_capacity(total_len);
            out.resize(ca + cb, t);
            out.extend_from_slice(&s);
            Nat(NatRepr::Heap(out))
        }
    }

    /// The product of two numbers.
    pub fn nat_mul(&mut self, a: &Nat, b: &Nat) -> Nat {
        let (ca, fa) = self.split(a);
        let (cb, fb) = self.split(b);
        // A constant factor repeats the other factor's thresholds.
        if fa.is_empty() || fb.is_empty() {
            let (c, other) = if fa.is_empty() {
                (ca, &b.as_slice()[..cb + fb.len()])
            } else {
                (cb, &a.as_slice()[..ca + fa.len()])
            };
            let len = c * other.len();
            if len == 0 {
                return Nat::zero();
            }
            if len <= NAT_INLINE {
                let mut buf = [Lit(0); NAT_INLINE];
                let mut idx = 0;
                for &l in other {
                    for _ in 0..c {
                        buf[idx] = l;
                        idx += 1;
                    }
                }
                return Nat(NatRepr::Inline {
                    len: len as u8,
                    buf,
                });
            }
            let mut out = Vec::with_capacity(len);
            for &l in other {
                for _ in 0..c {
                    out.push(l);
                }
            }
            return Nat(NatRepr::Heap(out));
        }
        let x = ca + fa.len();
        let y = cb + fb.len();
        // Fast path for multiplying two 0/1 variables (the dominant case in `rank`).
        if x == 1 && y == 1 {
            let (la, lb) = (fa[0], fb[0]);
            if la == lb {
                return Nat::single(la);
            }
            if la == !lb {
                return Nat::zero();
            }
            let v = self.new_var();
            self.add_clause(&[!la, !lb, v]);
            self.add_clause(&[la, !v]);
            self.add_clause(&[lb, !v]);
            return Nat::single(v);
        }
        let a_s = &a.as_slice()[..x];
        let b_s = &b.as_slice()[..y];
        // One variable per product value that can occur.
        let mut values: Vec<usize> = Vec::with_capacity(x * y);
        for i in 1..=x {
            for j in 1..=y {
                values.push(i * j);
            }
        }
        values.sort_unstable();
        values.dedup();
        let vars: Vec<Lit> = values.iter().map(|_| self.new_var()).collect();
        // at[k]: the literal for "product ≥ k", the variable of the least
        // occurring value that is at least k.
        let mut at: Vec<Lit> = Vec::with_capacity(x * y + 1);
        at.push(vars[0]);
        let mut next = 0;
        for k in 1..=x * y {
            while values[next] < k {
                next += 1;
            }
            at.push(vars[next]);
        }
        let mut clause = [Lit(0); 3];
        for i in 0..=x {
            for j in 0..=y {
                if i >= 1 && j >= 1 {
                    self.add_clause(&[!a_s[i - 1], !b_s[j - 1], at[i * j]]);
                }
                // a ≤ i and b ≤ j give product ≤ i·j. With a zero factor the
                // other factor does not matter, so one clause covers the row.
                if i * j < x * y && !(i == 0 && j < y) && !(j == 0 && i < x) {
                    let mut n = 0;
                    if i < x {
                        clause[n] = a_s[i];
                        n += 1;
                    }
                    if j < y {
                        clause[n] = b_s[j];
                        n += 1;
                    }
                    clause[n] = !at[i * j + 1];
                    self.add_clause(&clause[..n + 1]);
                }
            }
        }
        self.chain(&vars);
        Nat::from_vec(at[1..].to_vec())
    }

    /// Require `a ≥ b`.
    pub fn nat_ge(&mut self, a: &Nat, b: &Nat) {
        let a_s = a.as_slice();
        let b_s = b.as_slice();
        for k in 1..=b_s.len() {
            if k <= a_s.len() {
                self.add_clause(&[!b_s[k - 1], a_s[k - 1]]);
            } else {
                self.add_clause(&[!b_s[k - 1]]);
            }
        }
    }

    /// Require `a > b` whenever `cond` is true.
    pub fn nat_gt_if(&mut self, cond: Lit, a: &Nat, b: &Nat) {
        let a_s = a.as_slice();
        let b_s = b.as_slice();
        let mut clause = [Lit(0); 3];
        for k in 0..=b_s.len() {
            let mut n = 1;
            clause[0] = !cond;
            if k >= 1 {
                clause[n] = !b_s[k - 1];
                n += 1;
            }
            if k < a_s.len() {
                clause[n] = a_s[k];
                n += 1;
            }
            self.add_clause(&clause[..n]);
        }
    }

    /// The number's value in the model of the last [`Outcome::Sat`].
    pub fn nat_value(&self, a: &Nat) -> usize {
        a.as_slice().iter().filter(|&&l| self.value(l)).count()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rng(seed: u64) -> impl FnMut() -> u64 {
        let mut s = seed;
        move || {
            s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = s;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
    }

    /// `pigeons` pigeons into `holes` holes, at most one per hole.
    fn pigeonhole(pigeons: usize, holes: usize) -> Solver {
        let mut s = Solver::new();
        let x: Vec<Vec<Lit>> = (0..pigeons)
            .map(|_| (0..holes).map(|_| s.new_var()).collect())
            .collect();
        for row in &x {
            s.add_clause(row);
        }
        for h in 0..holes {
            for p in 0..pigeons {
                for q in 0..p {
                    s.add_clause(&[!x[p][h], !x[q][h]]);
                }
            }
        }
        s
    }

    #[test]
    fn luby_sequence() {
        let got: Vec<u64> = (0..15).map(luby).collect();
        assert_eq!(got, [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]);
    }

    #[test]
    fn small_unsatisfiable_instances() {
        let mut s = Solver::new();
        let a = s.new_var();
        assert!(s.add_clause(&[a]));
        assert!(!s.add_clause(&[!a]));
        assert_eq!(s.solve(&[], 10), Outcome::Unsat);

        // All eight clauses over three variables.
        let mut s = Solver::new();
        let v: Vec<Lit> = (0..3).map(|_| s.new_var()).collect();
        for mask in 0..8u32 {
            let c: Vec<Lit> = (0..3)
                .map(|i| if mask >> i & 1 == 1 { v[i] } else { !v[i] })
                .collect();
            s.add_clause(&c);
        }
        assert_eq!(s.solve(&[], 1000), Outcome::Unsat);

        // An odd cycle of inequalities.
        let mut s = Solver::new();
        let v: Vec<Lit> = (0..7).map(|_| s.new_var()).collect();
        for i in 0..7 {
            let (a, b) = (v[i], v[(i + 1) % 7]);
            s.add_clause(&[a, b]);
            s.add_clause(&[!a, !b]);
        }
        assert_eq!(s.solve(&[], 1000), Outcome::Unsat);

        for holes in 1..=6 {
            assert_eq!(
                pigeonhole(holes + 1, holes).solve(&[], 1_000_000),
                Outcome::Unsat,
                "{holes}"
            );
            let mut fits = pigeonhole(holes, holes);
            assert_eq!(fits.solve(&[], 1_000_000), Outcome::Sat, "{holes}");
        }
    }

    /// A budget too small for the instance gives `Unknown`, and the solver
    /// can be asked again and finish.
    #[test]
    fn budget_makes_the_solver_total() {
        let mut s = pigeonhole(9, 8);
        assert_eq!(s.solve(&[], 50), Outcome::Unknown);
        assert_eq!(s.conflicts, 50);
        assert_eq!(s.solve(&[], 0), Outcome::Unknown);
        assert_eq!(s.solve(&[], 10_000_000), Outcome::Unsat);
        assert!(!s.consistent());
    }

    fn brute(nvars: usize, clauses: &[Vec<(usize, bool)>], forced: &[(usize, bool)]) -> bool {
        (0..1u32 << nvars).any(|mask| {
            let val = |v: usize, neg: bool| (mask >> v & 1 == 1) != neg;
            forced.iter().all(|&(v, neg)| val(v, neg))
                && clauses
                    .iter()
                    .all(|c| c.iter().any(|&(v, neg)| val(v, neg)))
        })
    }

    /// Random instances near the satisfiability threshold agree with
    /// exhaustive search, every model satisfies every clause, and clauses
    /// added after a call and assumptions are respected.
    #[test]
    fn random_instances_agree_with_brute_force() {
        let mut next = rng(11);
        let (mut sat, mut unsat, mut assumed_unsat) = (0, 0, 0);
        for round in 0..600 {
            let nvars = 4 + (next() % 9) as usize;
            let width = 2 + (round % 3) as usize;
            let nclauses = match width {
                2 => nvars + (next() % 4) as usize,
                3 => nvars * 4 + (next() % 5) as usize,
                _ => nvars * 9 + (next() % 9) as usize,
            };
            let mut clauses: Vec<Vec<(usize, bool)>> = Vec::new();
            let mut s = Solver::new();
            let v: Vec<Lit> = (0..nvars).map(|_| s.new_var()).collect();
            let lit = |&(i, neg): &(usize, bool)| if neg { !v[i] } else { v[i] };
            let mut stages = 0;
            while clauses.len() < nclauses {
                // Add clauses in three batches with a solve after each.
                for _ in 0..nclauses.div_ceil(3) {
                    let c: Vec<(usize, bool)> = (0..width)
                        .map(|_| ((next() % nvars as u64) as usize, next() % 2 == 0))
                        .collect();
                    s.add_clause(&c.iter().map(lit).collect::<Vec<_>>());
                    clauses.push(c);
                }
                stages += 1;
                let want = brute(nvars, &clauses, &[]);
                let got = s.solve(&[], 1_000_000);
                assert_eq!(got == Outcome::Sat, want, "round {round} stage {stages}");
                assert_ne!(got, Outcome::Unknown);
                if got == Outcome::Sat {
                    for c in &clauses {
                        assert!(c.iter().any(|x| s.value(lit(x))));
                    }
                    // The same clauses under two assumptions.
                    let forced = [
                        ((next() % nvars as u64) as usize, next() % 2 == 0),
                        (0, next() % 2 == 0),
                    ];
                    let want = brute(nvars, &clauses, &forced);
                    let got = s.solve(&forced.iter().map(lit).collect::<Vec<_>>(), 1_000_000);
                    assert_eq!(got == Outcome::Sat, want, "round {round} assumptions");
                    if got == Outcome::Sat {
                        assert!(forced.iter().all(|x| s.value(lit(x))));
                    } else {
                        assumed_unsat += 1;
                        // Unsatisfiable under assumptions leaves the clauses consistent.
                        assert!(s.consistent());
                    }
                }
            }
            if brute(nvars, &clauses, &[]) {
                sat += 1;
            } else {
                unsat += 1;
            }
        }
        assert!(
            sat > 100 && unsat > 100 && assumed_unsat > 30,
            "{sat} {unsat} {assumed_unsat}"
        );
    }

    /// Larger random 3-SAT, satisfiable by construction: the solver finds a
    /// model through restarts and clause deletion.
    #[test]
    fn planted_instances_are_solved() {
        let mut next = rng(5);
        for _ in 0..5 {
            let nvars = 250;
            let plant: Vec<bool> = (0..nvars).map(|_| next() % 2 == 0).collect();
            let mut s = Solver::new();
            let v: Vec<Lit> = (0..nvars).map(|_| s.new_var()).collect();
            let mut clauses: Vec<Vec<Lit>> = Vec::new();
            while clauses.len() < nvars * 4 {
                let c: Vec<(usize, bool)> = (0..3)
                    .map(|_| ((next() % nvars as u64) as usize, next() % 2 == 0))
                    .collect();
                if c.iter().any(|&(i, neg)| plant[i] != neg) {
                    let c: Vec<Lit> = c
                        .iter()
                        .map(|&(i, neg)| if neg { !v[i] } else { v[i] })
                        .collect();
                    s.add_clause(&c);
                    clauses.push(c);
                }
            }
            assert_eq!(s.solve(&[], 5_000_000), Outcome::Sat);
            for c in &clauses {
                assert!(c.iter().any(|&l| s.value(l)));
            }
        }
    }

    /// Sums, products and comparisons of bounded numbers mean what they say:
    /// with the inputs pinned, the outputs take the arithmetic values, and a
    /// comparison is satisfiable exactly when it holds.
    #[test]
    fn bounded_naturals_compute() {
        for (ma, mb) in [
            (1usize, 1usize),
            (1, 2),
            (2, 2),
            (3, 2),
            (2, 4),
            (4, 4),
            (5, 3),
        ] {
            for va in 0..=ma {
                for vb in 0..=mb {
                    let mut s = Solver::new();
                    let (a, b) = (s.nat_var(ma), s.nat_var(mb));
                    let sum = s.nat_add(&a, &b);
                    let prod = s.nat_mul(&a, &b);
                    let both = s.nat_add(&prod, &sum);
                    let pin = |x: &Nat, v: usize| {
                        (1..=x.max())
                            .map(|k| {
                                if k <= v {
                                    x.at_least(k)
                                } else {
                                    !x.at_least(k)
                                }
                            })
                            .collect::<Vec<_>>()
                    };
                    let mut assume = pin(&a, va);
                    assume.extend(pin(&b, vb));
                    assert_eq!(s.solve(&assume, 10_000), Outcome::Sat);
                    assert_eq!((s.nat_value(&a), s.nat_value(&b)), (va, vb));
                    assert_eq!(s.nat_value(&sum), va + vb);
                    assert_eq!(s.nat_value(&prod), va * vb);
                    assert_eq!(s.nat_value(&both), va * vb + va + vb);
                    // Outputs are functions of the inputs: no other value is allowed.
                    for (out, want) in [(&sum, va + vb), (&prod, va * vb)] {
                        for k in 1..=out.max() {
                            let mut wrong = assume.clone();
                            wrong.push(if k <= want {
                                !out.at_least(k)
                            } else {
                                out.at_least(k)
                            });
                            assert_eq!(
                                s.solve(&wrong, 10_000),
                                Outcome::Unsat,
                                "{ma} {mb} {va} {vb} {k}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn comparisons_hold_exactly_when_true() {
        for (ma, mb) in [(1usize, 1usize), (2, 3), (3, 2), (4, 4)] {
            for va in 0..=ma {
                for vb in 0..=mb {
                    for strict in [false, true] {
                        let mut s = Solver::new();
                        let (a, b) = (s.nat_var(ma), s.nat_var(mb));
                        let cond = s.new_var();
                        if strict {
                            s.nat_gt_if(cond, &a, &b);
                        } else {
                            s.nat_ge(&a, &b);
                        }
                        let mut assume: Vec<Lit> = vec![cond];
                        for (x, v) in [(&a, va), (&b, vb)] {
                            assume.extend((1..=x.max()).map(|k| {
                                if k <= v {
                                    x.at_least(k)
                                } else {
                                    !x.at_least(k)
                                }
                            }));
                        }
                        let want = if strict { va > vb } else { va >= vb };
                        assert_eq!(
                            s.solve(&assume, 10_000) == Outcome::Sat,
                            want,
                            "{va} {vb} {strict}"
                        );
                        // Without the condition a strict comparison asks nothing.
                        if strict {
                            assume[0] = !cond;
                            assert_eq!(s.solve(&assume, 10_000), Outcome::Sat);
                        }
                    }
                }
            }
        }
    }

    /// Constants fold: arithmetic on settled numbers adds no variables, and a
    /// number times a constant or plus a constant is read off the other.
    #[test]
    fn constants_fold() {
        let mut s = Solver::new();
        let three = s.nat_const(3);
        let two = s.nat_const(2);
        let before = s.num_vars();
        let six = s.nat_mul(&three, &two);
        let five = s.nat_add(&three, &two);
        assert_eq!(s.num_vars(), before);
        let x = s.nat_var(2);
        let before = s.num_vars();
        let x3 = s.nat_mul(&x, &three);
        let x_plus = s.nat_add(&x, &two);
        let zero = s.nat_const(0);
        let nothing = s.nat_mul(&x, &zero);
        assert_eq!(s.num_vars(), before);
        assert_eq!(nothing.max(), 0);
        s.add_clause(&[x.at_least(1)]);
        s.add_clause(&[!x.at_least(2)]);
        assert_eq!(s.solve(&[], 100), Outcome::Sat);
        assert_eq!((s.nat_value(&six), s.nat_value(&five)), (6, 5));
        assert_eq!((s.nat_value(&x3), s.nat_value(&x_plus)), (3, 3));
    }

    /// Random small systems of polynomial inequalities over bounded numbers
    /// agree with exhaustive search over the numbers.
    #[test]
    fn inequality_systems_agree_with_brute_force() {
        let mut next = rng(23);
        let (mut sat, mut unsat) = (0, 0);
        for _ in 0..300 {
            let nvars = 3 + (next() % 3) as usize;
            let bound = 1 + (next() % 3) as usize;
            // Each constraint: x·y + z ≥ u·v + c, or the same strictly.
            let cons: Vec<([usize; 5], usize, bool)> = (0..4 + next() % 5)
                .map(|_| {
                    let mut ix = [0usize; 5];
                    for i in ix.iter_mut() {
                        *i = (next() % nvars as u64) as usize;
                    }
                    (ix, (next() % 3) as usize, next() % 2 == 0)
                })
                .collect();
            let holds = |v: &[usize]| {
                cons.iter().all(|&(ix, c, strict)| {
                    let (l, r) = (v[ix[0]] * v[ix[1]] + v[ix[2]], v[ix[3]] * v[ix[4]] + c);
                    if strict {
                        l > r
                    } else {
                        l >= r
                    }
                })
            };
            let mut want = false;
            let mut v = vec![0usize; nvars];
            'all: loop {
                if holds(&v) {
                    want = true;
                    break;
                }
                for x in &mut v[..nvars] {
                    if *x < bound {
                        *x += 1;
                        continue 'all;
                    }
                    *x = 0;
                }
                break;
            }
            let mut s = Solver::new();
            let x: Vec<Nat> = (0..nvars).map(|_| s.nat_var(bound)).collect();
            let t = s.truth();
            for &(ix, c, strict) in &cons {
                let p = s.nat_mul(&x[ix[0]], &x[ix[1]]);
                let l = s.nat_add(&p, &x[ix[2]]);
                let q = s.nat_mul(&x[ix[3]], &x[ix[4]]);
                let k = s.nat_const(c);
                let r = s.nat_add(&q, &k);
                if strict {
                    s.nat_gt_if(t, &l, &r);
                } else {
                    s.nat_ge(&l, &r);
                }
            }
            let got = s.solve(&[], 1_000_000);
            assert_eq!(got == Outcome::Sat, want);
            if got == Outcome::Sat {
                sat += 1;
                let model: Vec<usize> = x.iter().map(|n| s.nat_value(n)).collect();
                assert!(holds(&model), "{model:?}");
            } else {
                unsat += 1;
            }
        }
        assert!(sat > 40 && unsat > 40, "{sat} {unsat}");
    }
}
