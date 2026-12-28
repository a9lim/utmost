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
/// High bit of a watch/reason `cref` marks a binary clause (length 2) whose
/// other literal is stored in `Watch::blocker` / `Solver::reason_lit`.
const BIN_WATCH: u32 = 1 << 31;
/// Second-highest bit of a binary watch/reason marks a learnt binary clause,
/// so `analyze` only touches `arena` for learnt binary clauses.
const LEARNT_WATCH: u32 = 1 << 30;
const CREF_MASK: u32 = (1 << 30) - 1;

#[derive(Clone, Copy)]
enum Conflict {
    Clause(u32),
    Binary { cref: u32, first: Lit, second: Lit },
}

#[derive(Clone, Copy)]
struct Watch {
    /// For binary clauses: `cref | BIN_WATCH | (LEARNT_WATCH if learnt)`.
    /// For length ≥ 3 clauses: `cref` (pointing to `(len << 1) | learnt` in `arena`).
    cref: u32,
    /// Some other literal of the clause; for binary clauses, always the other literal.
    blocker: Lit,
}

/// Compact 16-byte watch list (power-of-2 stride for literal indexing; 4 per cache line).
struct WatchList {
    ptr: *mut Watch,
    len: u32,
    cap: u32,
}

impl WatchList {
    #[inline]
    fn new() -> Self {
        WatchList {
            ptr: std::ptr::NonNull::<Watch>::dangling().as_ptr(),
            len: 0,
            cap: 0,
        }
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.len = 0;
    }

    #[inline(always)]
    fn push(&mut self, w: Watch) {
        if self.len < self.cap {
            // SAFETY: `self.len < self.cap`, `self.ptr` is allocated for `self.cap` elements.
            unsafe {
                *self.ptr.add(self.len as usize) = w;
            }
            self.len += 1;
        } else {
            self.grow_and_push(w);
        }
    }

    #[cold]
    #[inline(never)]
    fn grow_and_push(&mut self, w: Watch) {
        let new_cap = if self.cap == 0 {
            4u32
        } else {
            self.cap.checked_mul(2).expect("watch list overflow")
        };
        let new_layout =
            std::alloc::Layout::array::<Watch>(new_cap as usize).expect("watch layout");
        let new_ptr = if self.cap == 0 {
            // SAFETY: `new_cap > 0`, non-zero size layout.
            unsafe { std::alloc::alloc(new_layout) as *mut Watch }
        } else {
            let old_layout =
                std::alloc::Layout::array::<Watch>(self.cap as usize).expect("watch layout");
            // SAFETY: `self.ptr` was allocated with `old_layout`.
            unsafe {
                std::alloc::realloc(self.ptr as *mut u8, old_layout, new_layout.size())
                    as *mut Watch
            }
        };
        if new_ptr.is_null() {
            std::alloc::handle_alloc_error(new_layout);
        }
        self.ptr = new_ptr;
        self.cap = new_cap;
        unsafe {
            *self.ptr.add(self.len as usize) = w;
        }
        self.len += 1;
    }
}

impl Drop for WatchList {
    fn drop(&mut self) {
        if self.cap != 0 {
            let layout =
                std::alloc::Layout::array::<Watch>(self.cap as usize).expect("watch layout");
            // SAFETY: `self.ptr` was allocated with `layout`.
            unsafe {
                std::alloc::dealloc(self.ptr as *mut u8, layout);
            }
        }
    }
}

// SAFETY: `WatchList` exclusively owns its heap buffer of `Copy` `Watch` values.
unsafe impl Send for WatchList {}
unsafe impl Sync for WatchList {}

/// A CDCL solver over clauses added with [`Solver::add_clause`].
pub struct Solver {
    /// Flat clause store.
    /// - Original clause at `c`: `arena[c] = len << 1`, literals at `arena[c + 1 .. c + 1 + len]`.
    /// - Learnt clause at `c`: `arena[c - 2] = lbd`, `arena[c - 1] = activity.to_bits()`,
    ///   `arena[c] = (len << 1) | 1`, literals at `arena[c + 1 .. c + 1 + len]`.
    arena: Vec<u32>,
    arena_tmp: Vec<u32>,
    originals: Vec<u32>,
    learnts: Vec<u32>,
    /// `watches[p]`: clauses watching `¬p`, visited when `p` becomes true.
    watches: Vec<WatchList>,
    /// Per literal: `1` true, `-1` false, `0` unassigned.
    val: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    /// For variables implied by a binary clause (`reason[v] & BIN_WATCH != 0`),
    /// the falsified literal that triggered the implication.
    reason_lit: Vec<Lit>,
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
    add_buf: Vec<Lit>,
    reduce_order: Vec<(u32, f32, u32)>,
    reduce_buf: Vec<Lit>,
    conflict: Conflict,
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
            learnts: Vec::new(),
            watches: Vec::new(),
            val: Vec::new(),
            level: Vec::new(),
            reason: Vec::new(),
            reason_lit: Vec::new(),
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
            add_buf: Vec::new(),
            reduce_order: Vec::new(),
            reduce_buf: Vec::new(),
            conflict: Conflict::Clause(NONE),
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
    #[inline]
    fn out_of_time(&self) -> bool {
        self.deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
    }

    /// A fresh variable, as its positive literal.
    pub fn new_var(&mut self) -> Lit {
        let v = self.level.len();
        self.watches.push(WatchList::new());
        self.watches.push(WatchList::new());
        self.val.push(0);
        self.val.push(0);
        self.level.push(0);
        self.reason.push(NONE);
        self.reason_lit.push(Lit(0));
        self.activity.push(0.0);
        // All existing activities are >= 0.0, so a new variable with activity 0.0
        // never bubbles above its parent in the max-heap.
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
        self.originals.len()
    }

    /// Whether the clauses added so far are still possibly satisfiable;
    /// `false` once a contradiction has been derived without assumptions.
    pub fn consistent(&self) -> bool {
        self.ok
    }

    /// The value of `l` if it is settled without any decision.
    #[inline]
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
    #[inline]
    pub fn value(&self, l: Lit) -> bool {
        self.model[l.var()] != l.negated()
    }

    // ---- activity heap ----

    #[inline]
    fn heap_up(&mut self, mut i: usize) {
        let heap = self.heap.as_mut_ptr();
        let pos = self.heap_pos.as_mut_ptr();
        let act = self.activity.as_ptr();
        // SAFETY: `i < self.heap.len()`, every heap entry `< self.activity.len() == self.heap_pos.len()`.
        unsafe {
            let x = *heap.add(i);
            let ax = *act.add(x as usize);
            while i > 0 {
                let parent = (i - 1) >> 1;
                let p = *heap.add(parent);
                if ax <= *act.add(p as usize) {
                    break;
                }
                *heap.add(i) = p;
                *pos.add(p as usize) = i as u32;
                i = parent;
            }
            *heap.add(i) = x;
            *pos.add(x as usize) = i as u32;
        }
    }

    #[inline]
    fn heap_down(&mut self, mut i: usize) {
        let len = self.heap.len();
        let heap = self.heap.as_mut_ptr();
        let pos = self.heap_pos.as_mut_ptr();
        let act = self.activity.as_ptr();
        // SAFETY: `i < len`, every heap entry `< self.activity.len() == self.heap_pos.len()`.
        unsafe {
            let x = *heap.add(i);
            let ax = *act.add(x as usize);
            loop {
                let mut child = (i << 1) + 1;
                if child >= len {
                    break;
                }
                let mut c = *heap.add(child);
                let mut ac = *act.add(c as usize);
                if child + 1 < len {
                    let r = *heap.add(child + 1);
                    let ar = *act.add(r as usize);
                    if ar > ac {
                        child += 1;
                        c = r;
                        ac = ar;
                    }
                }
                if ac <= ax {
                    break;
                }
                *heap.add(i) = c;
                *pos.add(c as usize) = i as u32;
                i = child;
            }
            *heap.add(i) = x;
            *pos.add(x as usize) = i as u32;
        }
    }

    #[inline]
    fn heap_insert(&mut self, v: u32) {
        // SAFETY: `v < self.heap_pos.len()`.
        unsafe {
            if *self.heap_pos.get_unchecked(v as usize) != NONE {
                return;
            }
            let idx = self.heap.len();
            self.heap.push(v);
            *self.heap_pos.get_unchecked_mut(v as usize) = idx as u32;
            self.heap_up(idx);
        }
    }

    #[inline]
    fn heap_pop(&mut self) -> Option<u32> {
        let len = self.heap.len();
        if len == 0 {
            return None;
        }
        // SAFETY: `len > 0`, every heap entry `< self.heap_pos.len()`.
        unsafe {
            let top = *self.heap.get_unchecked(0);
            let last = *self.heap.get_unchecked(len - 1);
            self.heap.set_len(len - 1);
            *self.heap_pos.get_unchecked_mut(top as usize) = NONE;
            if len > 1 {
                *self.heap.get_unchecked_mut(0) = last;
                *self.heap_pos.get_unchecked_mut(last as usize) = 0;
                self.heap_down(0);
            }
            Some(top)
        }
    }

    #[inline]
    fn bump_var(&mut self, v: usize) {
        // SAFETY: `v < self.activity.len() == self.heap_pos.len()`.
        let new_a = unsafe {
            let a = self.activity.get_unchecked_mut(v);
            *a += self.var_inc;
            *a
        };
        if new_a > 1e100 {
            for a in self.activity.iter_mut() {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        let pos = unsafe { *self.heap_pos.get_unchecked(v) };
        if pos != NONE {
            self.heap_up(pos as usize);
        }
    }

    #[inline]
    fn bump_clause(&mut self, cref: u32) {
        let i = cref as usize - 1;
        let a = f32::from_bits(self.arena[i]) + self.cla_inc;
        self.arena[i] = a.to_bits();
        if a > 1e20 {
            for &c in &self.learnts {
                let j = c as usize - 1;
                self.arena[j] = (f32::from_bits(self.arena[j]) * 1e-20).to_bits();
            }
            self.cla_inc *= 1e-20;
        }
    }

    // ---- clauses ----

    #[inline]
    fn alloc(&mut self, lits: &[Lit], learnt: bool, lbd: u32) -> u32 {
        if learnt {
            self.arena.push(lbd);
            self.arena.push(0f32.to_bits());
        }
        let cref = self.arena.len() as u32;
        debug_assert!(cref <= CREF_MASK);
        self.arena.push(((lits.len() as u32) << 1) | learnt as u32);
        self.arena.extend(lits.iter().map(|l| l.0));
        cref
    }

    #[inline]
    fn attach(&mut self, cref: u32) {
        let c = cref as usize;
        let hdr = self.arena[c];
        let len = hdr >> 1;
        let a = Lit(self.arena[c + 1]);
        let b = Lit(self.arena[c + 2]);
        let tagged = if len == 2 {
            cref | BIN_WATCH | if (hdr & 1) != 0 { LEARNT_WATCH } else { 0 }
        } else {
            cref
        };
        self.watches[(!a).code()].push(Watch {
            cref: tagged,
            blocker: b,
        });
        self.watches[(!b).code()].push(Watch {
            cref: tagged,
            blocker: a,
        });
    }

    #[inline]
    fn decision_level(&self) -> usize {
        self.trail_lim.len()
    }

    #[inline(always)]
    fn enqueue(&mut self, l: Lit, reason: u32) {
        debug_assert_eq!(self.val[l.code()], 0);
        let c = l.code();
        // SAFETY: `c < self.val.len()`, `l.var() < self.level.len()`.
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
        // Fast stack path for short clauses (preserves exact sorted, deduped literal order).
        if lits.len() <= 8 {
            let mut c = [Lit(0); 8];
            let n = lits.len();
            c[..n].copy_from_slice(lits);
            // Insertion sort into ascending `Lit` order (identical to `sort_unstable`).
            for i in 1..n {
                let x = c[i];
                let mut j = i;
                while j > 0 && c[j - 1] > x {
                    c[j] = c[j - 1];
                    j -= 1;
                }
                c[j] = x;
            }
            let mut out = [Lit(0); 8];
            let mut out_len = 0usize;
            let mut prev = Lit(u32::MAX);
            for &l in &c[..n] {
                if l == prev {
                    continue;
                }
                if self.val[l.code()] == 1 || (prev != Lit(u32::MAX) && prev == !l) {
                    return true;
                }
                prev = l;
                if self.val[l.code()] == 0 {
                    out[out_len] = l;
                    out_len += 1;
                }
            }
            match out_len {
                0 => self.ok = false,
                1 => {
                    self.enqueue(out[0], NONE);
                    self.ok = !self.propagate();
                }
                _ => {
                    let cref = self.alloc(&out[..out_len], false, 0);
                    self.originals.push(cref);
                    self.attach(cref);
                }
            }
            return self.ok;
        }

        let mut c = std::mem::take(&mut self.add_buf);
        c.clear();
        c.extend_from_slice(lits);
        c.sort_unstable();
        c.dedup();
        let mut out_len = 0usize;
        let mut taut = false;
        for i in 0..c.len() {
            let l = c[i];
            if self.val[l.code()] == 1 || (i > 0 && c[i - 1] == !l) {
                taut = true;
                break;
            }
            if self.val[l.code()] == 0 {
                c[out_len] = l;
                out_len += 1;
            }
        }
        if !taut {
            match out_len {
                0 => self.ok = false,
                1 => {
                    let u = c[0];
                    self.add_buf = c;
                    self.enqueue(u, NONE);
                    self.ok = !self.propagate();
                    return self.ok;
                }
                _ => {
                    let cref = self.alloc(&c[..out_len], false, 0);
                    self.originals.push(cref);
                    self.attach(cref);
                }
            }
        }
        self.add_buf = c;
        self.ok
    }

    /// Propagate all enqueued literals. Returns `true` on conflict (stored in `self.conflict`).
    fn propagate(&mut self) -> bool {
        let nvars = self.level.len();
        if self.trail.capacity() < nvars {
            self.trail.reserve(nvars - self.trail.len());
        }
        let mut props = 0u64;
        let val_ptr = self.val.as_mut_ptr();
        let level_ptr = self.level.as_mut_ptr();
        let reason_ptr = self.reason.as_mut_ptr();
        let reason_lit_ptr = self.reason_lit.as_mut_ptr();
        let arena_ptr = self.arena.as_mut_ptr();
        let watches_ptr = self.watches.as_mut_ptr();
        let trail_ptr = self.trail.as_mut_ptr();
        let mut trail_len = self.trail.len();
        let mut qhead = self.qhead;
        let cur_level = self.trail_lim.len() as u32;

        while qhead < trail_len {
            // SAFETY: `qhead < trail_len <= nvars <= self.trail.capacity()`.
            let p = unsafe { *trail_ptr.add(qhead) };
            qhead += 1;
            props += 1;
            let p_code = p.code();
            let ws_vec = unsafe { watches_ptr.add(p_code) };
            let ws_len = unsafe { (*ws_vec).len as usize };
            if ws_len == 0 {
                continue;
            }
            let ws_ptr = unsafe { (*ws_vec).ptr };
            let ws_end = unsafe { ws_ptr.add(ws_len) };
            let false_lit = !p;
            let mut cur = ws_ptr;

            // Phase 1: read-only prefix while no watch has been moved out of `ws`.
            while cur < ws_end {
                // SAFETY: `cur < ws_end`, all literals/crefs are in bounds.
                unsafe {
                    let w = *cur;
                    let bv = *val_ptr.add(w.blocker.code());
                    if bv == 1 {
                        cur = cur.add(1);
                        continue;
                    }
                    if (w.cref & BIN_WATCH) != 0 {
                        if bv == -1 {
                            self.conflict = Conflict::Binary {
                                cref: w.cref,
                                first: w.blocker,
                                second: false_lit,
                            };
                            self.trail.set_len(trail_len);
                            self.qhead = trail_len;
                            self.propagations += props;
                            return true;
                        }
                        let fc = w.blocker.code();
                        let fv = w.blocker.var();
                        *val_ptr.add(fc) = 1;
                        *val_ptr.add(fc ^ 1) = -1;
                        *level_ptr.add(fv) = cur_level;
                        *reason_ptr.add(fv) = w.cref;
                        *reason_lit_ptr.add(fv) = false_lit;
                        *trail_ptr.add(trail_len) = w.blocker;
                        trail_len += 1;
                        cur = cur.add(1);
                        continue;
                    }
                    let c_ptr = arena_ptr.add(w.cref as usize);
                    let l0 = *c_ptr.add(1);
                    let first = if l0 == false_lit.0 {
                        let l1 = *c_ptr.add(2);
                        *c_ptr.add(1) = l1;
                        *c_ptr.add(2) = l0;
                        Lit(l1)
                    } else {
                        Lit(l0)
                    };
                    let fv = *val_ptr.add(first.code());
                    if fv == 1 {
                        if first != w.blocker {
                            (*cur).blocker = first;
                        }
                        cur = cur.add(1);
                        continue;
                    }
                    let len = (*c_ptr >> 1) as usize;
                    debug_assert!(len >= 3);
                    let mut l_ptr = c_ptr.add(3);
                    let l_end = c_ptr.add(1 + len);
                    let mut moved = false;
                    loop {
                        let lk = *l_ptr;
                        if *val_ptr.add(lk as usize) != -1 {
                            *c_ptr.add(2) = lk;
                            *l_ptr = false_lit.0;
                            // SAFETY: `lk != false_lit`, so `(lk ^ 1) != p_code`.
                            (*watches_ptr.add((lk ^ 1) as usize)).push(Watch {
                                cref: w.cref,
                                blocker: first,
                            });
                            moved = true;
                            break;
                        }
                        l_ptr = l_ptr.add(1);
                        if l_ptr == l_end {
                            break;
                        }
                    }
                    if moved {
                        break;
                    }
                    if first != w.blocker {
                        (*cur).blocker = first;
                    }
                    if fv == -1 {
                        self.conflict = Conflict::Clause(w.cref);
                        self.trail.set_len(trail_len);
                        self.qhead = trail_len;
                        self.propagations += props;
                        return true;
                    }
                    let fc = first.code();
                    let var = first.var();
                    *val_ptr.add(fc) = 1;
                    *val_ptr.add(fc ^ 1) = -1;
                    *level_ptr.add(var) = cur_level;
                    *reason_ptr.add(var) = w.cref;
                    *trail_ptr.add(trail_len) = first;
                    trail_len += 1;
                    cur = cur.add(1);
                }
            }

            if cur == ws_end {
                continue;
            }

            // Phase 2: compacting loop after the watch at `cur` moved.
            let mut out = cur;
            cur = unsafe { cur.add(1) };
            while cur < ws_end {
                // SAFETY: `cur < ws_end`, `out < cur`, all literals/crefs are in bounds.
                unsafe {
                    let w = *cur;
                    cur = cur.add(1);
                    let bv = *val_ptr.add(w.blocker.code());
                    if bv == 1 {
                        *out = w;
                        out = out.add(1);
                        continue;
                    }
                    if (w.cref & BIN_WATCH) != 0 {
                        *out = w;
                        out = out.add(1);
                        if bv == -1 {
                            self.conflict = Conflict::Binary {
                                cref: w.cref,
                                first: w.blocker,
                                second: false_lit,
                            };
                            let rem = ws_end.offset_from(cur) as usize;
                            if rem > 0 {
                                std::ptr::copy(cur, out, rem);
                                out = out.add(rem);
                            }
                            (*ws_vec).len = out.offset_from(ws_ptr) as u32;
                            self.trail.set_len(trail_len);
                            self.qhead = trail_len;
                            self.propagations += props;
                            return true;
                        }
                        let fc = w.blocker.code();
                        let fv = w.blocker.var();
                        *val_ptr.add(fc) = 1;
                        *val_ptr.add(fc ^ 1) = -1;
                        *level_ptr.add(fv) = cur_level;
                        *reason_ptr.add(fv) = w.cref;
                        *reason_lit_ptr.add(fv) = false_lit;
                        *trail_ptr.add(trail_len) = w.blocker;
                        trail_len += 1;
                        continue;
                    }
                    let c_ptr = arena_ptr.add(w.cref as usize);
                    let l0 = *c_ptr.add(1);
                    let first = if l0 == false_lit.0 {
                        let l1 = *c_ptr.add(2);
                        *c_ptr.add(1) = l1;
                        *c_ptr.add(2) = l0;
                        Lit(l1)
                    } else {
                        Lit(l0)
                    };
                    let keep = Watch {
                        cref: w.cref,
                        blocker: first,
                    };
                    let fv = *val_ptr.add(first.code());
                    if fv == 1 {
                        *out = keep;
                        out = out.add(1);
                        continue;
                    }
                    let len = (*c_ptr >> 1) as usize;
                    debug_assert!(len >= 3);
                    let mut l_ptr = c_ptr.add(3);
                    let l_end = c_ptr.add(1 + len);
                    let mut moved = false;
                    loop {
                        let lk = *l_ptr;
                        if *val_ptr.add(lk as usize) != -1 {
                            *c_ptr.add(2) = lk;
                            *l_ptr = false_lit.0;
                            // SAFETY: `lk != false_lit`, so `(lk ^ 1) != p_code`.
                            (*watches_ptr.add((lk ^ 1) as usize)).push(keep);
                            moved = true;
                            break;
                        }
                        l_ptr = l_ptr.add(1);
                        if l_ptr == l_end {
                            break;
                        }
                    }
                    if moved {
                        continue;
                    }
                    *out = keep;
                    out = out.add(1);
                    if fv == -1 {
                        self.conflict = Conflict::Clause(w.cref);
                        let rem = ws_end.offset_from(cur) as usize;
                        if rem > 0 {
                            std::ptr::copy(cur, out, rem);
                            out = out.add(rem);
                        }
                        (*ws_vec).len = out.offset_from(ws_ptr) as u32;
                        self.trail.set_len(trail_len);
                        self.qhead = trail_len;
                        self.propagations += props;
                        return true;
                    }
                    let fc = first.code();
                    let var = first.var();
                    *val_ptr.add(fc) = 1;
                    *val_ptr.add(fc ^ 1) = -1;
                    *level_ptr.add(var) = cur_level;
                    *reason_ptr.add(var) = w.cref;
                    *trail_ptr.add(trail_len) = first;
                    trail_len += 1;
                }
            }
            unsafe {
                (*ws_vec).len = out.offset_from(ws_ptr) as u32;
            }
        }
        unsafe {
            self.trail.set_len(trail_len);
        }
        self.qhead = qhead;
        self.propagations += props;
        false
    }

    fn cancel_until(&mut self, level: usize) {
        if self.trail_lim.len() <= level {
            return;
        }
        let keep = self.trail_lim[level];
        let mut i = self.trail.len();
        while i > keep {
            i -= 1;
            // SAFETY: `i < self.trail.len()`, literal and var indices are valid.
            let v = unsafe {
                let l = *self.trail.get_unchecked(i);
                let c = l.code();
                let v = l.var();
                *self.val.get_unchecked_mut(c) = 0;
                *self.val.get_unchecked_mut(c ^ 1) = 0;
                *self.phase.get_unchecked_mut(v) = !l.negated();
                v as u32
            };
            self.heap_insert(v);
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
            let r = unsafe { *self.reason.get_unchecked(q.var()) };
            debug_assert_ne!(r, NONE);
            if (r & BIN_WATCH) != 0 {
                let l = unsafe { *self.reason_lit.get_unchecked(q.var()) };
                let v = l.var();
                unsafe {
                    if *self.seen.get_unchecked(v) || *self.level.get_unchecked(v) == 0 {
                        continue;
                    }
                    if *self.reason.get_unchecked(v) != NONE
                        && (1u64 << (*self.level.get_unchecked(v) & 63)) & levels != 0
                    {
                        *self.seen.get_unchecked_mut(v) = true;
                        self.stack.push(l);
                        self.toclear.push(l);
                    } else {
                        for j in top..self.toclear.len() {
                            *self
                                .seen
                                .get_unchecked_mut(self.toclear.get_unchecked(j).var()) = false;
                        }
                        self.toclear.truncate(top);
                        return false;
                    }
                }
                continue;
            }
            let c = r as usize;
            let len = (unsafe { *self.arena.get_unchecked(c) } >> 1) as usize;
            for k in 1..len {
                let l = Lit(unsafe { *self.arena.get_unchecked(c + 1 + k) });
                let v = l.var();
                unsafe {
                    if *self.seen.get_unchecked(v) || *self.level.get_unchecked(v) == 0 {
                        continue;
                    }
                    if *self.reason.get_unchecked(v) != NONE
                        && (1u64 << (*self.level.get_unchecked(v) & 63)) & levels != 0
                    {
                        *self.seen.get_unchecked_mut(v) = true;
                        self.stack.push(l);
                        self.toclear.push(l);
                    } else {
                        for j in top..self.toclear.len() {
                            *self
                                .seen
                                .get_unchecked_mut(self.toclear.get_unchecked(j).var()) = false;
                        }
                        self.toclear.truncate(top);
                        return false;
                    }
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
            Conflict::Binary {
                cref,
                first,
                second,
            } => {
                if (cref & LEARNT_WATCH) != 0 {
                    self.bump_clause(cref & CREF_MASK);
                }
                for q in [first, second] {
                    let v = q.var();
                    // SAFETY: `v < num_vars`.
                    let (is_seen, lvl) =
                        unsafe { (*self.seen.get_unchecked(v), *self.level.get_unchecked(v)) };
                    if !is_seen && lvl > 0 {
                        self.bump_var(v);
                        unsafe { *self.seen.get_unchecked_mut(v) = true };
                        if lvl >= here {
                            open += 1;
                        } else {
                            learnt.push(q);
                        }
                    }
                }
                loop {
                    index -= 1;
                    let tv = unsafe { self.trail.get_unchecked(index).var() };
                    if unsafe { *self.seen.get_unchecked(tv) } {
                        break;
                    }
                }
                let q = unsafe { *self.trail.get_unchecked(index) };
                p = Some(q);
                let qv = q.var();
                let next_confl = unsafe { *self.reason.get_unchecked(qv) };
                unsafe { *self.seen.get_unchecked_mut(qv) = false };
                open -= 1;
                next_confl
            }
        };

        while p.is_none() || open > 0 {
            if let (Some(prev_p), true) = (p, (confl & BIN_WATCH) != 0) {
                if (confl & LEARNT_WATCH) != 0 {
                    self.bump_clause(confl & CREF_MASK);
                }
                let q = unsafe { *self.reason_lit.get_unchecked(prev_p.var()) };
                let v = q.var();
                let (is_seen, lvl) =
                    unsafe { (*self.seen.get_unchecked(v), *self.level.get_unchecked(v)) };
                if !is_seen && lvl > 0 {
                    self.bump_var(v);
                    unsafe { *self.seen.get_unchecked_mut(v) = true };
                    if lvl >= here {
                        open += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            } else {
                let c = confl as usize;
                let hdr = unsafe { *self.arena.get_unchecked(c) };
                if (hdr & 1) != 0 {
                    self.bump_clause(confl);
                }
                let len = (hdr >> 1) as usize;
                for k in (p.is_some() as usize)..len {
                    let q = Lit(unsafe { *self.arena.get_unchecked(c + 1 + k) });
                    let v = q.var();
                    let (is_seen, lvl) =
                        unsafe { (*self.seen.get_unchecked(v), *self.level.get_unchecked(v)) };
                    if !is_seen && lvl > 0 {
                        self.bump_var(v);
                        unsafe { *self.seen.get_unchecked_mut(v) = true };
                        if lvl >= here {
                            open += 1;
                        } else {
                            learnt.push(q);
                        }
                    }
                }
            }
            loop {
                index -= 1;
                let tv = unsafe { self.trail.get_unchecked(index).var() };
                if unsafe { *self.seen.get_unchecked(tv) } {
                    break;
                }
            }
            let q = unsafe { *self.trail.get_unchecked(index) };
            p = Some(q);
            let qv = q.var();
            confl = unsafe { *self.reason.get_unchecked(qv) };
            unsafe { *self.seen.get_unchecked_mut(qv) = false };
            open -= 1;
        }
        learnt[0] = !p.unwrap();

        self.toclear.clear();
        self.toclear.extend_from_slice(&learnt);
        let levels = learnt[1..].iter().fold(0u64, |acc, l| {
            acc | 1u64 << (unsafe { *self.level.get_unchecked(l.var()) } & 63)
        });
        let mut j = 1;
        for i in 1..learnt.len() {
            let l = learnt[i];
            if unsafe { *self.reason.get_unchecked(l.var()) } == NONE || !self.redundant(l, levels)
            {
                learnt[j] = l;
                j += 1;
            }
        }
        learnt.truncate(j);
        for i in 0..self.toclear.len() {
            unsafe {
                *self
                    .seen
                    .get_unchecked_mut(self.toclear.get_unchecked(i).var()) = false
            };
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
        let mut order = std::mem::take(&mut self.reduce_order);
        order.clear();
        order.extend(self.learnts.iter().map(|&c| {
            let ci = c as usize;
            (self.arena[ci - 2], f32::from_bits(self.arena[ci - 1]), c)
        }));
        // Stable sort preserves exact tie-breaking order of the clause DB.
        order.sort_by(|a, b| {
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
        let mut buf = std::mem::take(&mut self.reduce_buf);

        for c in originals {
            let c = c as usize;
            let len = (old[c] >> 1) as usize;
            buf.clear();
            let mut satisfied = false;
            for k in 0..len {
                let l = Lit(old[c + 1 + k]);
                match self.val[l.code()] {
                    1 => {
                        satisfied = true;
                        break;
                    }
                    0 => buf.push(l),
                    _ => {}
                }
            }
            if satisfied || buf.len() < 2 {
                continue;
            }
            let cref = self.arena.len() as u32;
            self.arena.push((buf.len() as u32) << 1);
            self.arena.extend(buf.iter().map(|l| l.0));
            self.attach(cref);
            self.originals.push(cref);
        }

        for (i, &(lbd, _, c)) in order.iter().enumerate() {
            if i >= half && lbd > 2 {
                continue;
            }
            let c = c as usize;
            let len = (old[c] >> 1) as usize;
            buf.clear();
            let mut satisfied = false;
            for k in 0..len {
                let l = Lit(old[c + 1 + k]);
                match self.val[l.code()] {
                    1 => {
                        satisfied = true;
                        break;
                    }
                    0 => buf.push(l),
                    _ => {}
                }
            }
            if satisfied || buf.len() < 2 {
                continue;
            }
            self.arena.push(old[c - 2]);
            self.arena.push(old[c - 1]);
            let cref = self.arena.len() as u32;
            self.arena.push(((buf.len() as u32) << 1) | 1);
            self.arena.extend(buf.iter().map(|l| l.0));
            self.attach(cref);
            self.learnts.push(cref);
        }

        old.clear();
        self.arena_tmp = old;
        self.reduce_order = order;
        self.reduce_buf = buf;
    }

    /// Search for a model in which every literal of `assumptions` is true,
    /// giving up after `max_conflicts` conflicts. The solver stays usable
    /// whatever the answer: clauses learnt are kept, and more may be added.
    pub fn solve(&mut self, assumptions: &[Lit], max_conflicts: u64) -> Outcome {
        if !self.ok {
            return Outcome::Unsat;
        }
        debug_assert_eq!(self.decision_level(), 0);
        if self.propagate() {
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
            if self.propagate() {
                self.conflicts += 1;
                if self.decision_level() == 0 {
                    self.ok = false;
                    return Outcome::Unsat;
                }
                let conflict = self.conflict;
                let (back, lbd) = self.analyze(conflict);
                self.cancel_until(back);
                if self.learnt.len() == 1 {
                    let u = self.learnt[0];
                    self.enqueue(u, NONE);
                } else {
                    let learnt = std::mem::take(&mut self.learnt);
                    let u = learnt[0];
                    let cref = self.alloc(&learnt, true, lbd);
                    self.learnts.push(cref);
                    self.attach(cref);
                    self.bump_clause(cref);
                    let reason = if learnt.len() == 2 {
                        self.reason_lit[u.var()] = learnt[1];
                        cref | BIN_WATCH | LEARNT_WATCH
                    } else {
                        cref
                    };
                    self.learnt = learnt;
                    self.enqueue(u, reason);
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
                    let vu = v as usize;
                    if unsafe { *self.val.get_unchecked(vu << 1) } == 0 {
                        let neg = !unsafe { *self.phase.get_unchecked(vu) };
                        next = Some(Lit::new(vu, neg));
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

const NAT_INLINE: usize = 5;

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
    #[inline]
    fn default() -> Self {
        Nat(NatRepr::Inline {
            len: 0,
            buf: [Lit(0); NAT_INLINE],
        })
    }
}

impl Nat {
    #[inline]
    fn as_slice(&self) -> &[Lit] {
        match &self.0 {
            NatRepr::Inline { len, buf } => &buf[..*len as usize],
            NatRepr::Heap(v) => v.as_slice(),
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
    #[inline]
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
            let buf = if c == 0 {
                [Lit(0); NAT_INLINE]
            } else {
                [t; NAT_INLINE]
            };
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
            let out: Vec<Lit> = (0..max).map(|_| self.new_var()).collect();
            self.chain(&out);
            Nat(NatRepr::Heap(out))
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
        let (ca, fa) = self.split(a);
        let (cb, fb) = self.split(b);
        let t = self.truth();
        let (x, y) = (fa.len(), fb.len());
        let total = ca + cb + x + y;
        if x == 0 || y == 0 {
            if total <= NAT_INLINE {
                let mut buf = [t; NAT_INLINE];
                let mut idx = ca + cb;
                for &l in fa {
                    buf[idx] = l;
                    idx += 1;
                }
                for &l in fb {
                    buf[idx] = l;
                    idx += 1;
                }
                return Nat(NatRepr::Inline {
                    len: total as u8,
                    buf,
                });
            }
            let mut out = Vec::with_capacity(total);
            out.resize(ca + cb, t);
            out.extend_from_slice(fa);
            out.extend_from_slice(fb);
            return Nat(NatRepr::Heap(out));
        }
        let s_len = x + y;
        let mut s_stack = [Lit(0); 16];
        let s_heap: Vec<Lit>;
        let s: &[Lit] = if s_len <= 16 {
            for slot in s_stack.iter_mut().take(s_len) {
                *slot = self.new_var();
            }
            &s_stack[..s_len]
        } else {
            s_heap = (0..s_len).map(|_| self.new_var()).collect();
            &s_heap
        };
        let mut clause = [Lit(0); 3];
        for i in 0..=x {
            for j in 0..=y {
                if i + j >= 1 {
                    // a ≥ i and b ≥ j give sum ≥ i + j.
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
                    self.add_clause(&clause[..=n]);
                }
                if i + j < x + y {
                    // a ≤ i and b ≤ j give sum ≤ i + j.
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
                    self.add_clause(&clause[..=n]);
                }
            }
        }
        self.chain(s);
        if total <= NAT_INLINE {
            let mut buf = [t; NAT_INLINE];
            buf[ca + cb..total].copy_from_slice(s);
            Nat(NatRepr::Inline {
                len: total as u8,
                buf,
            })
        } else {
            let mut out = Vec::with_capacity(total);
            out.resize(ca + cb, t);
            out.extend_from_slice(s);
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
                (ca, b.as_slice())
            } else {
                (cb, a.as_slice())
            };
            let total = c * other.len();
            if total <= NAT_INLINE {
                let mut buf = [Lit(0); NAT_INLINE];
                let mut idx = 0;
                for &l in other {
                    for _ in 0..c {
                        buf[idx] = l;
                        idx += 1;
                    }
                }
                return Nat(NatRepr::Inline {
                    len: total as u8,
                    buf,
                });
            }
            let mut out = Vec::with_capacity(total);
            for &l in other {
                for _ in 0..c {
                    out.push(l);
                }
            }
            return Nat(NatRepr::Heap(out));
        }
        let (aslice, bslice) = (a.as_slice(), b.as_slice());
        let (x, y) = (aslice.len(), bslice.len());
        let xy = x * y;
        // One variable per product value that can occur.
        let mut values: Vec<usize> = Vec::with_capacity(xy);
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
        let mut at: Vec<Lit> = Vec::with_capacity(xy + 1);
        at.push(vars[0]);
        let mut next = 0;
        for k in 1..=xy {
            while values[next] < k {
                next += 1;
            }
            at.push(vars[next]);
        }
        let mut clause = [Lit(0); 3];
        for i in 0..=x {
            for j in 0..=y {
                if i >= 1 && j >= 1 {
                    self.add_clause(&[!aslice[i - 1], !bslice[j - 1], at[i * j]]);
                }
                // a ≤ i and b ≤ j give product ≤ i·j. With a zero factor the
                // other factor does not matter, so one clause covers the row.
                if i * j < xy && !(i == 0 && j < y) && !(j == 0 && i < x) {
                    let mut n = 0;
                    if i < x {
                        clause[n] = aslice[i];
                        n += 1;
                    }
                    if j < y {
                        clause[n] = bslice[j];
                        n += 1;
                    }
                    clause[n] = !at[i * j + 1];
                    self.add_clause(&clause[..=n]);
                }
            }
        }
        self.chain(&vars);
        if xy <= NAT_INLINE {
            let mut buf = [Lit(0); NAT_INLINE];
            buf[..xy].copy_from_slice(&at[1..]);
            Nat(NatRepr::Inline { len: xy as u8, buf })
        } else {
            Nat(NatRepr::Heap(at[1..].to_vec()))
        }
    }

    /// Require `a ≥ b`.
    pub fn nat_ge(&mut self, a: &Nat, b: &Nat) {
        let (aslice, bslice) = (a.as_slice(), b.as_slice());
        for k in 1..=bslice.len() {
            if k <= aslice.len() {
                self.add_clause(&[!bslice[k - 1], aslice[k - 1]]);
            } else {
                self.add_clause(&[!bslice[k - 1]]);
            }
        }
    }

    /// Require `a > b` whenever `cond` is true.
    pub fn nat_gt_if(&mut self, cond: Lit, a: &Nat, b: &Nat) {
        let (aslice, bslice) = (a.as_slice(), b.as_slice());
        let mut clause = [Lit(0); 3];
        clause[0] = !cond;
        for k in 0..=bslice.len() {
            let mut n = 1;
            if k >= 1 {
                clause[n] = !bslice[k - 1];
                n += 1;
            }
            if k < aslice.len() {
                clause[n] = aslice[k];
                n += 1;
            }
            self.add_clause(&clause[..n]);
        }
    }

    /// The number's value in the model of the last [`Outcome::Sat`].
    #[inline]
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
                for x in v.iter_mut() {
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
