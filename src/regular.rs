//! Closed regular sets of configurations ("meet in the middle" certificates).
//!
//! A [`Mitm`] classifies a configuration by running one finite automaton over
//! the tape left of the head and another over the tape right of it, each from
//! its far end toward the head. The class is the pair of automaton states with
//! the machine state and the symbol under the head, and `nonhalt` marks a set
//! of classes.
//!
//! If the marked set is closed under the step relation and no marked class
//! halts at once, every configuration in a marked class runs forever. That is
//! [`Mitm::check`], which mirrors `Utmost.Mitm.check` in `lean/Utmost/Mitm.lean`
//! clause for clause; the Lean side proves it sound. For fixed automata the
//! largest such set is a greatest fixed point, computed by
//! [`Mitm::mark_greatest_closed`].
//!
//! The automata are untrusted guesses, and only the check gives them meaning.
//! Two ways of guessing:
//!
//! - [`Mitm::from_left`] and [`Mitm::from_right`] take one side automaton and
//!   derive the other: the right automaton and marking that make the marked
//!   set as large as any certificate with that left automaton can have. This
//!   is the direct finite-automata-reduction construction bbchallenge used on
//!   the five-state busy beaver, recast as two deterministic sides. The given
//!   side comes from [`Side::learn`] (classes of half-tapes that no small
//!   experiment tells apart by halting behaviour, the Myhill–Nerode
//!   construction run on a halting oracle) or [`Side::window`] (the cells
//!   nearest the head).
//! - [`Mitm::local_closure`] grows the *least* closed set containing one given
//!   configuration, among sets described by which windows of cells may follow
//!   which (the closed position sets of n-gram deciders). It follows one run,
//!   so it can use a restriction no fixed automaton above has: only the
//!   windows that run produces.

use crate::enumerate::Table;
use crate::tm::{Action, Dir};

/// Two side automata, both starting in state `0`, and a marked set of classes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mitm {
    pub m: usize,
    pub n: usize,
    pub kl: usize,
    pub kr: usize,
    /// `dl[a * n + x]`: left state after reading symbol `x` from state `a`.
    pub dl: Vec<u32>,
    /// `dr[b * n + x]`: right state after reading symbol `x` from state `b`.
    pub dr: Vec<u32>,
    /// `nonhalt[((a * m + q) * n + s) * kr + b]`.
    pub nonhalt: Vec<bool>,
}

/// One side automaton: states `0..k`, start state `0`, and `d[a * n + x]` the
/// state after reading symbol `x` from state `a`. It reads a half-tape from
/// its far end toward the head.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Side {
    pub k: usize,
    pub d: Vec<u32>,
}

/// Halting oracle for [`Side::learn`]: whether the machine is seen to halt from
/// the given state on the given cells with the head at the given index.
pub type Oracle<'a> = dyn FnMut(usize, &[u8], usize) -> bool + 'a;

/// Half-tapes of length at most `len`, nearest cell first, with no blank at
/// the far end, so that each denotes a different tape.
fn half_tapes(n: usize, len: usize) -> Vec<Vec<u8>> {
    let mut out = vec![Vec::new()];
    for l in 1..=len {
        for code in 0..n.pow(l as u32) {
            let mut c = code;
            let w: Vec<u8> = (0..l)
                .map(|_| {
                    let d = (c % n) as u8;
                    c /= n;
                    d
                })
                .collect();
            if w[l - 1] != 0 {
                out.push(w);
            }
        }
    }
    out
}

impl Side {
    /// The automaton that remembers the `depth` cells nearest the head: state
    /// `Σ cellᵢ·nⁱ` with the nearest cell least significant.
    pub fn window(n: usize, depth: usize) -> Side {
        let k = n.pow(depth as u32);
        let d = (0..k * n).map(|i| (i % k) as u32).collect();
        Side { k, d }
    }

    /// An automaton learned from a halting oracle. A state is a class of
    /// half-tapes with the same row of oracle answers over every `(state, head
    /// symbol, other half-tape of length ≤ experiment_len)` experiment; states
    /// are found breadth-first from the empty half-tape by putting one more
    /// cell next to the head. `left` says which side the automaton is for.
    ///
    /// `None` if it needs more than `max_states` states or a query longer than
    /// `max_span`. The oracle may be wrong (a slow halter reported as running):
    /// that can cost states or coverage, never soundness.
    #[allow(clippy::too_many_arguments)]
    pub fn learn(
        m: usize,
        n: usize,
        left: bool,
        experiment_len: usize,
        max_states: usize,
        max_span: usize,
        oracle: &mut Oracle,
    ) -> Option<Side> {
        let others = half_tapes(n, experiment_len);
        let mut cells: Vec<u8> = Vec::new();
        let mut row = |w: &[u8], oracle: &mut Oracle| -> Option<Vec<bool>> {
            let mut r = Vec::with_capacity(m * n * others.len());
            for o in &others {
                if w.len() + 1 + o.len() > max_span {
                    return None;
                }
                let (l, rt) = if left { (w, o.as_slice()) } else { (o.as_slice(), w) };
                for q in 0..m {
                    for s in 0..n {
                        cells.clear();
                        cells.extend(l.iter().rev());
                        cells.push(s as u8);
                        cells.extend(rt.iter());
                        r.push(oracle(q, &cells, l.len()));
                    }
                }
            }
            Some(r)
        };
        let mut reps: Vec<Vec<u8>> = vec![Vec::new()];
        let mut rows = vec![row(&[], oracle)?];
        let mut d: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < reps.len() {
            for x in 0..n {
                let mut w = Vec::with_capacity(reps[i].len() + 1);
                w.push(x as u8);
                w.extend_from_slice(&reps[i]);
                while w.last() == Some(&0) {
                    w.pop();
                }
                let r = row(&w, oracle)?;
                let j = match rows.iter().position(|known| *known == r) {
                    Some(j) => j,
                    None => {
                        if reps.len() >= max_states {
                            return None;
                        }
                        reps.push(w);
                        rows.push(r);
                        reps.len() - 1
                    }
                };
                d.push(j as u32);
            }
            i += 1;
        }
        Some(Side { k: reps.len(), d })
    }
}

/// `table` with left and right exchanged.
fn mirrored(table: &Table) -> Table {
    let mut out = *table;
    for i in 0..table.len() {
        if let Action::Step { write, dir, next } = Table::decode(table.m, table.cells[i]) {
            let dir = if dir == Dir::Left { Dir::Right } else { Dir::Left };
            out.cells[i] = Table::encode(table.m, Action::Step { write, dir, next });
        }
    }
    out
}

impl Mitm {
    /// The two automata with nothing marked.
    pub fn over(m: usize, n: usize, left: Side, right: Side) -> Self {
        Mitm {
            m,
            n,
            kl: left.k,
            kr: right.k,
            dl: left.d,
            dr: right.d,
            nonhalt: vec![false; left.k * m * n * right.k],
        }
    }

    /// The certificate with left automaton `left` whose marked set is the
    /// largest any certificate with that left automaton has.
    ///
    /// Call a configuration *suspect* if it is on a halting transition, or its
    /// successor is suspect, where a successor's left half-tape is known only
    /// by its class under `left`. The suspects are the least set closed under
    /// that rule; everything else never halts. Whether `(a, q)` with tape
    /// `s v` from the head rightward is suspect is decided by a
    /// nondeterministic automaton over `s v` with states `(a, q)` and one
    /// halting sink, whose transitions are the least solution of
    ///
    /// - halt on `(q, s)`: `(a, q) —s→ sink`;
    /// - `(q, s) ↦ (w, R, q')`: `(a, q) —s→ (left(a, w), q')`;
    /// - `(q, s) ↦ (w, L, q')`: `(a, q) —s→` wherever `(a', q') —x w→` leads,
    ///   for every `a'` and `x` with `left(a', x) = a`.
    ///
    /// A right state is the set of automaton states that accept the half-tape
    /// read so far, so the right side is this automaton reversed and made
    /// deterministic. `None` if that needs more than `max_states` states, or
    /// `left` is too large for the 128-bit sets used here.
    pub fn from_left(table: &Table, left: &Side, max_states: usize) -> Option<Self> {
        let (m, n) = (table.m as usize, table.n as usize);
        let kl = left.k;
        let sink = kl * m;
        let np = sink + 1;
        if np > 128 {
            return None;
        }
        let halt = 1u128 << sink;
        let acts: Vec<Action> = (0..m * n).map(|i| Table::decode(table.m, table.cells[i])).collect();
        // t[x * np + p]: states reached from `p` by reading `x`.
        let mut t = vec![0u128; n * np];
        for x in 0..n {
            t[x * np + sink] = halt;
        }
        for a in 0..kl {
            for q in 0..m {
                for s in 0..n {
                    t[s * np + a * m + q] = match acts[q * n + s] {
                        Action::Halt => halt,
                        Action::Step { write, dir: Dir::Right, next } => {
                            1 << (left.d[a * n + write as usize] as usize * m + next as usize)
                        }
                        Action::Step { .. } => 0,
                    };
                }
            }
        }
        let image = |t: &[u128], x: usize, mut set: u128| {
            let mut out = 0u128;
            while set != 0 {
                out |= t[x * np + set.trailing_zeros() as usize];
                set &= set - 1;
            }
            out
        };
        loop {
            let mut changed = false;
            for q in 0..m {
                for s in 0..n {
                    let Action::Step { write, dir: Dir::Left, next } = acts[q * n + s] else {
                        continue;
                    };
                    for a2 in 0..kl {
                        for x in 0..n {
                            let a = left.d[a2 * n + x] as usize;
                            let add = image(&t, write as usize, t[x * np + a2 * m + next as usize]);
                            let cell = &mut t[s * np + a * m + q];
                            if *cell | add != *cell {
                                *cell |= add;
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // States from which reading `x` can lead into `set`.
        let pre = |x: usize, set: u128| {
            (0..np)
                .filter(|&p| t[x * np + p] & set != 0)
                .fold(0u128, |acc, p| acc | 1 << p)
        };
        // The blank half-tape: states that reach the sink on blanks alone.
        let mut blank = halt;
        loop {
            let next = blank | pre(0, blank);
            if next == blank {
                break;
            }
            blank = next;
        }
        let mut sets = vec![blank];
        let mut dr: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < sets.len() {
            for x in 0..n {
                let set = pre(x, sets[i]);
                let j = match sets.iter().position(|&known| known == set) {
                    Some(j) => j,
                    None => {
                        if sets.len() >= max_states {
                            return None;
                        }
                        sets.push(set);
                        sets.len() - 1
                    }
                };
                dr.push(j as u32);
            }
            i += 1;
        }
        let kr = sets.len();
        let mut out = Mitm::over(m, n, left.clone(), Side { k: kr, d: dr });
        for a in 0..kl {
            for q in 0..m {
                for s in 0..n {
                    for (b, &set) in sets.iter().enumerate() {
                        let i = out.idx(a, q, s, b);
                        out.nonhalt[i] = t[s * np + a * m + q] & set == 0;
                    }
                }
            }
        }
        Some(out)
    }

    /// As [`Mitm::from_left`] with the sides exchanged: `right` is given and
    /// the left automaton is derived.
    pub fn from_right(table: &Table, right: &Side, max_states: usize) -> Option<Self> {
        let c = Mitm::from_left(&mirrored(table), right, max_states)?;
        let mut out = Mitm::over(c.m, c.n, Side { k: c.kr, d: c.dr.clone() }, right.clone());
        for a in 0..out.kl {
            for q in 0..out.m {
                for s in 0..out.n {
                    for b in 0..out.kr {
                        let i = out.idx(a, q, s, b);
                        out.nonhalt[i] = c.nonhalt[c.idx(b, q, s, a)];
                    }
                }
            }
        }
        Some(out)
    }

    /// The least closed set containing the configuration `(state, cells, head)`
    /// among sets of this shape: each side is a half-tape all of whose
    /// length-`window + 1` factors are allowed, and the windows of `window`
    /// cells next to the head, with the state and head symbol, form an allowed
    /// context. `None` if that set contains a halting class, or `window` is 0.
    ///
    /// Side states are windows (`Σ cellᵢ·nⁱ`, nearest cell least significant)
    /// plus one dead state for half-tapes with a factor that is not allowed.
    /// This is the closed position set of n-gram deciders, stated as a `Mitm`.
    pub fn local_closure(
        table: &Table,
        state: usize,
        cells: &[u8],
        head: usize,
        window: usize,
    ) -> Option<Self> {
        let (m, n) = (table.m as usize, table.n as usize);
        if window == 0 {
            return None;
        }
        let k = n.pow(window as u32);
        let top = k / n;
        let acts: Vec<Action> = (0..m * n).map(|i| Table::decode(table.m, table.cells[i])).collect();
        let shift = |a: usize, x: usize| (a * n + x) % k;
        // allowed_l[a * n + x]: a left half-tape with window `a` may be extended by `x`.
        let mut allowed_l = vec![false; k * n];
        let mut allowed_r = vec![false; k * n];
        allowed_l[0] = true;
        allowed_r[0] = true;
        let mut a = 0usize;
        for &c in &cells[..head] {
            allowed_l[a * n + c as usize] = true;
            a = shift(a, c as usize);
        }
        let mut b = 0usize;
        for &c in cells[head + 1..].iter().rev() {
            allowed_r[b * n + c as usize] = true;
            b = shift(b, c as usize);
        }
        let idx = |a: usize, q: usize, s: usize, b: usize| ((a * m + q) * n + s) * k + b;
        let mut marked = vec![false; k * m * n * k];
        marked[idx(a, state, cells[head] as usize, b)] = true;
        loop {
            let mut changed = false;
            for a in 0..k {
                for q in 0..m {
                    for s in 0..n {
                        for b in 0..k {
                            if !marked[idx(a, q, s, b)] {
                                continue;
                            }
                            let Action::Step { write, dir, next } = acts[q * n + s] else {
                                return None;
                            };
                            let (w, q2) = (write as usize, next as usize);
                            // `near` is the side the head leaves, `far` the side it enters.
                            let (near, far, near_allowed, far_allowed) = match dir {
                                Dir::Right => (a, b, &mut allowed_l, &allowed_r),
                                Dir::Left => (b, a, &mut allowed_r, &allowed_l),
                            };
                            if !near_allowed[near * n + w] {
                                near_allowed[near * n + w] = true;
                                changed = true;
                            }
                            let near2 = shift(near, w);
                            let x = far % n;
                            for y in 0..n {
                                let far2 = far / n + y * top;
                                if !far_allowed[far2 * n + x] {
                                    continue;
                                }
                                let i = match dir {
                                    Dir::Right => idx(near2, q2, x, far2),
                                    Dir::Left => idx(far2, q2, x, near2),
                                };
                                if !marked[i] {
                                    marked[i] = true;
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // Windows are states `0..k`, state `k` is dead.
        let side = |allowed: &[bool]| -> Vec<u32> {
            let mut d = vec![k as u32; (k + 1) * n];
            for a in 0..k {
                for x in 0..n {
                    if allowed[a * n + x] {
                        d[a * n + x] = shift(a, x) as u32;
                    }
                }
            }
            d
        };
        let mut out = Mitm {
            m,
            n,
            kl: k + 1,
            kr: k + 1,
            dl: side(&allowed_l),
            dr: side(&allowed_r),
            nonhalt: vec![false; (k + 1) * m * n * (k + 1)],
        };
        for a in 0..k {
            for q in 0..m {
                for s in 0..n {
                    for b in 0..k {
                        if marked[idx(a, q, s, b)] {
                            let i = out.idx(a, q, s, b);
                            out.nonhalt[i] = true;
                        }
                    }
                }
            }
        }
        Some(out)
    }

    fn idx(&self, a: usize, q: usize, s: usize, b: usize) -> usize {
        ((a * self.m + q) * self.n + s) * self.kr + b
    }

    /// Number of marked classes.
    pub fn marked(&self) -> usize {
        self.nonhalt.iter().filter(|&&x| x).count()
    }

    /// Mark the largest set of classes that passes [`Mitm::check`] for these
    /// automata: start from every class without a halt transition and delete
    /// classes with an unmarked successor until nothing changes.
    pub fn mark_greatest_closed(&mut self, table: &Table) {
        let (m, n, kl, kr) = (self.m, self.n, self.kl, self.kr);
        assert_eq!((table.m as usize, table.n as usize), (m, n));
        let acts: Vec<Action> = (0..m * n).map(|i| Table::decode(table.m, table.cells[i])).collect();
        for a in 0..kl {
            for q in 0..m {
                for s in 0..n {
                    let live = acts[q * n + s] != Action::Halt;
                    for b in 0..kr {
                        let i = self.idx(a, q, s, b);
                        self.nonhalt[i] = live;
                    }
                }
            }
        }
        loop {
            let mut changed = false;
            for q in 0..m {
                for s in 0..n {
                    let Action::Step { write, dir, next } = acts[q * n + s] else {
                        continue;
                    };
                    let (w, q2) = (write as usize, next as usize);
                    match dir {
                        Dir::Right => {
                            for a in 0..kl {
                                let a2 = self.dl[a * n + w] as usize;
                                for b2 in 0..kr {
                                    for x in 0..n {
                                        let b = self.dr[b2 * n + x] as usize;
                                        let i = self.idx(a, q, s, b);
                                        if self.nonhalt[i] && !self.nonhalt[self.idx(a2, q2, x, b2)] {
                                            self.nonhalt[i] = false;
                                            changed = true;
                                        }
                                    }
                                }
                            }
                        }
                        Dir::Left => {
                            for a2 in 0..kl {
                                for x in 0..n {
                                    let a = self.dl[a2 * n + x] as usize;
                                    for b in 0..kr {
                                        let b2 = self.dr[b * n + w] as usize;
                                        let i = self.idx(a, q, s, b);
                                        if self.nonhalt[i] && !self.nonhalt[self.idx(a2, q2, x, b2)] {
                                            self.nonhalt[i] = false;
                                            changed = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if !changed {
                return;
            }
        }
    }

    /// The certificate check, clause for clause as `Utmost.Mitm.check`.
    pub fn check(&self, table: &Table) -> bool {
        let (m, n, kl, kr) = (self.m, self.n, self.kl, self.kr);
        if (table.m as usize, table.n as usize) != (m, n) {
            return false;
        }
        // wellFormed
        if kl == 0 || kr == 0 || self.dl.len() != kl * n || self.dr.len() != kr * n {
            return false;
        }
        if self.nonhalt.len() != kl * m * n * kr {
            return false;
        }
        if self.dl.iter().any(|&a| a as usize >= kl) || self.dr.iter().any(|&b| b as usize >= kr) {
            return false;
        }
        if self.dl[0] != 0 || self.dr[0] != 0 {
            return false;
        }
        let act = |q: usize, s: usize| Table::decode(table.m, table.cells[q * n + s]);
        // checkRight
        for a in 0..kl {
            for q in 0..m {
                for s in 0..n {
                    for b2 in 0..kr {
                        for x in 0..n {
                            let b = self.dr[b2 * n + x] as usize;
                            if !self.nonhalt[self.idx(a, q, s, b)] {
                                continue;
                            }
                            let ok = match act(q, s) {
                                Action::Halt => false,
                                Action::Step {
                                    write,
                                    dir: Dir::Right,
                                    next,
                                } => {
                                    let a2 = self.dl[a * n + write as usize] as usize;
                                    self.nonhalt[self.idx(a2, next as usize, x, b2)]
                                }
                                Action::Step { dir: Dir::Left, .. } => true,
                            };
                            if !ok {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        // checkLeft
        for a2 in 0..kl {
            for x in 0..n {
                for q in 0..m {
                    for s in 0..n {
                        for b in 0..kr {
                            let a = self.dl[a2 * n + x] as usize;
                            if !self.nonhalt[self.idx(a, q, s, b)] {
                                continue;
                            }
                            let ok = match act(q, s) {
                                Action::Halt => false,
                                Action::Step {
                                    write,
                                    dir: Dir::Left,
                                    next,
                                } => {
                                    let b2 = self.dr[b * n + write as usize] as usize;
                                    self.nonhalt[self.idx(a2, next as usize, x, b2)]
                                }
                                Action::Step { dir: Dir::Right, .. } => true,
                            };
                            if !ok {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        true
    }

    /// Whether the configuration with machine state `state`, tape `cells`
    /// (blank outside) and the head on `cells[head]` lies in a marked class.
    pub fn contains(&self, state: usize, cells: &[u8], head: usize) -> bool {
        let n = self.n;
        let mut a = 0usize;
        for &c in &cells[..head] {
            a = self.dl[a * n + c as usize] as usize;
        }
        let mut b = 0usize;
        for &c in cells[head + 1..].iter().rev() {
            b = self.dr[b * n + c as usize] as usize;
        }
        self.nonhalt[self.idx(a, state, cells[head] as usize, b)]
    }

    /// The marked set as a hexadecimal natural number, bit `idx(a, q, s, b)`.
    fn bits_hex(&self) -> String {
        let mut digits = vec![0u8; self.nonhalt.len() / 4 + 1];
        for (i, &bit) in self.nonhalt.iter().enumerate() {
            if bit {
                digits[i / 4] |= 1 << (i % 4);
            }
        }
        while digits.len() > 1 && *digits.last().unwrap() == 0 {
            digits.pop();
        }
        let mut s = String::from("0x");
        for &d in digits.iter().rev() {
            s.push(char::from_digit(d as u32, 16).unwrap());
        }
        s
    }

    /// The certificate as a Lean term of type `Utmost.Mitm`, in the shape
    /// `Utmost.Mitm.ofTables` reads, with `sep` before each of its three tables.
    pub fn lean_term(&self, sep: &str) -> String {
        let list = |v: &[u32]| {
            v.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        };
        format!(
            "Utmost.Mitm.ofTables {} {} {} {}{sep}[{}]{sep}[{}]{sep}{}",
            self.m,
            self.n,
            self.kl,
            self.kr,
            list(&self.dl),
            list(&self.dr),
            self.bits_hex()
        )
    }

    /// Emit `def <name> : Utmost.Mitm`.
    pub fn emit_lean(&self, name: &str) -> String {
        format!("def {name} : Utmost.Mitm :=\n  {}\n", self.lean_term("\n    "))
    }

    /// The marked set alone as a Lean term of type `Nat → Nat → Nat → Nat →
    /// Bool`, in the shape `Utmost.Mitm.marksOfBits` reads: a second marked
    /// set over the side automata of another certificate.
    pub fn lean_marks(&self) -> String {
        format!("Utmost.Mitm.marksOfBits {} {} {} {}", self.m, self.n, self.kr, self.bits_hex())
    }

    /// This certificate with the classes of `more` marked as well. Both are
    /// over the same side automata.
    pub fn with_marks(&self, more: &Mitm) -> Mitm {
        assert!(self.dl == more.dl && self.dr == more.dr, "the two marked sets are over different automata");
        let nonhalt = self.nonhalt.iter().zip(&more.nonhalt).map(|(&x, &y)| x || y).collect();
        Mitm { nonhalt, ..self.clone() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reference;
    use crate::tm::Machine;

    fn table(spec: &str) -> Table {
        Table::from_machine(&Machine::parse_standard(spec).unwrap()).unwrap()
    }

    /// The fixed point passes the check, and deleting nothing more is needed;
    /// adding any unmarked live class breaks it.
    #[test]
    fn greatest_closed_set_passes_check_and_is_maximal() {
        for spec in ["1LB1RB---_2RA0LB1LB", "---0LA1RB_2RB1LA0LB", "1LA0RA1LB_2RA0RB---"] {
            let t = table(spec);
            for depth in 0..=2 {
                let mut c = Mitm::over(2, 3, Side::window(3, depth), Side::window(3, depth));
                c.mark_greatest_closed(&t);
                assert!(c.check(&t), "{spec} depth {depth}");
                for i in 0..c.nonhalt.len() {
                    if !c.nonhalt[i] {
                        let mut bigger = c.clone();
                        bigger.nonhalt[i] = true;
                        assert!(!bigger.check(&t) || !reaches_image(&c, i));
                    }
                }
            }
        }
    }

    /// Whether class `i` has a right state in the image of `dr` and a left
    /// state in the image of `dl`; only such classes are constrained.
    fn reaches_image(c: &Mitm, i: usize) -> bool {
        let b = i % c.kr;
        let a = i / (c.kr * c.n * c.m);
        c.dr.iter().any(|&v| v as usize == b) && c.dl.iter().any(|&v| v as usize == a)
    }

    /// Every configuration in a marked class is still running after a long time.
    #[test]
    fn marked_configurations_do_not_halt() {
        let mut seed = 99u64;
        let mut next = || {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        let mut marked_runs = 0u32;
        for &(m, n) in &[(2usize, 3usize), (4, 2), (3, 2)] {
            for _ in 0..300 {
                let mut t = Table::all_halt(m as u8, n as u8);
                let radix = Table::radix(m as u8, n as u8) as u64;
                for i in 0..m * n {
                    t.cells[i] = if next() % 6 == 0 { 0 } else { 1 + (next() % (radix - 1)) as u8 };
                }
                let mut c = Mitm::over(m, n, Side::window(n, 2), Side::window(n, 2));
                c.mark_greatest_closed(&t);
                assert!(c.check(&t));
                let machine = t.to_machine();
                for _ in 0..20 {
                    let span = 1 + (next() % 6) as usize;
                    let cells: Vec<u8> = (0..span).map(|_| (next() % n as u64) as u8).collect();
                    let state = (next() % m as u64) as usize;
                    if c.contains(state, &cells, 0) {
                        marked_runs += 1;
                        assert!(!reference::run(&machine, state as u8, &cells, 20_000).halted());
                    }
                }
            }
        }
        assert!(marked_runs > 500, "{marked_runs}");
    }

    /// A bouncer lays down `1 . 1 . 1 …`. Windows on both sides cannot certify
    /// it from the blank tape. Deriving the right side can, from a one-state
    /// left automaton or from a learned one.
    #[test]
    fn derived_side_certifies_a_bouncer_that_windows_miss() {
        let spec = "1LB1RB---_2RA0LB1LB";
        let t = table(spec);
        let machine = Machine::parse_standard(spec).unwrap();
        let mut windows = Mitm::over(2, 3, Side::window(3, 3), Side::window(3, 3));
        windows.mark_greatest_closed(&t);
        assert!(!windows.contains(0, &[0], 0));
        let trivial = Mitm::from_left(&t, &Side::window(3, 0), 64).unwrap();
        assert_eq!((trivial.kl, trivial.kr), (1, 4));
        assert!(trivial.check(&t) && trivial.contains(0, &[0], 0));
        let mut oracle =
            |q: usize, cells: &[u8], head: usize| run_from(&machine, q as u8, cells, head, 2000);
        let left = Side::learn(2, 3, true, 2, 32, 24, &mut oracle).unwrap();
        let learned = Mitm::from_left(&t, &left, 64).unwrap();
        assert!(learned.check(&t) && learned.contains(0, &[0], 0));
        // The finer left automaton certifies more.
        assert!(learned.marked() * trivial.nonhalt.len() > trivial.marked() * learned.nonhalt.len());
    }

    /// The derived side is the best one: over the same two automata the
    /// greatest closed set is exactly what the construction marked. Checked in
    /// both orientations on random machines.
    #[test]
    fn derived_side_marks_the_greatest_closed_set() {
        let mut seed = 7u64;
        let mut next = || {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        let mut nonempty = 0u32;
        for &(m, n) in &[(2usize, 3usize), (4, 2), (3, 2)] {
            for _ in 0..200 {
                let mut t = Table::all_halt(m as u8, n as u8);
                let radix = Table::radix(m as u8, n as u8) as u64;
                for i in 0..m * n {
                    t.cells[i] = if next() % 6 == 0 { 0 } else { 1 + (next() % (radix - 1)) as u8 };
                }
                for depth in 0..=2 {
                    let side = Side::window(n, depth);
                    for c in [Mitm::from_left(&t, &side, 256), Mitm::from_right(&t, &side, 256)] {
                        let c = c.unwrap();
                        assert!(c.check(&t));
                        let mut greatest = c.clone();
                        greatest.nonhalt.fill(false);
                        greatest.mark_greatest_closed(&t);
                        assert_eq!(c.nonhalt, greatest.nonhalt);
                        nonempty += (c.marked() > 0) as u32;
                    }
                }
            }
        }
        assert!(nonempty > 500, "{nonempty}");
    }

    /// A bouncer whose turn depends on the parity of a run of 1s, which no
    /// window can see: the derived side supplies the parity.
    #[test]
    fn derived_side_certifies_a_parity_bouncer() {
        let spec = "1LB---_1RC0LB_1RB1RA";
        let t = table(spec);
        for w in 1..=6 {
            assert!(Mitm::local_closure(&t, 0, &[0], 0, w).is_none());
        }
        let found = (0..=3).any(|depth| {
            let side = Side::window(2, depth);
            [Mitm::from_left(&t, &side, 256), Mitm::from_right(&t, &side, 256)]
                .into_iter()
                .flatten()
                .any(|c| c.check(&t) && c.contains(0, &[0], 0))
        });
        assert!(found);
    }

    /// The least closed set from the blank tape certifies a bouncer at window
    /// 2, passes the check, and contains the whole run it was grown from.
    #[test]
    fn local_closure_certifies_bouncers_from_their_start() {
        for (spec, state) in [
            ("1LB1RB---_2RA0LB1LB", 0usize),
            ("1LB2RA1LB_2RA---1LA", 0),
            ("0LB---1RB_1RA2LB1RA", 0),
        ] {
            let t = table(spec);
            let machine = Machine::parse_standard(spec).unwrap();
            let c = (1..=3)
                .find_map(|w| Mitm::local_closure(&t, state, &[0], 0, w))
                .unwrap_or_else(|| panic!("{spec}: no closure up to window 3"));
            assert!(c.check(&t), "{spec}");
            assert!(c.contains(state, &[0], 0));
            // Follow the run and confirm it never leaves the marked set.
            let mut tape = vec![0u8; 401];
            let (mut q, mut pos) = (state as u8, 200usize);
            for _ in 0..180 {
                assert!(c.contains(q as usize, &tape, pos), "{spec}");
                match machine.trans(q, tape[pos]) {
                    Action::Halt => panic!("{spec} halted"),
                    Action::Step { write, dir, next } => {
                        tape[pos] = write;
                        pos = if dir == Dir::Right { pos + 1 } else { pos - 1 };
                        q = next;
                    }
                }
            }
        }
    }

    /// A configuration that halts has no closure at any window.
    #[test]
    fn local_closure_refuses_halting_runs() {
        let t = table("1LA0RA1LB_2RA0RB---");
        // `A:2111[2]` halts after 851 steps.
        for w in 1..=4 {
            assert!(Mitm::local_closure(&t, 0, &[2, 1, 1, 1, 2], 4, w).is_none());
        }
    }

    /// Whether `machine` halts within `cap` steps from `cells` with the head
    /// at `head`: a direct simulation, independent of the survey's.
    fn run_from(machine: &Machine, state: u8, cells: &[u8], head: usize, cap: u32) -> bool {
        let mut tape = std::collections::HashMap::new();
        for (i, &c) in cells.iter().enumerate() {
            tape.insert(i as i64, c);
        }
        let (mut q, mut pos) = (state, head as i64);
        for _ in 0..cap {
            match machine.trans(q, *tape.get(&pos).unwrap_or(&0)) {
                Action::Halt => return true,
                Action::Step { write, dir, next } => {
                    tape.insert(pos, write);
                    pos += if dir == Dir::Right { 1 } else { -1 };
                    q = next;
                }
            }
        }
        false
    }
}
