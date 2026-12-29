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

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

use crate::enumerate::Table;
use crate::tm::{Action, Dir};

#[derive(Default)]
struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ b as u64).wrapping_mul(0x517cc1b727220a95);
        }
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_u128(&mut self, i: u128) {
        self.write_u64(i as u64);
        self.write_u64((i >> 64) as u64);
    }
}

type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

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
        Self::learn_with(
            m,
            n,
            left,
            experiment_len,
            max_states,
            max_span,
            |q, cells, head| oracle(q, cells, head),
        )
    }

    /// Monomorphized version of [`Side::learn`] so internal callers inline the
    /// oracle and cache lookup without dynamic dispatch.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn learn_with<F: FnMut(usize, &[u8], usize) -> bool>(
        m: usize,
        n: usize,
        left: bool,
        experiment_len: usize,
        max_states: usize,
        max_span: usize,
        mut oracle: F,
    ) -> Option<Side> {
        // Store experiment half-tapes flat (already reversed when `!left` so
        // building the query tape is a straight slice copy).
        let others_vecs = half_tapes(n, experiment_len);
        let mut max_o_len = 0usize;
        let mut flat_data: Vec<u8> = Vec::with_capacity(others_vecs.len() * experiment_len);
        let mut flat_ranges: Vec<(u32, u32)> = Vec::with_capacity(others_vecs.len());
        for o in &others_vecs {
            max_o_len = max_o_len.max(o.len());
            let start = flat_data.len() as u32;
            if left {
                flat_data.extend_from_slice(o);
            } else {
                flat_data.extend(o.iter().rev().copied());
            }
            flat_ranges.push((start, flat_data.len() as u32));
        }
        let bits = m * n * flat_ranges.len();
        let words = bits.div_ceil(64);
        if 1 + max_o_len > max_span {
            return None;
        }
        let mut cells_buf = [0u8; 32];
        let mut cells_heap: Vec<u8> = if max_span > 32 {
            vec![0u8; max_span]
        } else {
            Vec::new()
        };

        // Helper to evaluate a row into `out_words[..words]`.
        let eval_row = |w: &[u8],
                        cells_buf: &mut [u8; 32],
                        cells_heap: &mut Vec<u8>,
                        oracle: &mut F,
                        out: &mut [u64]|
         -> bool {
            let wlen = w.len();
            if wlen + 1 + max_o_len > max_span {
                return false;
            }
            out.fill(0);
            let cells: &mut [u8] = if max_span <= 32 {
                cells_buf
            } else {
                cells_heap.as_mut_slice()
            };
            if left {
                for (idx, &b) in w.iter().rev().enumerate() {
                    cells[idx] = b;
                }
            }
            let mut bit = 0usize;
            for &(s_off, e_off) in &flat_ranges {
                let o = &flat_data[s_off as usize..e_off as usize];
                let olen = o.len();
                let total = wlen + 1 + olen;
                let head = if left {
                    cells[wlen + 1..total].copy_from_slice(o);
                    wlen
                } else {
                    cells[..olen].copy_from_slice(o);
                    cells[olen + 1..total].copy_from_slice(w);
                    olen
                };
                for q in 0..m {
                    for s in 0..n {
                        cells[head] = s as u8;
                        if oracle(q, &cells[..total], head) {
                            out[bit >> 6] |= 1u64 << (bit & 63);
                        }
                        bit += 1;
                    }
                }
            }
            true
        };

        // Representatives: inline `[u8; 24]` when `max_span <= 24`.
        enum Rep {
            Inline([u8; 24], u8),
            Heap(Vec<u8>),
        }
        impl Rep {
            #[inline]
            fn as_slice(&self) -> &[u8] {
                match self {
                    Rep::Inline(buf, len) => &buf[..*len as usize],
                    Rep::Heap(v) => v.as_slice(),
                }
            }
        }
        let make_rep = |prev: &[u8], x: u8| -> Rep {
            let mut trimmed_len = prev.len();
            while trimmed_len > 0 && prev[trimmed_len - 1] == 0 {
                trimmed_len -= 1;
            }
            if trimmed_len == 0 && x == 0 {
                return Rep::Inline([0; 24], 0);
            }
            let new_len = trimmed_len + 1;
            if new_len <= 24 {
                let mut buf = [0u8; 24];
                buf[0] = x;
                buf[1..new_len].copy_from_slice(&prev[..trimmed_len]);
                Rep::Inline(buf, new_len as u8)
            } else {
                let mut v = Vec::with_capacity(new_len);
                v.push(x);
                v.extend_from_slice(&prev[..trimmed_len]);
                Rep::Heap(v)
            }
        };

        let mut reps: Vec<Rep> = Vec::with_capacity(max_states.min(32));
        reps.push(Rep::Inline([0; 24], 0));
        let mut d: Vec<u32> = Vec::with_capacity(max_states.min(32) * n);

        if words <= 1 {
            let mut r0 = [0u64; 1];
            if !eval_row(&[], &mut cells_buf, &mut cells_heap, &mut oracle, &mut r0) {
                return None;
            }
            let mut rows: Vec<u64> = Vec::with_capacity(max_states.min(32));
            rows.push(r0[0]);
            let mut row_map: Option<FxMap<u64, usize>> = None;
            let mut i = 0;
            while i < reps.len() {
                for x in 0..n {
                    let w = make_rep(reps[i].as_slice(), x as u8);
                    let mut r = [0u64; 1];
                    if !eval_row(
                        w.as_slice(),
                        &mut cells_buf,
                        &mut cells_heap,
                        &mut oracle,
                        &mut r,
                    ) {
                        return None;
                    }
                    let rv = r[0];
                    let found = if let Some(ref map) = row_map {
                        map.get(&rv).copied()
                    } else {
                        rows.iter().position(|&v| v == rv)
                    };
                    let j = match found {
                        Some(j) => j,
                        None => {
                            if reps.len() >= max_states {
                                return None;
                            }
                            let id = reps.len();
                            reps.push(w);
                            rows.push(rv);
                            if let Some(ref mut map) = row_map {
                                map.insert(rv, id);
                            } else if rows.len() > 16 {
                                let mut m_map =
                                    FxMap::with_capacity_and_hasher(max_states, Default::default());
                                for (idx, &val) in rows.iter().enumerate() {
                                    m_map.insert(val, idx);
                                }
                                row_map = Some(m_map);
                            }
                            id
                        }
                    };
                    d.push(j as u32);
                }
                i += 1;
            }
            return Some(Side { k: reps.len(), d });
        }

        if words <= 4 {
            let mut r0 = [0u64; 4];
            if !eval_row(
                &[],
                &mut cells_buf,
                &mut cells_heap,
                &mut oracle,
                &mut r0[..words],
            ) {
                return None;
            }
            let mut rows: Vec<[u64; 4]> = Vec::with_capacity(max_states.min(32));
            rows.push(r0);
            let mut row_map: Option<FxMap<[u64; 4], usize>> = None;
            let mut i = 0;
            while i < reps.len() {
                for x in 0..n {
                    let w = make_rep(reps[i].as_slice(), x as u8);
                    let mut r = [0u64; 4];
                    if !eval_row(
                        w.as_slice(),
                        &mut cells_buf,
                        &mut cells_heap,
                        &mut oracle,
                        &mut r[..words],
                    ) {
                        return None;
                    }
                    let found = if let Some(ref map) = row_map {
                        map.get(&r).copied()
                    } else {
                        rows.iter().position(|v| *v == r)
                    };
                    let j = match found {
                        Some(j) => j,
                        None => {
                            if reps.len() >= max_states {
                                return None;
                            }
                            let id = reps.len();
                            reps.push(w);
                            rows.push(r);
                            if let Some(ref mut map) = row_map {
                                map.insert(r, id);
                            } else if rows.len() > 16 {
                                let mut m_map =
                                    FxMap::with_capacity_and_hasher(max_states, Default::default());
                                for (idx, &val) in rows.iter().enumerate() {
                                    m_map.insert(val, idx);
                                }
                                row_map = Some(m_map);
                            }
                            id
                        }
                    };
                    d.push(j as u32);
                }
                i += 1;
            }
            return Some(Side { k: reps.len(), d });
        }

        let mut r0 = vec![0u64; words];
        if !eval_row(&[], &mut cells_buf, &mut cells_heap, &mut oracle, &mut r0) {
            return None;
        }
        let mut row_map: FxMap<Vec<u64>, usize> = FxMap::default();
        row_map.insert(r0, 0);
        let mut r_buf = vec![0u64; words];
        let mut i = 0;
        while i < reps.len() {
            for x in 0..n {
                let w = make_rep(reps[i].as_slice(), x as u8);
                if !eval_row(
                    w.as_slice(),
                    &mut cells_buf,
                    &mut cells_heap,
                    &mut oracle,
                    &mut r_buf,
                ) {
                    return None;
                }
                let j = match row_map.get(&r_buf) {
                    Some(&j) => j,
                    None => {
                        if reps.len() >= max_states {
                            return None;
                        }
                        let id = reps.len();
                        reps.push(w);
                        row_map.insert(r_buf.clone(), id);
                        id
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
            let dir = if dir == Dir::Left {
                Dir::Right
            } else {
                Dir::Left
            };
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
        if np <= 64 {
            return Self::from_left_u64(table, left, max_states);
        }
        let halt = 1u128 << sink;
        let mut acts = [Action::Halt; 16];
        let mut lefts: [(usize, usize, usize, usize); 16] = [(0, 0, 0, 0); 16];
        let mut nlefts = 0usize;
        for q in 0..m {
            for s in 0..n {
                let act = Table::decode(table.m, table.cells[q * n + s]);
                acts[q * n + s] = act;
                if let Action::Step {
                    write,
                    dir: Dir::Left,
                    next,
                } = act
                {
                    lefts[nlefts] = (q, s, write as usize, next as usize);
                    nlefts += 1;
                }
            }
        }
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
                        Action::Step {
                            write,
                            dir: Dir::Right,
                            next,
                        } => 1u128 << (left.d[a * n + write as usize] as usize * m + next as usize),
                        Action::Step { .. } => 0,
                    };
                }
            }
        }
        let left_moves = &lefts[..nlefts];
        if !left_moves.is_empty() {
            let mut dirty = [!0u128; 16];
            loop {
                let mut next_dirty = [0u128; 16];
                let mut changed = false;
                for &(q, s, w, next) in left_moves {
                    let dw = dirty[w];
                    let s_base = s * np;
                    let w_base = w * np;
                    for a2 in 0..kl {
                        let p2 = a2 * m + next;
                        let p2_bit = 1u128 << p2;
                        for x in 0..n {
                            let set = t[x * np + p2];
                            if set == 0 || ((dirty[x] & p2_bit) == 0 && (set & dw) == 0) {
                                continue;
                            }
                            let a = left.d[a2 * n + x] as usize;
                            let mut rem = set;
                            let mut add = 0u128;
                            while rem != 0 {
                                add |= t[w_base + rem.trailing_zeros() as usize];
                                rem &= rem - 1;
                            }
                            let dst_p = a * m + q;
                            let cell = &mut t[s_base + dst_p];
                            if *cell | add != *cell {
                                *cell |= add;
                                next_dirty[s] |= 1u128 << dst_p;
                                changed = true;
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
                dirty = next_dirty;
            }
        }
        // Transpose `t` into `rev[x * np + q]`: states `p` from which reading `x` can reach `q`.
        let mut rev = vec![0u128; n * np];
        for x in 0..n {
            let base = x * np;
            for p in 0..np {
                let mut dst = t[base + p];
                let p_bit = 1u128 << p;
                while dst != 0 {
                    rev[base + dst.trailing_zeros() as usize] |= p_bit;
                    dst &= dst - 1;
                }
            }
        }
        let pre = |x: usize, mut set: u128| -> u128 {
            let base = x * np;
            let mut out = 0u128;
            while set != 0 {
                out |= rev[base + set.trailing_zeros() as usize];
                set &= set - 1;
            }
            out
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
        let mut sets = Vec::with_capacity(max_states.min(32));
        sets.push(blank);
        let mut set_map: Option<FxMap<u128, u32>> = None;
        let mut dr: Vec<u32> = Vec::with_capacity(max_states.min(32) * n);
        let mut i = 0;
        while i < sets.len() {
            let cur_set = sets[i];
            for x in 0..n {
                let set = pre(x, cur_set);
                let found = if let Some(ref map) = set_map {
                    map.get(&set).copied()
                } else {
                    sets.iter().position(|&s| s == set).map(|p| p as u32)
                };
                let j = match found {
                    Some(j) => j,
                    None => {
                        if sets.len() >= max_states {
                            return None;
                        }
                        let id = sets.len() as u32;
                        sets.push(set);
                        if let Some(ref mut map) = set_map {
                            map.insert(set, id);
                        } else if sets.len() > 16 {
                            let mut m_map = FxMap::with_capacity_and_hasher(
                                max_states.min(64),
                                Default::default(),
                            );
                            for (idx, &v) in sets.iter().enumerate() {
                                m_map.insert(v, idx as u32);
                            }
                            set_map = Some(m_map);
                        }
                        id
                    }
                };
                dr.push(j);
            }
            i += 1;
        }
        let kr = sets.len();
        let mut out = Mitm::over(m, n, left.clone(), Side { k: kr, d: dr });
        for a in 0..kl {
            for q in 0..m {
                for s in 0..n {
                    let ts = t[s * np + a * m + q];
                    let row_base = ((a * m + q) * n + s) * kr;
                    if ts == 0 {
                        out.nonhalt[row_base..row_base + kr].fill(true);
                    } else if ts & halt == 0 {
                        for (b, &set) in sets.iter().enumerate() {
                            out.nonhalt[row_base + b] = ts & set == 0;
                        }
                    }
                }
            }
        }
        Some(out)
    }

    /// 64-bit fast path of [`Mitm::from_left`] when `kl * m + 1 <= 64`.
    fn from_left_u64(table: &Table, left: &Side, max_states: usize) -> Option<Self> {
        let (m, n) = (table.m as usize, table.n as usize);
        let kl = left.k;
        let sink = kl * m;
        let np = sink + 1;
        let halt = 1u64 << sink;
        let mut acts = [Action::Halt; 16];
        let mut lefts: [(usize, usize, usize, usize); 16] = [(0, 0, 0, 0); 16];
        let mut nlefts = 0usize;
        for q in 0..m {
            for s in 0..n {
                let act = Table::decode(table.m, table.cells[q * n + s]);
                acts[q * n + s] = act;
                if let Action::Step {
                    write,
                    dir: Dir::Left,
                    next,
                } = act
                {
                    lefts[nlefts] = (q, s, write as usize, next as usize);
                    nlefts += 1;
                }
            }
        }
        let t_len = n * np;
        let mut t_stack = [0u64; 256];
        let mut t_heap = Vec::new();
        let t: &mut [u64] = if t_len <= 256 {
            &mut t_stack[..t_len]
        } else {
            t_heap.resize(t_len, 0u64);
            &mut t_heap
        };
        for x in 0..n {
            t[x * np + sink] = halt;
        }
        for a in 0..kl {
            for q in 0..m {
                for s in 0..n {
                    t[s * np + a * m + q] = match acts[q * n + s] {
                        Action::Halt => halt,
                        Action::Step {
                            write,
                            dir: Dir::Right,
                            next,
                        } => 1u64 << (left.d[a * n + write as usize] as usize * m + next as usize),
                        Action::Step { .. } => 0,
                    };
                }
            }
        }
        let left_moves = &lefts[..nlefts];
        if !left_moves.is_empty() {
            let mut dirty = [!0u64; 16];
            loop {
                let mut next_dirty = [0u64; 16];
                let mut changed = false;
                for &(q, s, w, next) in left_moves {
                    let dw = dirty[w];
                    let s_base = s * np;
                    let w_base = w * np;
                    for a2 in 0..kl {
                        let p2 = a2 * m + next;
                        let p2_bit = 1u64 << p2;
                        for x in 0..n {
                            let set = t[x * np + p2];
                            if set == 0 || ((dirty[x] & p2_bit) == 0 && (set & dw) == 0) {
                                continue;
                            }
                            let a = left.d[a2 * n + x] as usize;
                            let mut rem = set;
                            let mut add = 0u64;
                            while rem != 0 {
                                add |= t[w_base + rem.trailing_zeros() as usize];
                                rem &= rem - 1;
                            }
                            let dst_p = a * m + q;
                            let cell = &mut t[s_base + dst_p];
                            if *cell | add != *cell {
                                *cell |= add;
                                next_dirty[s] |= 1u64 << dst_p;
                                changed = true;
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
                dirty = next_dirty;
            }
        }
        let mut rev_stack = [0u64; 256];
        let mut rev_heap = Vec::new();
        let rev: &mut [u64] = if t_len <= 256 {
            &mut rev_stack[..t_len]
        } else {
            rev_heap.resize(t_len, 0u64);
            &mut rev_heap
        };
        for x in 0..n {
            let base = x * np;
            for p in 0..np {
                let mut dst = t[base + p];
                let p_bit = 1u64 << p;
                while dst != 0 {
                    rev[base + dst.trailing_zeros() as usize] |= p_bit;
                    dst &= dst - 1;
                }
            }
        }
        let pre = |x: usize, mut set: u64| -> u64 {
            let base = x * np;
            let mut out = 0u64;
            while set != 0 {
                out |= rev[base + set.trailing_zeros() as usize];
                set &= set - 1;
            }
            out
        };
        let mut blank = halt;
        loop {
            let next = blank | pre(0, blank);
            if next == blank {
                break;
            }
            blank = next;
        }
        let mut sets = Vec::with_capacity(max_states.min(32));
        sets.push(blank);
        let mut set_map: Option<FxMap<u64, u32>> = None;
        let mut dr: Vec<u32> = Vec::with_capacity(max_states.min(32) * n);
        let mut i = 0;
        while i < sets.len() {
            let cur_set = sets[i];
            for x in 0..n {
                let set = pre(x, cur_set);
                let found = if let Some(ref map) = set_map {
                    map.get(&set).copied()
                } else {
                    sets.iter().position(|&s| s == set).map(|p| p as u32)
                };
                let j = match found {
                    Some(j) => j,
                    None => {
                        if sets.len() >= max_states {
                            return None;
                        }
                        let id = sets.len() as u32;
                        sets.push(set);
                        if let Some(ref mut map) = set_map {
                            map.insert(set, id);
                        } else if sets.len() > 16 {
                            let mut m_map = FxMap::with_capacity_and_hasher(
                                max_states.min(64),
                                Default::default(),
                            );
                            for (idx, &v) in sets.iter().enumerate() {
                                m_map.insert(v, idx as u32);
                            }
                            set_map = Some(m_map);
                        }
                        id
                    }
                };
                dr.push(j);
            }
            i += 1;
        }
        let kr = sets.len();
        let mut out = Mitm::over(m, n, left.clone(), Side { k: kr, d: dr });
        for a in 0..kl {
            for q in 0..m {
                for s in 0..n {
                    let ts = t[s * np + a * m + q];
                    let row_base = ((a * m + q) * n + s) * kr;
                    if ts == 0 {
                        out.nonhalt[row_base..row_base + kr].fill(true);
                    } else if ts & halt == 0 {
                        for (b, &set) in sets.iter().enumerate() {
                            out.nonhalt[row_base + b] = ts & set == 0;
                        }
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
        let (m, n, kl, kr) = (c.m, c.n, c.kr, right.k);
        let mut nonhalt = vec![false; kl * m * n * kr];
        for a in 0..kl {
            for q in 0..m {
                for s in 0..n {
                    let dst_base = ((a * m + q) * n + s) * kr;
                    let c_qs = (q * n + s) * kl + a;
                    let c_stride = m * n * kl;
                    for b in 0..kr {
                        nonhalt[dst_base + b] = c.nonhalt[b * c_stride + c_qs];
                    }
                }
            }
        }
        Some(Mitm {
            m,
            n,
            kl,
            kr,
            dl: c.dr,
            dr: right.d.clone(),
            nonhalt,
        })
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
        let kp1 = k + 1;
        let mut acts = [Action::Halt; 16];
        for i in 0..m * n {
            acts[i] = Table::decode(table.m, table.cells[i]);
        }
        let shift = |a: usize, x: usize| (a * n + x) % k;
        // allowed_l[a * n + x]: a left half-tape with window `a` may be extended by `x`.
        let mut allowed_l = vec![false; k * n];
        let mut allowed_r = vec![false; k * n];
        allowed_l[0] = true;
        allowed_r[0] = true;
        let mut a0 = 0usize;
        for &c in &cells[..head] {
            allowed_l[a0 * n + c as usize] = true;
            a0 = shift(a0, c as usize);
        }
        let mut b0 = 0usize;
        for &c in cells[head + 1..].iter().rev() {
            allowed_r[b0 * n + c as usize] = true;
            b0 = shift(b0, c as usize);
        }

        // Write marks directly into the output `nonhalt` table (stride `k + 1`)
        // to avoid allocating and copying a second `(k * m * n * k)` table.
        let mut nonhalt = vec![false; kp1 * m * n * kp1];
        let idx = |a: usize, q: usize, s: usize, b: usize| ((a * m + q) * n + s) * kp1 + b;

        // Worklist BFS over newly marked `(a, q, s, b)` entries, indexed by far
        // window so newly-allowed transitions trigger only matching marked entries.
        let mut queue: Vec<(u32, u8, u8, u32)> = Vec::with_capacity(256);
        let mut by_right: Vec<Vec<(u32, u8, u8)>> = vec![Vec::new(); k];
        let mut by_left: Vec<Vec<(u32, u8, u8)>> = vec![Vec::new(); k];

        let s0 = cells[head] as usize;
        if acts[state * n + s0] == Action::Halt {
            return None;
        }
        nonhalt[idx(a0, state, s0, b0)] = true;
        queue.push((a0 as u32, state as u8, s0 as u8, b0 as u32));

        let mut head_q = 0usize;
        while head_q < queue.len() {
            let (a_u32, q_u8, s_u8, b_u32) = queue[head_q];
            head_q += 1;
            let (a, q, s, b) = (a_u32 as usize, q_u8 as usize, s_u8 as usize, b_u32 as usize);
            let Action::Step { write, dir, next } = acts[q * n + s] else {
                return None;
            };
            let (w, q2) = (write as usize, next as usize);
            match dir {
                Dir::Right => {
                    by_right[b].push((a_u32, q_u8, s_u8));
                    let edge = a * n + w;
                    if !allowed_l[edge] {
                        allowed_l[edge] = true;
                        // Every marked left-moving entry with `a_m = (a % top) * n + w`
                        // can now step into `a2 = a` reading `x = w`.
                        let far_a = (a % top) * n + w;
                        for &(bm_u32, qm_u8, sm_u8) in &by_left[far_a] {
                            let Action::Step {
                                write: wm,
                                next: qm2,
                                ..
                            } = acts[qm_u8 as usize * n + sm_u8 as usize]
                            else {
                                continue;
                            };
                            let b2 = shift(bm_u32 as usize, wm as usize);
                            let qm2 = qm2 as usize;
                            let id = idx(a, qm2, w, b2);
                            if !nonhalt[id] {
                                if acts[qm2 * n + w] == Action::Halt {
                                    return None;
                                }
                                nonhalt[id] = true;
                                queue.push((a as u32, qm2 as u8, w as u8, b2 as u32));
                            }
                        }
                    }
                    let a2 = shift(a, w);
                    let x = b % n;
                    let b_div = b / n;
                    for y in 0..n {
                        let b2 = b_div + y * top;
                        if !allowed_r[b2 * n + x] {
                            continue;
                        }
                        let id = idx(a2, q2, x, b2);
                        if !nonhalt[id] {
                            if acts[q2 * n + x] == Action::Halt {
                                return None;
                            }
                            nonhalt[id] = true;
                            queue.push((a2 as u32, q2 as u8, x as u8, b2 as u32));
                        }
                    }
                }
                Dir::Left => {
                    by_left[a].push((b_u32, q_u8, s_u8));
                    let edge = b * n + w;
                    if !allowed_r[edge] {
                        allowed_r[edge] = true;
                        // Every marked right-moving entry with `b_m = (b % top) * n + w`
                        // can now step into `b2 = b` reading `x = w`.
                        let far_b = (b % top) * n + w;
                        for &(am_u32, qm_u8, sm_u8) in &by_right[far_b] {
                            let Action::Step {
                                write: wm,
                                next: qm2,
                                ..
                            } = acts[qm_u8 as usize * n + sm_u8 as usize]
                            else {
                                continue;
                            };
                            let a2 = shift(am_u32 as usize, wm as usize);
                            let qm2 = qm2 as usize;
                            let id = idx(a2, qm2, w, b);
                            if !nonhalt[id] {
                                if acts[qm2 * n + w] == Action::Halt {
                                    return None;
                                }
                                nonhalt[id] = true;
                                queue.push((a2 as u32, qm2 as u8, w as u8, b as u32));
                            }
                        }
                    }
                    let b2 = shift(b, w);
                    let x = a % n;
                    let a_div = a / n;
                    for y in 0..n {
                        let a2 = a_div + y * top;
                        if !allowed_l[a2 * n + x] {
                            continue;
                        }
                        let id = idx(a2, q2, x, b2);
                        if !nonhalt[id] {
                            if acts[q2 * n + x] == Action::Halt {
                                return None;
                            }
                            nonhalt[id] = true;
                            queue.push((a2 as u32, q2 as u8, x as u8, b2 as u32));
                        }
                    }
                }
            }
        }

        // Windows are states `0..k`, state `k` is dead.
        let side = |allowed: &[bool]| -> Vec<u32> {
            let mut d = vec![k as u32; kp1 * n];
            for a in 0..k {
                for x in 0..n {
                    if allowed[a * n + x] {
                        d[a * n + x] = shift(a, x) as u32;
                    }
                }
            }
            d
        };
        Some(Mitm {
            m,
            n,
            kl: kp1,
            kr: kp1,
            dl: side(&allowed_l),
            dr: side(&allowed_r),
            nonhalt,
        })
    }

    #[inline]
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
        let mut acts = [Action::Halt; 16];
        // Predecessors by next state `q2` for Right and Left moves: `(q, s, write)`.
        let mut right_preds: [Vec<(usize, usize, usize)>; 16] = std::array::from_fn(|_| Vec::new());
        let mut left_preds: [Vec<(usize, usize, usize)>; 16] = std::array::from_fn(|_| Vec::new());
        for q in 0..m {
            for s in 0..n {
                let act = Table::decode(table.m, table.cells[q * n + s]);
                acts[q * n + s] = act;
                if let Action::Step { write, dir, next } = act {
                    match dir {
                        Dir::Right => right_preds[next as usize].push((q, s, write as usize)),
                        Dir::Left => left_preds[next as usize].push((q, s, write as usize)),
                    }
                }
            }
        }
        // Reverse automaton maps: `inv_dl[w * kl + a2]` = list of `a` with `dl[a * n + w] == a2`.
        let mut inv_dl = vec![Vec::<u32>::new(); n * kl];
        for a in 0..kl {
            for w in 0..n {
                inv_dl[w * kl + self.dl[a * n + w] as usize].push(a as u32);
            }
        }
        let mut inv_dr = vec![Vec::<u32>::new(); n * kr];
        for b in 0..kr {
            for w in 0..n {
                inv_dr[w * kr + self.dr[b * n + w] as usize].push(b as u32);
            }
        }
        let mut queue: Vec<(u32, u8, u8, u32)> = Vec::new();
        for a in 0..kl {
            for q in 0..m {
                for s in 0..n {
                    let live = acts[q * n + s] != Action::Halt;
                    let base = ((a * m + q) * n + s) * kr;
                    self.nonhalt[base..base + kr].fill(live);
                    if !live {
                        for b in 0..kr {
                            queue.push((a as u32, q as u8, s as u8, b as u32));
                        }
                    }
                }
            }
        }
        let mut head = 0usize;
        while head < queue.len() {
            let (a2_u, q2_u, x_u, b2_u) = queue[head];
            head += 1;
            let (a2, q2, x, b2) = (a2_u as usize, q2_u as usize, x_u as usize, b2_u as usize);
            // Predecessors that moved Right into `(a2, q2, x, b2)`:
            // `b = dr[b2, x]`, `dl[a, w] = a2`.
            if !right_preds[q2].is_empty() {
                let b = self.dr[b2 * n + x] as usize;
                for &(q, s, w) in &right_preds[q2] {
                    for &a_u in &inv_dl[w * kl + a2] {
                        let a = a_u as usize;
                        let i = ((a * m + q) * n + s) * kr + b;
                        if self.nonhalt[i] {
                            self.nonhalt[i] = false;
                            queue.push((a_u, q as u8, s as u8, b as u32));
                        }
                    }
                }
            }
            // Predecessors that moved Left into `(a2, q2, x, b2)`:
            // `a = dl[a2, x]`, `dr[b, w] = b2`.
            if !left_preds[q2].is_empty() {
                let a = self.dl[a2 * n + x] as usize;
                for &(q, s, w) in &left_preds[q2] {
                    let row_base = ((a * m + q) * n + s) * kr;
                    for &b_u in &inv_dr[w * kr + b2] {
                        let b = b_u as usize;
                        let i = row_base + b;
                        if self.nonhalt[i] {
                            self.nonhalt[i] = false;
                            queue.push((a as u32, q as u8, s as u8, b_u));
                        }
                    }
                }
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
        let mut in_dl = vec![false; kl];
        for &a in &self.dl {
            in_dl[a as usize] = true;
        }
        let mut in_dr = vec![false; kr];
        for &b in &self.dr {
            in_dr[b as usize] = true;
        }
        let nonhalt = &self.nonhalt;
        let dl = &self.dl;
        let dr = &self.dr;
        for q in 0..m {
            for s in 0..n {
                match Table::decode(table.m, table.cells[q * n + s]) {
                    Action::Halt => {
                        for a in 0..kl {
                            let row = &nonhalt
                                [((a * m + q) * n + s) * kr..((a * m + q) * n + s + 1) * kr];
                            if in_dl[a] {
                                if row.iter().any(|&v| v) {
                                    return false;
                                }
                            } else {
                                for b in 0..kr {
                                    if in_dr[b] && row[b] {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                    Action::Step {
                        write,
                        dir: Dir::Right,
                        next,
                    } => {
                        let (w, q2) = (write as usize, next as usize);
                        for a in 0..kl {
                            let src_row = ((a * m + q) * n + s) * kr;
                            let a2 = dl[a * n + w] as usize;
                            let dst_q = (a2 * m + q2) * n;
                            for b2 in 0..kr {
                                let dr_base = b2 * n;
                                for x in 0..n {
                                    let b = dr[dr_base + x] as usize;
                                    if nonhalt[src_row + b] && !nonhalt[(dst_q + x) * kr + b2] {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                    Action::Step {
                        write,
                        dir: Dir::Left,
                        next,
                    } => {
                        let (w, q2) = (write as usize, next as usize);
                        for a2 in 0..kl {
                            let dl_base = a2 * n;
                            let dst_q = (a2 * m + q2) * n;
                            for x in 0..n {
                                let a = dl[dl_base + x] as usize;
                                let src_row = ((a * m + q) * n + s) * kr;
                                let dst_row = (dst_q + x) * kr;
                                for b in 0..kr {
                                    if nonhalt[src_row + b] {
                                        let b2 = dr[b * n + w] as usize;
                                        if !nonhalt[dst_row + b2] {
                                            return false;
                                        }
                                    }
                                }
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
        crate::rank::bits_hex(&self.nonhalt)
    }

    /// The certificate as a Lean term of type `Utmost.Mitm`, in the shape
    /// `Utmost.Mitm.ofTables` reads, with `sep` before each of its three tables.
    pub fn lean_term(&self, sep: &str) -> String {
        use std::fmt::Write;
        let hex = self.bits_hex();
        let mut out = String::with_capacity(
            64 + (self.dl.len() + self.dr.len()) * 4 + hex.len() + sep.len() * 3,
        );
        let _ = write!(
            out,
            "Utmost.Mitm.ofTables {} {} {} {}{sep}[",
            self.m, self.n, self.kl, self.kr
        );
        for (i, &x) in self.dl.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{x}");
        }
        out.push(']');
        out.push_str(sep);
        out.push('[');
        for (i, &x) in self.dr.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{x}");
        }
        out.push(']');
        out.push_str(sep);
        out.push_str(&hex);
        out
    }

    /// Emit `def <name> : Utmost.Mitm`.
    pub fn emit_lean(&self, name: &str) -> String {
        format!(
            "def {name} : Utmost.Mitm :=\n  {}\n",
            self.lean_term("\n    ")
        )
    }

    /// The marked set alone as a Lean term of type `Nat → Nat → Nat → Nat →
    /// Bool`, in the shape `Utmost.Mitm.marksOfBits` reads: a second marked
    /// set over the side automata of another certificate.
    pub fn lean_marks(&self) -> String {
        format!(
            "Utmost.Mitm.marksOfBits {} {} {} {}",
            self.m,
            self.n,
            self.kr,
            self.bits_hex()
        )
    }

    /// The least set of classes that contains the marked classes of `self`
    /// and every class a step leads to from one of its classes outside
    /// `stop`, over the side automata of `self` (`stop` over the same). With
    /// `stop` a closed set, the union of the two is then closed. `Err` holds
    /// a path of classes `(a, q, s, b)` from a marked class of `self` to a
    /// halting class outside `stop`, if one is reached.
    pub fn forward_closure(
        &self,
        table: &Table,
        stop: &Mitm,
    ) -> Result<Mitm, Vec<(usize, usize, usize, usize)>> {
        self.forward_closure_from(table, stop, false)
    }

    /// As [`Mitm::forward_closure`], with the marked classes of `self` taken
    /// a step from even where `stop` marks them if `expand_starts`.
    pub fn forward_closure_from(
        &self,
        table: &Table,
        stop: &Mitm,
        expand_starts: bool,
    ) -> Result<Mitm, Vec<(usize, usize, usize, usize)>> {
        assert!(
            self.dl == stop.dl && self.dr == stop.dr,
            "the two marked sets are over different automata"
        );
        let (m, n, kl, kr) = (self.m, self.n, self.kl, self.kr);
        let len = self.nonhalt.len();
        let mut seen = vec![false; len];
        let mut parent = vec![usize::MAX; len];
        let mut queue: Vec<usize> = Vec::new();
        for (i, &x) in self.nonhalt.iter().enumerate() {
            if x {
                seen[i] = true;
                queue.push(i);
            }
        }
        let decode = |i: usize| {
            let b = i % kr;
            let r = i / kr;
            let s = r % n;
            let r = r / n;
            (r / m, r % m, s, b)
        };
        let path = |parent: &Vec<usize>, mut i: usize| {
            let mut out = vec![decode(i)];
            while parent[i] != usize::MAX {
                i = parent[i];
                out.push(decode(i));
            }
            out.reverse();
            out
        };
        let starts = queue.len();
        let mut head = 0;
        while head < queue.len() {
            let i = queue[head];
            head += 1;
            if stop.nonhalt[i] && (head > starts || !expand_starts) {
                continue;
            }
            let (a, q, s, b) = decode(i);
            let mut push = |j: usize, seen: &mut Vec<bool>, queue: &mut Vec<usize>| {
                if !seen[j] {
                    seen[j] = true;
                    parent[j] = i;
                    queue.push(j);
                }
            };
            match Table::decode(table.m, table.cells[q * n + s]) {
                Action::Halt => return Err(path(&parent, i)),
                Action::Step {
                    write,
                    dir: Dir::Right,
                    next,
                } => {
                    let a2 = self.dl[a * n + write as usize] as usize;
                    for b2 in 0..kr {
                        for x in 0..n {
                            if self.dr[b2 * n + x] as usize == b {
                                push(self.idx(a2, next as usize, x, b2), &mut seen, &mut queue);
                            }
                        }
                    }
                }
                Action::Step {
                    write,
                    dir: Dir::Left,
                    next,
                } => {
                    let b2 = self.dr[b * n + write as usize] as usize;
                    for a2 in 0..kl {
                        for x in 0..n {
                            if self.dl[a2 * n + x] as usize == a {
                                push(self.idx(a2, next as usize, x, b2), &mut seen, &mut queue);
                            }
                        }
                    }
                }
            }
        }
        Ok(Mitm {
            nonhalt: seen,
            ..self.clone()
        })
    }

    /// This certificate with the classes of `more` marked as well. Both are
    /// over the same side automata.
    pub fn with_marks(&self, more: &Mitm) -> Mitm {
        assert!(
            self.dl == more.dl && self.dr == more.dr,
            "the two marked sets are over different automata"
        );
        let nonhalt = self
            .nonhalt
            .iter()
            .zip(&more.nonhalt)
            .map(|(&x, &y)| x || y)
            .collect();
        Mitm {
            nonhalt,
            ..self.clone()
        }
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
        for spec in [
            "1LB1RB---_2RA0LB1LB",
            "---0LA1RB_2RB1LA0LB",
            "1LA0RA1LB_2RA0RB---",
        ] {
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
                for cell in &mut t.cells[..m * n] {
                    *cell = if next() % 6 == 0 {
                        0
                    } else {
                        1 + (next() % (radix - 1)) as u8
                    };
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
        assert!(
            learned.marked() * trivial.nonhalt.len() > trivial.marked() * learned.nonhalt.len()
        );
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
                for cell in &mut t.cells[..m * n] {
                    *cell = if next() % 6 == 0 {
                        0
                    } else {
                        1 + (next() % (radix - 1)) as u8
                    };
                }
                for depth in 0..=2 {
                    let side = Side::window(n, depth);
                    for c in [
                        Mitm::from_left(&t, &side, 256),
                        Mitm::from_right(&t, &side, 256),
                    ] {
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
            [
                Mitm::from_left(&t, &side, 256),
                Mitm::from_right(&t, &side, 256),
            ]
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

    /// The forward closure of a closed set's own classes is the set, and the
    /// closure of the blank start class lies inside any closed set holding it.
    #[test]
    fn forward_closure_of_a_closed_set_is_itself() {
        for spec in ["1LB1RB---_2RA0LB1LB", "---0LA1RB_2RB1LA0LB"] {
            let t = table(spec);
            let mut c = Mitm::over(2, 3, Side::window(3, 2), Side::window(3, 2));
            c.mark_greatest_closed(&t);
            let empty = Mitm {
                nonhalt: vec![false; c.nonhalt.len()],
                ..c.clone()
            };
            assert_eq!(
                c.forward_closure(&t, &empty).unwrap().nonhalt,
                c.nonhalt,
                "{spec}"
            );
            let i = c.idx(0, 0, 0, 0);
            if c.nonhalt[i] {
                let mut start = empty.clone();
                start.nonhalt[i] = true;
                let cl = start.forward_closure(&t, &empty).unwrap();
                assert!(cl.check(&t), "{spec}");
                assert!(cl.nonhalt.iter().zip(&c.nonhalt).all(|(&x, &y)| !x || y));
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
