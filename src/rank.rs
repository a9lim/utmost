//! Ranks: why every run outside a closed set ends.
//!
//! A [`Mitm`] certificate gives a closed set `N` of configurations that never
//! halt. A decider also needs every run from outside `N` to halt or enter
//! `N`, and the proof of that is a *rank*: a list of [`Level`]s whose values,
//! compared lexicographically, fall at every step taken outside `N`.
//!
//! A level is a weighted automaton over the certificate's own side automata.
//! It carries a row vector along the left half-tape (from the far end toward
//! the head, multiplying by `AL[a, x]` when the left automaton in state `a`
//! reads `x`), a column vector along the right half-tape likewise with
//! `AR[b, x]`, and a matrix `W` per class; the value of a configuration is
//! `l · W · r`. Matrices over the naturals can grow exponentially in the tape
//! length, which the slowest machines need, and a step is still checked one
//! class transition at a time: a step from class `c` to class `c'` replaces
//! `W[c] · AR` by `AL · W[c']` (or the mirror image), so the value does not
//! rise if the first matrix is at least the second entrywise, and it falls if
//! in addition the top-left entry is larger.
//!
//! [`check`] is that test, the mirror of the Lean checker, and the only thing
//! a rank is trusted for. [`search`] finds ranks: it removes class transitions
//! level by level, each level weak on every transition still present and
//! strict on those it removes. A level comes for free from the class graph
//! when the remaining transitions do not form one strongly connected piece
//! ([`free_level`]), and otherwise from the SAT solver of [`crate::sat`] with
//! matrix entries bounded by a small number.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

use crate::enumerate::Table;
use crate::regular::Mitm;
use crate::sat::{Lit, Nat, Outcome, Solver};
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
}

type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

/// One level of a rank over a certificate with `kl × kr` side states for an
/// `(m, n)` machine: dimension `d`, and tables of `d × d` matrices over the
/// naturals, row-major.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Level {
    pub d: usize,
    /// Row vector for the blank left half-tape.
    pub l0: Vec<u32>,
    /// Column vector for the blank right half-tape.
    pub r0: Vec<u32>,
    /// `al[((a * n + x) * d + i) * d + j]`: left state `a` reads `x`.
    pub al: Vec<u32>,
    /// `ar[((b * n + x) * d + i) * d + j]`: right state `b` reads `x`.
    pub ar: Vec<u32>,
    /// `w[((((a * m + q) * n + s) * kr + b) * d + i) * d + j]`.
    pub w: Vec<u32>,
}

/// One class transition outside the marked set: a step of the machine from
/// class `src` to class `dst`, with the cell that comes into view fixed.
///
/// Moving right from `(a, q, s, dR(b', x))` on `(q, s) ↦ (w, R, q')` to
/// `(dL(a, w), q', x, b')`: `near = a·n + w` names `AL[a, w]` and
/// `far = b'·n + x` names `AR[b', x]`. Moving left from `(dL(a', x), q, s, b)`
/// on `(q, s) ↦ (w, L, q')` to `(a', q', x, dR(b, w))`: `near = b·n + w` names
/// `AR[b, w]` and `far = a'·n + x` names `AL[a', x]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Transition {
    pub right: bool,
    /// Class index `((a * m + q) * n + s) * kr + b` of the source.
    pub src: u32,
    pub dst: u32,
    pub near: u32,
    pub far: u32,
}

/// How a level behaves on a transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fall {
    /// Some entry of the source side is below the target side's.
    Fails,
    /// Entrywise at least, top-left entries equal.
    Weak,
    /// Entrywise at least, top-left entry larger.
    Strict,
}

/// Whether the certificate's tables have the sizes and ranges its header
/// claims, so that indexing by class is safe.
fn sized(c: &Mitm, table: &Table) -> bool {
    (table.m as usize, table.n as usize) == (c.m, c.n)
        && c.kl >= 1
        && c.kr >= 1
        && c.dl.len() == c.kl * c.n
        && c.dr.len() == c.kr * c.n
        && c.nonhalt.len() == c.kl * c.m * c.n * c.kr
        && c.dl.iter().all(|&a| (a as usize) < c.kl)
        && c.dr.iter().all(|&b| (b as usize) < c.kr)
}

/// Every class transition of `table` over the certificate `c` whose source
/// and target are both unmarked. Halting entries give none.
pub fn transitions(c: &Mitm, table: &Table) -> Vec<Transition> {
    let (m, n, kl, kr) = (c.m, c.n, c.kl, c.kr);
    assert!(
        sized(c, table),
        "certificate tables do not match their header"
    );
    let class = |a: usize, q: usize, s: usize, b: usize| ((a * m + q) * n + s) * kr + b;
    let mut out = Vec::new();
    for q in 0..m {
        for s in 0..n {
            let Action::Step { write, dir, next } = Table::decode(table.m, table.cells[q * n + s])
            else {
                continue;
            };
            let (w, q2) = (write as usize, next as usize);
            match dir {
                Dir::Right => {
                    for a in 0..kl {
                        let a2 = c.dl[a * n + w] as usize;
                        for b2 in 0..kr {
                            for x in 0..n {
                                let b = c.dr[b2 * n + x] as usize;
                                let (src, dst) = (class(a, q, s, b), class(a2, q2, x, b2));
                                if !c.nonhalt[src] && !c.nonhalt[dst] {
                                    out.push(Transition {
                                        right: true,
                                        src: src as u32,
                                        dst: dst as u32,
                                        near: (a * n + w) as u32,
                                        far: (b2 * n + x) as u32,
                                    });
                                }
                            }
                        }
                    }
                }
                Dir::Left => {
                    for a2 in 0..kl {
                        for x in 0..n {
                            let a = c.dl[a2 * n + x] as usize;
                            for b in 0..kr {
                                let b2 = c.dr[b * n + w] as usize;
                                let (src, dst) = (class(a, q, s, b), class(a2, q2, x, b2));
                                if !c.nonhalt[src] && !c.nonhalt[dst] {
                                    out.push(Transition {
                                        right: false,
                                        src: src as u32,
                                        dst: dst as u32,
                                        near: (b * n + w) as u32,
                                        far: (a2 * n + x) as u32,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

/// The product of two `d × d` matrices with small entries, exactly.
fn product(d: usize, p: &[u32], q: &[u32]) -> Vec<u128> {
    let mut out = vec![0u128; d * d];
    for i in 0..d {
        for k in 0..d {
            let pik = p[i * d + k] as u128;
            if pik != 0 {
                for j in 0..d {
                    out[i * d + j] += pik * q[k * d + j] as u128;
                }
            }
        }
    }
    out
}

impl Level {
    /// The level with every matrix zero except `AL` and `AR`, which are the
    /// identity, and `l0`, `r0` the first unit vector.
    fn blank(c: &Mitm, d: usize) -> Level {
        let unit = |count: usize| {
            let mut v = vec![0u32; count * d * d];
            for i in 0..count {
                for k in 0..d {
                    v[(i * d + k) * d + k] = 1;
                }
            }
            v
        };
        let mut e0 = vec![0u32; d];
        e0[0] = 1;
        Level {
            d,
            l0: e0.clone(),
            r0: e0,
            al: unit(c.kl * c.n),
            ar: unit(c.kr * c.n),
            w: vec![0; c.kl * c.m * c.n * c.kr * d * d],
        }
    }

    #[inline]
    fn mat<'a>(&self, table: &'a [u32], index: u32) -> &'a [u32] {
        let dd = self.d * self.d;
        let off = index as usize * dd;
        &table[off..off + dd]
    }

    /// The two sides of a transition's inequality: `W[src] · AR[far]` against
    /// `AL[near] · W[dst]` moving right, `AL[far] · W[src]` against
    /// `W[dst] · AR[near]` moving left.
    pub fn sides(&self, t: &Transition) -> (Vec<u128>, Vec<u128>) {
        let d = self.d;
        if t.right {
            (
                product(d, self.mat(&self.w, t.src), self.mat(&self.ar, t.far)),
                product(d, self.mat(&self.al, t.near), self.mat(&self.w, t.dst)),
            )
        } else {
            (
                product(d, self.mat(&self.al, t.far), self.mat(&self.w, t.src)),
                product(d, self.mat(&self.w, t.dst), self.mat(&self.ar, t.near)),
            )
        }
    }

    /// Whether the level is weak or strict on `t`.
    #[inline]
    pub fn fall(&self, t: &Transition) -> Fall {
        let d = self.d;
        let (xp, xq, yp, yq) = if t.right {
            (
                self.mat(&self.w, t.src),
                self.mat(&self.ar, t.far),
                self.mat(&self.al, t.near),
                self.mat(&self.w, t.dst),
            )
        } else {
            (
                self.mat(&self.al, t.far),
                self.mat(&self.w, t.src),
                self.mat(&self.w, t.dst),
                self.mat(&self.ar, t.near),
            )
        };
        match d {
            1 => {
                let x = xp[0] as u64 * xq[0] as u64;
                let y = yp[0] as u64 * yq[0] as u64;
                if x < y {
                    Fall::Fails
                } else if x > y {
                    Fall::Strict
                } else {
                    Fall::Weak
                }
            }
            2 => {
                let x00 = xp[0] as u128 * xq[0] as u128 + xp[1] as u128 * xq[2] as u128;
                let y00 = yp[0] as u128 * yq[0] as u128 + yp[1] as u128 * yq[2] as u128;
                if x00 < y00 {
                    return Fall::Fails;
                }
                let x01 = xp[0] as u128 * xq[1] as u128 + xp[1] as u128 * xq[3] as u128;
                let y01 = yp[0] as u128 * yq[1] as u128 + yp[1] as u128 * yq[3] as u128;
                if x01 < y01 {
                    return Fall::Fails;
                }
                let x10 = xp[2] as u128 * xq[0] as u128 + xp[3] as u128 * xq[2] as u128;
                let y10 = yp[2] as u128 * yq[0] as u128 + yp[3] as u128 * yq[2] as u128;
                if x10 < y10 {
                    return Fall::Fails;
                }
                let x11 = xp[2] as u128 * xq[1] as u128 + xp[3] as u128 * xq[3] as u128;
                let y11 = yp[2] as u128 * yq[1] as u128 + yp[3] as u128 * yq[3] as u128;
                if x11 < y11 {
                    return Fall::Fails;
                }
                if x00 > y00 {
                    Fall::Strict
                } else {
                    Fall::Weak
                }
            }
            3 => {
                let mut strict = false;
                for i in 0..3 {
                    let row = i * 3;
                    let (p0, p1, p2) = (xp[row] as u128, xp[row + 1] as u128, xp[row + 2] as u128);
                    let (r0, r1, r2) = (yp[row] as u128, yp[row + 1] as u128, yp[row + 2] as u128);
                    for j in 0..3 {
                        let x =
                            p0 * xq[j] as u128 + p1 * xq[3 + j] as u128 + p2 * xq[6 + j] as u128;
                        let y =
                            r0 * yq[j] as u128 + r1 * yq[3 + j] as u128 + r2 * yq[6 + j] as u128;
                        if x < y {
                            return Fall::Fails;
                        }
                        if i == 0 && j == 0 && x > y {
                            strict = true;
                        }
                    }
                }
                if strict {
                    Fall::Strict
                } else {
                    Fall::Weak
                }
            }
            _ => {
                let mut strict = false;
                for i in 0..d {
                    let row = i * d;
                    for j in 0..d {
                        let mut x = 0u128;
                        let mut y = 0u128;
                        for k in 0..d {
                            x += xp[row + k] as u128 * xq[k * d + j] as u128;
                            y += yp[row + k] as u128 * yq[k * d + j] as u128;
                        }
                        if x < y {
                            return Fall::Fails;
                        }
                        if i == 0 && j == 0 && x > y {
                            strict = true;
                        }
                    }
                }
                if strict {
                    Fall::Strict
                } else {
                    Fall::Weak
                }
            }
        }
    }

    /// The shape a level has to have over `c`: tables of the right sizes, a
    /// positive first entry in both blank vectors and in the top-left corner
    /// of every `AL` and `AR` matrix, and blank vectors that reading a blank
    /// from the start state leaves alone.
    pub fn shape(&self, c: &Mitm) -> bool {
        let d = self.d;
        if d == 0
            || self.l0.len() != d
            || self.r0.len() != d
            || self.al.len() != c.kl * c.n * d * d
            || self.ar.len() != c.kr * c.n * d * d
            || self.w.len() != c.kl * c.m * c.n * c.kr * d * d
        {
            return false;
        }
        if self.l0[0] == 0 || self.r0[0] == 0 {
            return false;
        }
        if self.al.chunks(d * d).any(|mat| mat[0] == 0)
            || self.ar.chunks(d * d).any(|mat| mat[0] == 0)
        {
            return false;
        }
        let (al, ar) = (&self.al[..d * d], &self.ar[..d * d]);
        (0..d).all(|j| {
            (0..d)
                .map(|i| self.l0[i] as u128 * al[i * d + j] as u128)
                .sum::<u128>()
                == self.l0[j] as u128
        }) && (0..d).all(|i| {
            (0..d)
                .map(|j| ar[i * d + j] as u128 * self.r0[j] as u128)
                .sum::<u128>()
                == self.r0[i] as u128
        })
    }

    /// The level's value on the configuration with machine state `state`,
    /// tape `cells` (blank outside) and the head on `cells[head]`; `None` if
    /// it does not fit in 128 bits.
    pub fn value(&self, c: &Mitm, state: usize, cells: &[u8], head: usize) -> Option<u128> {
        let (d, n) = (self.d, c.n);
        let mut l: Vec<u128> = self.l0.iter().map(|&v| v as u128).collect();
        let mut a = 0usize;
        for &x in &cells[..head] {
            let mat = self.mat(&self.al, (a * n + x as usize) as u32);
            let mut next = vec![0u128; d];
            for i in 0..d {
                for j in 0..d {
                    next[j] = next[j].checked_add(l[i].checked_mul(mat[i * d + j] as u128)?)?;
                }
            }
            l = next;
            a = c.dl[a * n + x as usize] as usize;
        }
        let mut r: Vec<u128> = self.r0.iter().map(|&v| v as u128).collect();
        let mut b = 0usize;
        for &x in cells[head + 1..].iter().rev() {
            let mat = self.mat(&self.ar, (b * n + x as usize) as u32);
            let mut next = vec![0u128; d];
            for i in 0..d {
                for j in 0..d {
                    next[i] = next[i].checked_add(r[j].checked_mul(mat[i * d + j] as u128)?)?;
                }
            }
            r = next;
            b = c.dr[b * n + x as usize] as usize;
        }
        let class = ((a * c.m + state) * n + cells[head] as usize) * c.kr + b;
        let mat = self.mat(&self.w, class as u32);
        let mut total = 0u128;
        for i in 0..d {
            for j in 0..d {
                let term = l[i]
                    .checked_mul(mat[i * d + j] as u128)?
                    .checked_mul(r[j])?;
                total = total.checked_add(term)?;
            }
        }
        Some(total)
    }

    /// The largest entry of any table.
    pub fn max_entry(&self) -> u32 {
        [&self.l0, &self.r0, &self.al, &self.ar, &self.w]
            .iter()
            .flat_map(|v| v.iter().copied())
            .max()
            .unwrap_or(0)
    }
}

/// Whether a list of levels is good on a transition: it is not empty, its
/// head is weak there, and the head is strict there or the tail is good.
pub fn good(levels: &[Level], t: &Transition) -> bool {
    for level in levels {
        match level.fall(t) {
            Fall::Strict => return true,
            Fall::Weak => {}
            Fall::Fails => return false,
        }
    }
    false
}

/// Whether `levels` is lexicographically non-increasing on `t`: the first
/// level that is not weak on it is strict, or every level is weak.
pub fn good_weak(levels: &[Level], t: &Transition) -> bool {
    for level in levels {
        match level.fall(t) {
            Fall::Strict => return true,
            Fall::Weak => {}
            Fall::Fails => return false,
        }
    }
    true
}

/// Whether a transition may go without a strict level in a sweep rank
/// (`lean/Utmost/SweepRank.lean`): the step it makes keeps the direction of
/// the step before it, so the target class moves the same way (or halts), and
/// the source is not at the frontier on that side (the head on a blank with
/// a half-tape of state 0 beyond it). A run of such steps moves one way and
/// meets the frontier within the length of the tape it moves over.
pub fn sweep_ok(c: &Mitm, table: &Table, t: &Transition) -> bool {
    let (m, n, kr) = (c.m, c.n, c.kr);
    let decode = |cl: u32| {
        let cl = cl as usize;
        let b = cl % kr;
        let rest = cl / kr;
        let s = rest % n;
        let rest = rest / n;
        let q = rest % m;
        let a = rest / m;
        (a, q, s, b)
    };
    let (a, _q, s, b) = decode(t.src);
    let (_a2, q2, x, _b2) = decode(t.dst);
    let same = match Table::decode(table.m, table.cells[q2 * n + x]) {
        Action::Step { dir, .. } => (dir == Dir::Right) == t.right,
        _ => true,
    };
    let frontier = s == 0 && if t.right { b == 0 } else { a == 0 };
    same && !frontier
}

/// The sweep-rank check (`SweepRank.check` in Lean): the levels are good on
/// every transition between unmarked classes, or lexicographically weak on
/// it where [`sweep_ok`] allows.
pub fn check_sweep(c: &Mitm, table: &Table, levels: &[Level]) -> bool {
    if !sized(c, table) || !levels.iter().all(|l| l.shape(c)) {
        return false;
    }
    transitions(c, table)
        .iter()
        .all(|t| good(levels, t) || (sweep_ok(c, table, t) && good_weak(levels, t)))
}

/// The rank check, as the Lean checker states it: every level has the right
/// shape, and the list is good on every class transition between two
/// unmarked classes. Halting entries and transitions from or into a marked
/// class ask for nothing.
pub fn check(c: &Mitm, table: &Table, levels: &[Level]) -> bool {
    if !sized(c, table) || !levels.iter().all(|l| l.shape(c)) {
        return false;
    }
    let (m, n, kl, kr) = (c.m, c.n, c.kl, c.kr);
    let dl = &c.dl;
    let dr = &c.dr;
    let nonhalt = &c.nonhalt;
    for q in 0..m {
        for s in 0..n {
            let Action::Step { write, dir, next } = Table::decode(table.m, table.cells[q * n + s])
            else {
                continue;
            };
            let (w, q2) = (write as usize, next as usize);
            match dir {
                Dir::Right => {
                    for a in 0..kl {
                        let near = (a * n + w) as u32;
                        let a2 = dl[a * n + w] as usize;
                        let src_row = ((a * m + q) * n + s) * kr;
                        let dst_q = (a2 * m + q2) * n;
                        for b2 in 0..kr {
                            let dr_base = b2 * n;
                            for x in 0..n {
                                let b = dr[dr_base + x] as usize;
                                let src = src_row + b;
                                if nonhalt[src] {
                                    continue;
                                }
                                let dst = (dst_q + x) * kr + b2;
                                if nonhalt[dst] {
                                    continue;
                                }
                                let t = Transition {
                                    right: true,
                                    src: src as u32,
                                    dst: dst as u32,
                                    near,
                                    far: (dr_base + x) as u32,
                                };
                                if !good(levels, &t) {
                                    return false;
                                }
                            }
                        }
                    }
                }
                Dir::Left => {
                    for a2 in 0..kl {
                        let dl_base = a2 * n;
                        let dst_q = (a2 * m + q2) * n;
                        for x in 0..n {
                            let a = dl[dl_base + x] as usize;
                            let src_row = ((a * m + q) * n + s) * kr;
                            let dst_row = (dst_q + x) * kr;
                            let far = (dl_base + x) as u32;
                            for b in 0..kr {
                                let src = src_row + b;
                                if nonhalt[src] {
                                    continue;
                                }
                                let b2 = dr[b * n + w] as usize;
                                let dst = dst_row + b2;
                                if nonhalt[dst] {
                                    continue;
                                }
                                let t = Transition {
                                    right: false,
                                    src: src as u32,
                                    dst: dst as u32,
                                    near: (b * n + w) as u32,
                                    far,
                                };
                                if !good(levels, &t) {
                                    return false;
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

/// The level the class graph gives for free: one dimension, and `W` the
/// height of a class's strongly connected component in the graph of `live`
/// (a component nothing leaves has height 0). It is weak on every transition
/// of `live` and strict on exactly those between two components. `None` if
/// there are none, which is when every transition lies inside a component.
pub fn free_level(c: &Mitm, live: &[Transition]) -> Option<Level> {
    let classes = c.nonhalt.len();
    let mut start = vec![0u32; classes + 1];
    for t in live {
        start[t.src as usize + 1] += 1;
    }
    for i in 0..classes {
        start[i + 1] += start[i];
    }
    let mut fill = start.clone();
    let mut succ = vec![0u32; live.len()];
    for t in live {
        succ[fill[t.src as usize] as usize] = t.dst;
        fill[t.src as usize] += 1;
    }
    // Tarjan's algorithm with an explicit stack. Components are numbered as
    // they are completed, so a component's successors have smaller numbers.
    const UNSEEN: u32 = u32::MAX;
    let mut index = vec![UNSEEN; classes];
    let mut low = vec![0u32; classes];
    let mut comp = vec![UNSEEN; classes];
    let mut on_stack = vec![false; classes];
    let mut stack: Vec<u32> = Vec::new();
    let mut order: Vec<u32> = Vec::new();
    let mut work: Vec<(u32, u32)> = Vec::new();
    let (mut counter, mut comps) = (0u32, 0u32);
    for t in live {
        for root in [t.src, t.dst] {
            if index[root as usize] != UNSEEN {
                continue;
            }
            work.push((root, start[root as usize]));
            index[root as usize] = counter;
            low[root as usize] = counter;
            counter += 1;
            stack.push(root);
            on_stack[root as usize] = true;
            while let Some(&(v, at)) = work.last() {
                let v = v as usize;
                if at < start[v + 1] {
                    work.last_mut().unwrap().1 += 1;
                    let u = succ[at as usize] as usize;
                    if index[u] == UNSEEN {
                        index[u] = counter;
                        low[u] = counter;
                        counter += 1;
                        stack.push(u as u32);
                        on_stack[u] = true;
                        work.push((u as u32, start[u]));
                    } else if on_stack[u] {
                        low[v] = low[v].min(index[u]);
                    }
                    continue;
                }
                work.pop();
                if low[v] == index[v] {
                    loop {
                        let u = stack.pop().unwrap() as usize;
                        on_stack[u] = false;
                        comp[u] = comps;
                        order.push(u as u32);
                        if u == v {
                            break;
                        }
                    }
                    comps += 1;
                }
                if let Some(&(parent, _)) = work.last() {
                    let parent = parent as usize;
                    low[parent] = low[parent].min(low[v]);
                }
            }
        }
    }
    if live
        .iter()
        .all(|t| comp[t.src as usize] == comp[t.dst as usize])
    {
        return None;
    }
    let mut height = vec![0u32; comps as usize];
    for &v in &order {
        let v = v as usize;
        for &u in &succ[start[v] as usize..start[v + 1] as usize] {
            let (cv, cu) = (comp[v] as usize, comp[u as usize] as usize);
            if cv != cu {
                height[cv] = height[cv].max(height[cu] + 1);
            }
        }
    }
    let mut level = Level::blank(c, 1);
    for (class, w) in level.w.iter_mut().enumerate() {
        if comp[class] != UNSEEN {
            *w = height[comp[class] as usize];
        }
    }
    Some(level)
}

const NO_MAT: u32 = u32::MAX;

/// The unknowns of one level, as numbers in a solver. Only the matrices some
/// live transition mentions are unknowns; the others are read back as zero
/// (`W`) or the identity (`AL`, `AR`).
struct Problem {
    d: usize,
    dd: usize,
    bound: usize,
    s: Solver,
    /// Flat arena of `d × d` `Nat` matrices (indexed by `u32` base offset).
    mats: Vec<Nat>,
    w: Vec<u32>,
    al: Vec<u32>,
    ar: Vec<u32>,
    l0: Option<Vec<Nat>>,
    r0: Option<Vec<Nat>>,
    /// Products already built: `key = (right << 62) | (i << 31) | j` -> base offset in `mats`.
    products: FxMap<u64, u32>,
}

impl Problem {
    fn new(c: &Mitm, d: usize, bound: usize) -> Problem {
        Problem {
            d,
            dd: d * d,
            bound,
            s: Solver::new(),
            mats: Vec::with_capacity(64 * d * d),
            w: vec![NO_MAT; c.nonhalt.len()],
            al: vec![NO_MAT; c.kl * c.n],
            ar: vec![NO_MAT; c.kr * c.n],
            l0: None,
            r0: None,
            products: FxMap::default(),
        }
    }

    fn alloc_matrix(&mut self, corner: bool) -> u32 {
        let base = self.mats.len() as u32;
        for _ in 0..self.dd {
            let v = self.s.nat_var(self.bound);
            self.mats.push(v);
        }
        if corner {
            let c0 = self.mats[base as usize].at_least(1);
            self.s.add_clause(&[c0]);
        }
        base
    }

    fn vector(&mut self) -> Vec<Nat> {
        let v: Vec<Nat> = (0..self.d).map(|_| self.s.nat_var(self.bound)).collect();
        self.s.add_clause(&[v[0].at_least(1)]);
        v
    }

    fn sum_slice(&mut self, terms: &[Nat]) -> Nat {
        let mut acc = terms[0].clone();
        for t in &terms[1..] {
            acc = self.s.nat_add(&acc, t);
        }
        acc
    }

    fn w(&mut self, class: u32) -> u32 {
        let slot = self.w[class as usize];
        if slot != NO_MAT {
            return slot;
        }
        let base = self.alloc_matrix(false);
        self.w[class as usize] = base;
        base
    }

    /// `AL[index]`. The first use of `AL[0, 0]` also brings in the blank left
    /// vector and the requirement that the matrix leaves it alone.
    fn al(&mut self, index: u32) -> u32 {
        let slot = self.al[index as usize];
        if slot != NO_MAT {
            return slot;
        }
        let base = self.alloc_matrix(true);
        if index == 0 {
            let l0 = self.vector();
            let d = self.d;
            let b = base as usize;
            let mut terms: Vec<Nat> = Vec::with_capacity(d);
            for j in 0..d {
                terms.clear();
                for (i, l0i) in l0.iter().enumerate() {
                    let mij = &self.mats[b + i * d + j];
                    terms.push(self.s.nat_mul(l0i, mij));
                }
                let image = self.sum_slice(&terms);
                self.s.nat_ge(&image, &l0[j]);
                self.s.nat_ge(&l0[j], &image);
            }
            self.l0 = Some(l0);
        }
        self.al[index as usize] = base;
        base
    }

    fn ar(&mut self, index: u32) -> u32 {
        let slot = self.ar[index as usize];
        if slot != NO_MAT {
            return slot;
        }
        let base = self.alloc_matrix(true);
        if index == 0 {
            let r0 = self.vector();
            let d = self.d;
            let b = base as usize;
            let mut terms: Vec<Nat> = Vec::with_capacity(d);
            for (i, r0i) in r0.iter().enumerate() {
                terms.clear();
                for (j, r0j) in r0.iter().enumerate() {
                    let mij = &self.mats[b + i * d + j];
                    terms.push(self.s.nat_mul(mij, r0j));
                }
                let image = self.sum_slice(&terms);
                self.s.nat_ge(&image, r0i);
                self.s.nat_ge(r0i, &image);
            }
            self.r0 = Some(r0);
        }
        self.ar[index as usize] = base;
        base
    }

    fn times(&mut self, p_off: u32, q_off: u32) -> u32 {
        let d = self.d;
        let p_base = p_off as usize;
        let q_base = q_off as usize;
        let out_base = self.mats.len() as u32;
        self.mats.reserve(self.dd);
        // Preserves exact variable & clause order: all `d` products for `(i, j)`
        // are built before folding them with `nat_add`.
        let mut terms: Vec<Nat> = Vec::with_capacity(d);
        for i in 0..d {
            for j in 0..d {
                terms.clear();
                for k in 0..d {
                    let pik = &self.mats[p_base + i * d + k];
                    let qkj = &self.mats[q_base + k * d + j];
                    terms.push(self.s.nat_mul(pik, qkj));
                }
                let entry = self.sum_slice(&terms);
                self.mats.push(entry);
            }
        }
        out_base
    }

    #[inline]
    fn prod_key(right: bool, a: u32, b: u32) -> u64 {
        ((right as u64) << 62) | ((a as u64) << 31) | (b as u64)
    }

    /// `AL[index] · W[class]`.
    fn al_w(&mut self, index: u32, class: u32) -> u32 {
        let key = Self::prod_key(false, index, class);
        if let Some(&p) = self.products.get(&key) {
            return p;
        }
        let a = self.al(index);
        let w = self.w(class);
        let p = self.times(a, w);
        self.products.insert(key, p);
        p
    }

    /// `W[class] · AR[index]`.
    fn w_ar(&mut self, class: u32, index: u32) -> u32 {
        let key = Self::prod_key(true, class, index);
        if let Some(&p) = self.products.get(&key) {
            return p;
        }
        let w = self.w(class);
        let a = self.ar(index);
        let p = self.times(w, a);
        self.products.insert(key, p);
        p
    }

    /// Require the level to be weak on `t`; the literal returned forces it to
    /// be strict there when true.
    fn constrain(&mut self, t: &Transition) -> Lit {
        let (x, y) = if t.right {
            (self.w_ar(t.src, t.far), self.al_w(t.near, t.dst))
        } else {
            (self.al_w(t.far, t.src), self.w_ar(t.dst, t.near))
        };
        let (xb, yb, dd) = (x as usize, y as usize, self.dd);
        for k in 0..dd {
            self.s.nat_ge(&self.mats[xb + k], &self.mats[yb + k]);
        }
        let strict = self.s.new_var();
        self.s.nat_gt_if(strict, &self.mats[xb], &self.mats[yb]);
        strict
    }

    /// The level the solver's last model describes.
    fn read(&self, c: &Mitm) -> Level {
        let dd = self.dd;
        let mut level = Level::blank(c, self.d);
        let put = |into: &mut [u32], from: &[Nat]| {
            for (slot, nat) in into.iter_mut().zip(from) {
                *slot = self.s.nat_value(nat) as u32;
            }
        };
        for (i, &off) in self.w.iter().enumerate() {
            if off != NO_MAT {
                let b = off as usize;
                put(&mut level.w[i * dd..(i + 1) * dd], &self.mats[b..b + dd]);
            }
        }
        for (i, &off) in self.al.iter().enumerate() {
            if off != NO_MAT {
                let b = off as usize;
                put(&mut level.al[i * dd..(i + 1) * dd], &self.mats[b..b + dd]);
            }
        }
        for (i, &off) in self.ar.iter().enumerate() {
            if off != NO_MAT {
                let b = off as usize;
                put(&mut level.ar[i * dd..(i + 1) * dd], &self.mats[b..b + dd]);
            }
        }
        if let Some(v) = &self.l0 {
            put(&mut level.l0, v);
        }
        if let Some(v) = &self.r0 {
            put(&mut level.r0, v);
        }
        level
    }
}

/// How hard [`search`] looks.
#[derive(Clone, Debug)]
pub struct Effort {
    /// `(dimension, largest entry)` of the solver's levels, in the order tried.
    pub shapes: Vec<(usize, u32)>,
    /// Conflicts allowed for asking a level to be strict on every live
    /// transition at once.
    pub all_conflicts: u64,
    /// Conflicts allowed for finding a level strict on at least one.
    pub first_conflicts: u64,
    /// Conflicts allowed for each attempt to make a level strict on more.
    pub grow_conflicts: u64,
    /// Conflicts allowed for one machine altogether.
    pub total_conflicts: u64,
    /// Most levels a rank may have.
    pub max_levels: usize,
    /// When set, the search stops asking for levels once this moment has
    /// passed and returns what it has, as when a budget runs out.
    pub deadline: Option<std::time::Instant>,
    /// Search a sweep rank ([`search_sweep`]) in place of an ordinary one.
    pub sweep: bool,
}

impl Effort {
    /// Whether the deadline, if any, has passed.
    pub fn out_of_time(&self) -> bool {
        self.deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
    }
}

impl Default for Effort {
    fn default() -> Self {
        Effort {
            shapes: vec![(2, 1), (2, 2), (3, 1), (3, 2), (4, 1)],
            all_conflicts: 2_000,
            first_conflicts: 50_000,
            grow_conflicts: 2_000,
            total_conflicts: 2_000_000,
            max_levels: 400,
            deadline: None,
            sweep: false,
        }
    }
}

/// Where a level came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Origin {
    /// [`free_level`].
    Free,
    /// The solver, with this dimension and largest entry allowed.
    Solved { d: usize, bound: u32 },
}

/// What [`search`] found.
#[derive(Clone, Debug)]
pub struct Found {
    pub levels: Vec<Level>,
    pub origins: Vec<Origin>,
    /// How many transitions each level removed.
    pub removed: Vec<usize>,
    /// Class transitions outside the marked set.
    pub transitions: usize,
    /// Transitions no level is strict on (for a sweep rank, those of them
    /// that need a strict level); the rank is complete when `0`.
    pub remaining: usize,
    /// Solver conflicts spent.
    pub conflicts: u64,
}

impl Found {
    pub fn complete(&self) -> bool {
        self.remaining == 0
    }

    /// Whether no level needed the solver.
    pub fn free_only(&self) -> bool {
        self.origins.iter().all(|&o| o == Origin::Free)
    }
}

/// One solver level of the given shape: weak on every transition of `live`
/// and strict on as many as the budget finds, at least one. `None` if there
/// is none or the budget runs out first.
fn solved_level(
    c: &Mitm,
    live: &[Transition],
    d: usize,
    bound: u32,
    effort: &Effort,
    spent: &mut u64,
) -> Option<Level> {
    let mut p = Problem::new(c, d, bound as usize);
    p.s.deadline = effort.deadline;
    let strict: Vec<Lit> = live.iter().map(|t| p.constrain(t)).collect();
    for &l in &strict {
        p.s.prefer(l);
    }
    let left = |spent: &u64, p: &Problem| {
        effort
            .total_conflicts
            .saturating_sub(*spent + p.s.conflicts)
    };
    let mut best: Option<Level> = None;
    if p.s
        .solve(&strict, effort.all_conflicts.min(left(spent, &p)))
        == Outcome::Sat
    {
        best = Some(p.read(c));
    } else {
        // At least one, then more: every transition the last model is strict
        // on stays strict, and one more is asked for, until that fails.
        p.s.add_clause(&strict);
        let mut budget = effort.first_conflicts;
        while p.s.solve(&[], budget.min(left(spent, &p))) == Outcome::Sat {
            let level = p.read(c);
            let mut rest: Vec<Lit> = Vec::new();
            for (t, &l) in live.iter().zip(&strict) {
                match level.fall(t) {
                    Fall::Strict => {
                        p.s.add_clause(&[l]);
                    }
                    Fall::Weak => rest.push(l),
                    Fall::Fails => panic!("the solver's level is not weak on a live transition"),
                }
            }
            best = Some(level);
            if rest.is_empty() {
                break;
            }
            p.s.add_clause(&rest);
            budget = effort.grow_conflicts;
        }
    }
    *spent += p.s.conflicts;
    if let Some(level) = &best {
        assert!(level.shape(c), "the solver's level has the wrong shape");
        assert!(
            live.iter().all(|t| level.fall(t) != Fall::Fails),
            "the solver's level is not weak on a live transition"
        );
    }
    best
}

/// Look for a rank for `table` outside the marked set of `c`.
///
/// Class transitions are removed level by level. While the live transitions
/// have more than one strongly connected component, [`free_level`] removes
/// every transition between components. Otherwise the solver is asked for a
/// level of each shape in `effort.shapes` in turn, weak on every live
/// transition and strict on as many as it can manage. The search ends when no
/// transition is left, or no shape gives a level, or a budget runs out.
pub fn search(c: &Mitm, table: &Table, effort: &Effort) -> Found {
    if effort.sweep {
        return search_sweep(c, table, effort);
    }
    let all = transitions(c, table);
    let mut live = all.clone();
    let mut levels: Vec<Level> = Vec::new();
    let mut origins: Vec<Origin> = Vec::new();
    let mut removed: Vec<usize> = Vec::new();
    let mut spent = 0u64;
    while !live.is_empty() && levels.len() < effort.max_levels && !effort.out_of_time() {
        let mut got = free_level(c, &live).map(|l| (l, Origin::Free));
        if got.is_none() {
            for &(d, bound) in &effort.shapes {
                if spent >= effort.total_conflicts || effort.out_of_time() {
                    break;
                }
                if let Some(l) = solved_level(c, &live, d, bound, effort, &mut spent) {
                    got = Some((l, Origin::Solved { d, bound }));
                    break;
                }
            }
        }
        let Some((level, origin)) = got else { break };
        let before = live.len();
        live.retain(|t| level.fall(t) != Fall::Strict);
        assert!(live.len() < before, "a level removed nothing");
        levels.push(level);
        origins.push(origin);
        removed.push(before - live.len());
    }
    let found = Found {
        levels,
        origins,
        removed,
        transitions: all.len(),
        remaining: live.len(),
        conflicts: spent,
    };
    if found.complete() {
        assert!(
            check(c, table, &found.levels),
            "a complete rank fails its check"
        );
    }
    if std::env::var_os("UTMOST_RANK_DUMP").is_some() {
        dump(c, &live);
    }
    found
}

/// The level that makes a sweep rank a rank: on every transition
/// [`sweep_ok`] allows it is strict, so appended to the levels of a sweep
/// rank it gives a list that [`check`] passes. Dimension 3. A half-tape is
/// read, from its far end, into `(1, seen, ext)`: whether a nonblank cell has
/// been read, and the extent (cells up to the last nonblank). A class that
/// moves right is worth `ext` of its head cell and right half-tape, one that
/// moves left the same on the left; a step that keeps its direction off the
/// frontier lowers that by one. Where the half-tape beyond has a side state
/// other than 0 it is not blank, so `seen` is `1` there and the matrices use
/// the constant coordinate in its place, which is what makes the step strict
/// at entry `(0, 0)`.
pub fn frontier_level(c: &Mitm, table: &Table) -> Level {
    let (m, n, kl, kr) = (c.m, c.n, c.kl, c.kr);
    let d = 3usize;
    // Rows are the new coordinates (one, seen, ext) as sums of the old.
    let m1: [u32; 9] = [1, 0, 0, 1, 0, 0, 1, 0, 1];
    let m0: [u32; 9] = [1, 0, 0, 0, 1, 0, 0, 1, 1];
    let tr = |a: &[u32; 9]| {
        let mut t = [0u32; 9];
        for i in 0..3 {
            for j in 0..3 {
                t[i * 3 + j] = a[j * 3 + i];
            }
        }
        t
    };
    let mut lv = Level::blank(c, d);
    for b in 0..kr {
        for x in 0..n {
            let mat = if x == 0 && b == 0 { &m0 } else { &m1 };
            let off = (b * n + x) * 9;
            lv.ar[off..off + 9].copy_from_slice(mat);
        }
    }
    for a in 0..kl {
        for x in 0..n {
            let mat = if x == 0 && a == 0 { tr(&m0) } else { tr(&m1) };
            let off = (a * n + x) * 9;
            lv.al[off..off + 9].copy_from_slice(&mat);
        }
    }
    for a in 0..kl {
        for q in 0..m {
            for s in 0..n {
                let Action::Step { dir, .. } = Table::decode(table.m, table.cells[q * n + s])
                else {
                    continue;
                };
                for b in 0..kr {
                    let off = ((((a * m + q) * n + s) * kr) + b) * 9;
                    let w = &mut lv.w[off..off + 9];
                    match dir {
                        Dir::Right => {
                            let row = if s == 0 && b == 0 {
                                [0, 1, 1]
                            } else {
                                [1, 0, 1]
                            };
                            w[0..3].copy_from_slice(&row);
                        }
                        Dir::Left => {
                            let col = if s == 0 && a == 0 {
                                [0, 1, 1]
                            } else {
                                [1, 0, 1]
                            };
                            for i in 0..3 {
                                w[i * 3] = col[i];
                            }
                        }
                    }
                }
            }
        }
    }
    lv
}

/// [`search`] for a sweep rank: the levels have to be weak on every live
/// transition, as before, but only the transitions [`sweep_ok`] does not
/// allow have to become strict. The search ends when none of those is left.
pub fn search_sweep(c: &Mitm, table: &Table, effort: &Effort) -> Found {
    let all = transitions(c, table);
    let mut live = all.clone();
    let need: std::collections::HashSet<Transition> = all
        .iter()
        .copied()
        .filter(|t| !sweep_ok(c, table, t))
        .collect();
    let required = |live: &[Transition]| live.iter().filter(|t| need.contains(t)).count();
    let mut levels: Vec<Level> = Vec::new();
    let mut origins: Vec<Origin> = Vec::new();
    let mut removed: Vec<usize> = Vec::new();
    let mut spent = 0u64;
    eprintln!(
        "sweep rank: {} transitions, {} need a strict level",
        all.len(),
        need.len()
    );
    while required(&live) > 0 && levels.len() < effort.max_levels && !effort.out_of_time() {
        let mut got = free_level(c, &live).map(|l| (l, Origin::Free));
        if let Some((l, _)) = &got {
            if !live
                .iter()
                .any(|t| need.contains(t) && l.fall(t) == Fall::Strict)
            {
                got = None;
            }
        }
        if got.is_none() {
            for &(d, bound) in &effort.shapes {
                if spent >= effort.total_conflicts || effort.out_of_time() {
                    break;
                }
                if let Some(l) = solved_level_req(c, &live, &need, d, bound, effort, &mut spent) {
                    got = Some((l, Origin::Solved { d, bound }));
                    break;
                }
            }
        }
        let Some((level, origin)) = got else { break };
        let before = required(&live);
        let live_before = live.len();
        live.retain(|t| level.fall(t) != Fall::Strict);
        let after = required(&live);
        eprintln!(
            "  level {}: {:?} strict on {} of {} needed",
            levels.len() + 1,
            origin,
            before - after,
            before
        );
        levels.push(level);
        origins.push(origin);
        removed.push(live_before - live.len());
        if after == before {
            break;
        }
    }
    let remaining = required(&live);
    if remaining == 0 {
        // The sweeps fall at the frontier level, which makes this a rank.
        let f = frontier_level(c, table);
        let before = live.len();
        live.retain(|t| f.fall(t) != Fall::Strict);
        assert!(
            live.is_empty(),
            "the frontier level leaves a sweep transition"
        );
        levels.push(f);
        origins.push(Origin::Free);
        removed.push(before);
    }
    let found = Found {
        levels,
        origins,
        removed,
        transitions: all.len(),
        remaining,
        conflicts: spent,
    };
    if found.complete() {
        assert!(
            check(c, table, &found.levels),
            "a sweep rank with its frontier level fails the rank check"
        );
    }
    if std::env::var_os("UTMOST_RANK_DUMP").is_some() {
        let left: Vec<Transition> = live.iter().copied().filter(|t| need.contains(t)).collect();
        dump(c, &left);
    }
    found
}

/// [`solved_level`] with strictness asked only of the transitions in `need`.
fn solved_level_req(
    c: &Mitm,
    live: &[Transition],
    need: &std::collections::HashSet<Transition>,
    d: usize,
    bound: u32,
    effort: &Effort,
    spent: &mut u64,
) -> Option<Level> {
    let mut p = Problem::new(c, d, bound as usize);
    p.s.deadline = effort.deadline;
    let lits: Vec<Lit> = live.iter().map(|t| p.constrain(t)).collect();
    let strict: Vec<Lit> = live
        .iter()
        .zip(&lits)
        .filter(|(t, _)| need.contains(t))
        .map(|(_, &l)| l)
        .collect();
    let reqt: Vec<Transition> = live.iter().copied().filter(|t| need.contains(t)).collect();
    for &l in &strict {
        p.s.prefer(l);
    }
    let left = |spent: &u64, p: &Problem| {
        effort
            .total_conflicts
            .saturating_sub(*spent + p.s.conflicts)
    };
    let mut best: Option<Level> = None;
    if p.s
        .solve(&strict, effort.all_conflicts.min(left(spent, &p)))
        == Outcome::Sat
    {
        best = Some(p.read(c));
    } else {
        p.s.add_clause(&strict);
        let mut budget = effort.first_conflicts;
        while p.s.solve(&[], budget.min(left(spent, &p))) == Outcome::Sat {
            let level = p.read(c);
            let mut rest: Vec<Lit> = Vec::new();
            for (t, &l) in reqt.iter().zip(&strict) {
                match level.fall(t) {
                    Fall::Strict => {
                        p.s.add_clause(&[l]);
                    }
                    Fall::Weak => rest.push(l),
                    Fall::Fails => panic!("the solver's level is not weak on a live transition"),
                }
            }
            best = Some(level);
            if rest.is_empty() {
                break;
            }
            p.s.add_clause(&rest);
            budget = effort.grow_conflicts;
        }
    }
    *spent += p.s.conflicts;
    best
}

/// The shortest word, in reading order (far end first), that takes a side
/// automaton from its start state to each state, by breadth-first search.
fn shortest_words(k: usize, n: usize, d: &[u32]) -> Vec<Option<Vec<u8>>> {
    let mut out: Vec<Option<Vec<u8>>> = vec![None; k];
    out[0] = Some(Vec::new());
    let mut queue = std::collections::VecDeque::from([0usize]);
    while let Some(a) = queue.pop_front() {
        for x in 0..n {
            let b = d[a * n + x] as usize;
            if out[b].is_none() {
                let mut w = out[a].clone().unwrap();
                w.push(x as u8);
                out[b] = Some(w);
                queue.push_back(b);
            }
        }
    }
    out
}

/// Print the transitions no level is strict on, each with its classes and a
/// configuration of its source class built from the shortest side words (for
/// `UTMOST_RANK_DUMP`; a diagnostic, not part of any check).
fn dump(c: &Mitm, live: &[Transition]) {
    let (m, n, kr) = (c.m, c.n, c.kr);
    let lw = shortest_words(c.kl, n, &c.dl);
    let rw = shortest_words(c.kr, n, &c.dr);
    let word = |w: &Option<Vec<u8>>, rev: bool| -> String {
        match w {
            None => "?".to_string(),
            Some(w) => {
                let mut v: Vec<String> = w.iter().map(|x| x.to_string()).collect();
                if rev {
                    v.reverse();
                }
                v.concat()
            }
        }
    };
    let decode = |cl: u32| {
        let cl = cl as usize;
        let b = cl % kr;
        let s = (cl / kr) % n;
        let q = (cl / kr / n) % m;
        let a = cl / kr / n / m;
        (a, q, s, b)
    };
    eprintln!("{} transitions left:", live.len());
    for t in live {
        let (a, q, s, b) = decode(t.src);
        let (a2, q2, s2, b2) = decode(t.dst);
        eprintln!(
            "  {} ({a},{},{s},{b}) -> ({a2},{},{s2},{b2})  e.g. {}:{}[{s}]{}",
            if t.right { "R" } else { "L" },
            (b'A' + q as u8) as char,
            (b'A' + q2 as u8) as char,
            (b'A' + q as u8) as char,
            word(&lw[a], false),
            word(&rw[b], true),
        );
    }
}

/// A natural number made of `bits`-bit fields, field `i` at bit `i * bits`,
/// in hexadecimal.
pub(crate) fn packed_hex(fields: &[u32], bits: usize) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut nibbles = Vec::with_capacity((fields.len() * bits).div_ceil(4).max(1));
    let mut acc = 0u64;
    let mut have = 0usize;
    for &v in fields {
        assert!(bits == 32 || v >> bits == 0, "field does not fit");
        acc |= (v as u64) << have;
        have += bits;
        while have >= 4 {
            nibbles.push(HEX[(acc & 0xF) as usize]);
            acc >>= 4;
            have -= 4;
        }
    }
    if have > 0 {
        nibbles.push(HEX[(acc & 0xF) as usize]);
    }
    while nibbles.len() > 1 && *nibbles.last().unwrap() == b'0' {
        nibbles.pop();
    }
    if nibbles.is_empty() {
        nibbles.push(b'0');
    }
    nibbles.push(b'x');
    nibbles.push(b'0');
    nibbles.reverse();
    // SAFETY: All bytes are ASCII hex digits and `0x`.
    unsafe { String::from_utf8_unchecked(nibbles) }
}

/// The levels as Lean terms of type `Utmost.Level`, in the packed layout
/// `Utmost.Level.ofPacked m n kL kR d bits l0 r0 aL aR w` reads: every table
/// one natural number of `bits`-bit fields in the index order of [`Level`].
pub fn lean_levels(c: &Mitm, levels: &[Level]) -> Vec<String> {
    levels
        .iter()
        .map(|l| {
            let bits = (32 - l.max_entry().leading_zeros()).max(1) as usize;
            format!(
                ".ofPacked {} {} {} {} {} {} {} {} {} {} {}",
                c.m,
                c.n,
                c.kl,
                c.kr,
                l.d,
                bits,
                packed_hex(&l.l0, bits),
                packed_hex(&l.r0, bits),
                packed_hex(&l.al, bits),
                packed_hex(&l.ar, bits),
                packed_hex(&l.w, bits)
            )
        })
        .collect()
}

/// Emit `def <name>Rank : List Utmost.Level`.
pub fn emit_lean(c: &Mitm, levels: &[Level], name: &str) -> String {
    let rows: Vec<String> = lean_levels(c, levels)
        .iter()
        .map(|r| format!("  {r}"))
        .collect();
    format!(
        "def {name}Rank : List Utmost.Level := [\n{}]\n",
        rows.join(",\n")
    )
}

/// The theorems that close one machine: the rank `<name>Rank` passes its
/// check over the certificate `<name>Closed`, and with the certificate's own
/// check (`<name>Closed_check`) that decides the machine `name`. This is the
/// one place that names the Lean side's rank theorem.
pub fn emit_lean_theorem(name: &str) -> String {
    format!(
        "theorem {name}Rank_check : Utmost.Rank.check {name}Closed {name}Rank {name} = true := by decide +kernel\n\n\
         /-- Halting of `{name}` from every state and finite tape is decided, by running it until it\n    \
         halts or enters the closed set. -/\n\
         theorem {name}_decided :\n    \
         Utmost.MachineDecidedBy {name} (Utmost.Rank.decide {name}Closed {name}Rank {name}) :=\n  \
         Utmost.machineDecidedBy_of_rank {name}Closed_check {name}Rank_check\n"
    )
}

/// As [`emit_lean_theorem`] when a set `<name>Exempt` of configurations is
/// exempted from the rank: the rank passes its check over the certificate
/// with those classes marked as well, and the machine is decided given that
/// every configuration of the set halts or enters the closed set, which is
/// left to be proved by hand.
pub fn emit_lean_theorem_exempt(name: &str) -> String {
    format!(
        "theorem {name}Rank_check :\n    \
         Utmost.Rank.check ({name}Closed.exempt {name}Exempt) {name}Rank {name} = true := by decide +kernel\n\n\
         /-- Halting of `{name}` from every state and finite tape is decided, by running it until it\n    \
         halts or enters the closed set, given that every configuration of `{name}Exempt` does one\n    \
         of the two. -/\n\
         theorem {name}_decided_of_exempt\n    \
         (hE : ∀ q t, ({name}Closed.mark {name}Exempt).inN q t = true →\n      \
         Utmost.Rank.Reaches {name} (Utmost.Rank.settled {name}Closed) (.running q t)) :\n    \
         Utmost.MachineDecidedBy {name}\n      \
         (Utmost.Rank.decideOfReaches {name}Closed {name}\n        \
         (Utmost.Rank.reaches_of_check_exempt {name}Closed_check {name}Rank_check hE)) :=\n  \
         Utmost.machineDecidedBy_of_rank_exempt {name}Closed_check {name}Rank_check hE\n"
    )
}

/// `bits` as a hexadecimal natural number, bit `i` of the number at index `i`.
pub(crate) fn bits_hex(bits: &[bool]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut nibbles = Vec::with_capacity(bits.len().div_ceil(4).max(1));
    for chunk in bits.chunks(4) {
        let mut nib = 0usize;
        for (j, &b) in chunk.iter().enumerate() {
            nib |= (b as usize) << j;
        }
        nibbles.push(HEX[nib]);
    }
    while nibbles.len() > 1 && *nibbles.last().unwrap() == b'0' {
        nibbles.pop();
    }
    if nibbles.is_empty() {
        nibbles.push(b'0');
    }
    nibbles.push(b'x');
    nibbles.push(b'0');
    nibbles.reverse();
    // SAFETY: All bytes are ASCII hex digits and `0x`.
    unsafe { String::from_utf8_unchecked(nibbles) }
}
