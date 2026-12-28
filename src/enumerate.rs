//! Symmetry-reduced enumeration of `(m, n)` transition tables.
//!
//! The halting problem over *all* start states and *all* finite-support tapes
//! is invariant under the group `S_m × S_{n-1} × Z_2`: relabel the states,
//! relabel the non-blank symbols, reflect the tape. (Every state is a possible
//! start state, so no state is distinguished; the blank symbol is.) A class is
//! therefore covered by one representative per orbit.
//!
//! The representative is the lexicographically least table in its orbit, with
//! cells in row-major order and each cell coded as `0` for halt and
//! `1 + (2·write + [dir = R])·m + next` otherwise. [`Enumerator::for_each`]
//! generates exactly those tables by depth-first search, cutting a branch as
//! soon as some symmetry maps the assigned prefix to something smaller.

use crate::tm::{Action, Dir, Machine};

/// Largest `m·n` the compact table supports.
pub const MAX_CELLS: usize = 16;

/// Compact transition table: one code per `(state, symbol)` cell, row-major.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Table {
    pub m: u8,
    pub n: u8,
    pub cells: [u8; MAX_CELLS],
}

impl Table {
    /// The all-halt table.
    pub fn all_halt(m: u8, n: u8) -> Self {
        assert!(m >= 1 && n >= 1 && (m as usize) * (n as usize) <= MAX_CELLS);
        Table {
            m,
            n,
            cells: [0; MAX_CELLS],
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.m as usize * self.n as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        false
    }

    /// Number of distinct cell codes: `2·m·n` steps plus halt.
    #[inline]
    pub fn radix(m: u8, n: u8) -> u8 {
        2 * m * n + 1
    }

    #[inline]
    pub fn encode(m: u8, act: Action) -> u8 {
        match act {
            Action::Halt => 0,
            Action::Step { write, dir, next } => {
                1 + (write * 2 + (dir == Dir::Right) as u8) * m + next
            }
        }
    }

    #[inline]
    pub fn decode(m: u8, code: u8) -> Action {
        if code == 0 {
            return Action::Halt;
        }
        let c = code - 1;
        let wd = c / m;
        Action::Step {
            write: wd / 2,
            dir: if wd % 2 == 1 { Dir::Right } else { Dir::Left },
            next: c % m,
        }
    }

    pub fn from_machine(machine: &Machine) -> Option<Self> {
        if machine.table.len() > MAX_CELLS {
            return None;
        }
        let mut t = Table::all_halt(machine.states, machine.symbols);
        for (i, &act) in machine.table.iter().enumerate() {
            t.cells[i] = Table::encode(machine.states, act);
        }
        Some(t)
    }

    pub fn to_machine(&self) -> Machine {
        let table = self.cells[..self.len()]
            .iter()
            .map(|&c| Table::decode(self.m, c))
            .collect();
        Machine {
            states: self.m,
            symbols: self.n,
            table,
        }
    }

    #[inline]
    pub fn halt_count(&self) -> usize {
        let len = self.len();
        if len == 8 {
            // Every cell code is `< 2 * 16 + 1 = 33 < 128`, so setting bit 7
            // before subtracting 1 prevents cross-byte borrows completely.
            let w = u64::from_ne_bytes(self.cells[..8].try_into().unwrap());
            let m = (w | 0x8080_8080_8080_8080).wrapping_sub(0x0101_0101_0101_0101);
            return (!m & 0x8080_8080_8080_8080).count_ones() as usize;
        }
        let mut count = 0usize;
        for &c in &self.cells[..len] {
            count += usize::from(c == 0);
        }
        count
    }

    /// Mixed-radix index of the table among all `radix^(m·n)` tables.
    pub fn index(&self) -> u128 {
        let r = Table::radix(self.m, self.n) as u128;
        self.cells[..self.len()]
            .iter()
            .fold(0u128, |acc, &c| acc * r + c as u128)
    }
}

/// One element of `S_m × S_{n-1} × Z_2` acting on tables.
#[derive(Clone, Debug)]
pub struct Symmetry {
    pub state_perm: Vec<u8>,
    pub symbol_perm: Vec<u8>,
    pub flip: bool,
    /// `src[i]` is the cell of the original table that lands on cell `i`.
    src: [u8; MAX_CELLS],
    /// Relabelling of cell codes.
    cmap: [u8; 2 * MAX_CELLS + 1],
}

impl Symmetry {
    fn new(m: u8, n: u8, state_perm: Vec<u8>, symbol_perm: Vec<u8>, flip: bool) -> Self {
        let mut src = [0u8; MAX_CELLS];
        for q in 0..m {
            for s in 0..n {
                let dst = state_perm[q as usize] * n + symbol_perm[s as usize];
                src[dst as usize] = q * n + s;
            }
        }
        let mut cmap = [0u8; 2 * MAX_CELLS + 1];
        for code in 1..Table::radix(m, n) {
            if let Action::Step { write, dir, next } = Table::decode(m, code) {
                let dir = match (dir, flip) {
                    (d, false) => d,
                    (Dir::Left, true) => Dir::Right,
                    (Dir::Right, true) => Dir::Left,
                };
                cmap[code as usize] = Table::encode(
                    m,
                    Action::Step {
                        write: symbol_perm[write as usize],
                        dir,
                        next: state_perm[next as usize],
                    },
                );
            }
        }
        Symmetry {
            state_perm,
            symbol_perm,
            flip,
            src,
            cmap,
        }
    }

    pub fn is_identity(&self) -> bool {
        !self.flip
            && self
                .state_perm
                .iter()
                .enumerate()
                .all(|(i, &p)| i == p as usize)
            && self
                .symbol_perm
                .iter()
                .enumerate()
                .all(|(i, &p)| i == p as usize)
    }

    #[inline]
    pub(crate) fn src_and_cmap(&self) -> (&[u8; MAX_CELLS], &[u8; 2 * MAX_CELLS + 1]) {
        (&self.src, &self.cmap)
    }

    /// The image table.
    pub fn apply(&self, t: &Table) -> Table {
        let mut out = *t;
        for i in 0..t.len() {
            out.cells[i] = self.cmap[t.cells[self.src[i] as usize] as usize];
        }
        out
    }
}

/// Cache-compact symmetry data for the enumerator's inner loop (no heap pointers).
#[derive(Clone, Copy)]
struct FastSym {
    src: [u8; MAX_CELLS],
    cmap: [u8; 2 * MAX_CELLS + 1],
}

fn permutations(items: &[u8]) -> Vec<Vec<u8>> {
    if items.len() <= 1 {
        return vec![items.to_vec()];
    }
    let mut out = Vec::new();
    for i in 0..items.len() {
        let mut rest = items.to_vec();
        let head = rest.remove(i);
        for mut tail in permutations(&rest) {
            tail.insert(0, head);
            out.push(tail);
        }
    }
    out
}

/// The whole group, identity first.
pub fn symmetries(m: u8, n: u8) -> Vec<Symmetry> {
    let states: Vec<u8> = (0..m).collect();
    let nonblank: Vec<u8> = (1..n).collect();
    let mut out = Vec::new();
    for sp in permutations(&states) {
        for tail in permutations(&nonblank) {
            let mut yp = vec![0u8];
            yp.extend_from_slice(&tail);
            for flip in [false, true] {
                out.push(Symmetry::new(m, n, sp.clone(), yp.clone(), flip));
            }
        }
    }
    debug_assert!(out[0].is_identity());
    out
}

/// Generator of orbit representatives for one `(m, n)` class.
pub struct Enumerator {
    pub m: u8,
    pub n: u8,
    len: usize,
    radix: u8,
    /// Non-identity symmetries in compact layout.
    syms: Vec<FastSym>,
}

impl Enumerator {
    pub fn new(m: u8, n: u8) -> Self {
        assert!(m >= 1 && n >= 1 && (m as usize) * (n as usize) <= MAX_CELLS);
        let syms = symmetries(m, n)
            .into_iter()
            .filter(|g| !g.is_identity())
            .map(|g| FastSym {
                src: g.src,
                cmap: g.cmap,
            })
            .collect();
        Enumerator {
            m,
            n,
            len: m as usize * n as usize,
            radix: Table::radix(m, n),
            syms,
        }
    }

    pub fn group_order(&self) -> usize {
        self.syms.len() + 1
    }

    /// Whether `t` is the least table in its orbit.
    pub fn is_canonical(&self, t: &Table) -> bool {
        let len = self.len;
        let cells = &t.cells;
        for sym in &self.syms {
            for i in 0..len {
                let a = cells[i];
                let b = sym.cmap[cells[sym.src[i] as usize] as usize];
                if b != a {
                    if b < a {
                        return false;
                    }
                    break;
                }
            }
        }
        true
    }

    /// The least table in the orbit of `t`.
    pub fn canonicalize(&self, t: &Table) -> Table {
        let len = self.len;
        let mut best = *t;
        let mut img = *t;
        for sym in &self.syms {
            for i in 0..len {
                img.cells[i] = sym.cmap[t.cells[sym.src[i] as usize] as usize];
            }
            if img.cells[..len] < best.cells[..len] {
                best = img;
            }
        }
        best
    }

    /// Number of symmetries fixing `t`, identity included.
    pub fn stabilizer_order(&self, t: &Table) -> usize {
        let len = self.len;
        let cells = &t.cells;
        let mut count = 1usize;
        'sym: for sym in &self.syms {
            for i in 0..len {
                if sym.cmap[cells[sym.src[i] as usize] as usize] != cells[i] {
                    continue 'sym;
                }
            }
            count += 1;
        }
        count
    }

    /// Every length-`depth` prefix that some orbit representative extends.
    pub fn prefixes(&self, depth: usize) -> Vec<Vec<u8>> {
        let depth = depth.min(self.len);
        let mut out = Vec::new();
        let mut t = Table::all_halt(self.m, self.n);
        let mut alive_stack = vec![(0u16, 0u8); self.syms.len() * (depth + 2)];
        for (g, slot) in alive_stack.iter_mut().enumerate().take(self.syms.len()) {
            *slot = (g as u16, 0);
        }
        let end = self.syms.len();
        self.dfs(
            &mut t,
            0,
            &[],
            depth,
            &mut alive_stack,
            0,
            end,
            &mut |t: &Table| out.push(t.cells[..depth].to_vec()),
        );
        out
    }

    /// Call `f` on every orbit representative whose cells start with `prefix`.
    pub fn for_each<F: FnMut(&Table)>(&self, prefix: &[u8], f: &mut F) {
        let mut t = Table::all_halt(self.m, self.n);
        let mut alive_stack = vec![(0u16, 0u8); self.syms.len() * (self.len + 2)];
        for (g, slot) in alive_stack.iter_mut().enumerate().take(self.syms.len()) {
            *slot = (g as u16, 0);
        }
        let end = self.syms.len();
        self.dfs(&mut t, 0, prefix, self.len, &mut alive_stack, 0, end, f);
    }

    /// Unconstrained enumeration once no symmetry remains alive.
    fn fill_free<F: FnMut(&Table)>(
        &self,
        t: &mut Table,
        d: usize,
        prefix: &[u8],
        stop: usize,
        f: &mut F,
    ) {
        let radix = self.radix;
        let rem = stop - d;
        if d >= prefix.len() {
            match rem {
                0 => {
                    f(t);
                    return;
                }
                1 => {
                    for v0 in 0..radix {
                        t.cells[d] = v0;
                        f(t);
                    }
                    t.cells[d] = 0;
                    return;
                }
                2 => {
                    for v0 in 0..radix {
                        t.cells[d] = v0;
                        for v1 in 0..radix {
                            t.cells[d + 1] = v1;
                            f(t);
                        }
                    }
                    t.cells[d] = 0;
                    t.cells[d + 1] = 0;
                    return;
                }
                3 => {
                    for v0 in 0..radix {
                        t.cells[d] = v0;
                        for v1 in 0..radix {
                            t.cells[d + 1] = v1;
                            for v2 in 0..radix {
                                t.cells[d + 2] = v2;
                                f(t);
                            }
                        }
                    }
                    t.cells[d] = 0;
                    t.cells[d + 1] = 0;
                    t.cells[d + 2] = 0;
                    return;
                }
                _ => {
                    for v in 0..radix {
                        t.cells[d] = v;
                        self.fill_free(t, d + 1, prefix, stop, f);
                    }
                    t.cells[d] = 0;
                    return;
                }
            }
        }
        if d == stop {
            f(t);
            return;
        }
        t.cells[d] = prefix[d];
        self.fill_free(t, d + 1, prefix, stop, f);
        t.cells[d] = 0;
    }

    /// Cells `[0, d)` of `t` are assigned. `alive_stack[alive_start..alive_end]`
    /// lists the symmetries not yet known to map `t` to something larger, each
    /// with the length of the prefix on which its image is known to agree with `t`.
    #[allow(clippy::too_many_arguments)]
    fn dfs<F: FnMut(&Table)>(
        &self,
        t: &mut Table,
        d: usize,
        prefix: &[u8],
        stop: usize,
        alive_stack: &mut [(u16, u8)],
        alive_start: usize,
        alive_end: usize,
        f: &mut F,
    ) {
        let cells = &t.cells;
        let syms = &self.syms;
        if d == stop {
            for idx in alive_start..alive_end {
                let (g, j) = unsafe { *alive_stack.get_unchecked(idx) };
                // SAFETY: `g < syms.len()`.
                let sym = unsafe { syms.get_unchecked(g as usize) };
                let mut i = j as usize;
                while i < d {
                    let src_i = unsafe { *sym.src.get_unchecked(i) } as usize;
                    if src_i >= d {
                        break;
                    }
                    let a = unsafe { *cells.get_unchecked(i) };
                    let b =
                        unsafe { *sym.cmap.get_unchecked(*cells.get_unchecked(src_i) as usize) };
                    if b < a {
                        return;
                    }
                    if b > a {
                        break;
                    }
                    i += 1;
                }
            }
            f(t);
            return;
        }

        let next_start = alive_end;
        let mut next_end = next_start;
        for idx in alive_start..alive_end {
            let (g, j) = unsafe { *alive_stack.get_unchecked(idx) };
            // SAFETY: `g < syms.len()`.
            let sym = unsafe { syms.get_unchecked(g as usize) };
            let mut i = j as usize;
            let mut dead = false;
            while i < d {
                let src_i = unsafe { *sym.src.get_unchecked(i) } as usize;
                if src_i >= d {
                    break;
                }
                let a = unsafe { *cells.get_unchecked(i) };
                let b = unsafe { *sym.cmap.get_unchecked(*cells.get_unchecked(src_i) as usize) };
                if b < a {
                    return;
                }
                if b > a {
                    dead = true;
                    break;
                }
                i += 1;
            }
            if !dead {
                unsafe { *alive_stack.get_unchecked_mut(next_end) = (g, i as u8) };
                next_end += 1;
            }
        }
        if next_start == next_end {
            self.fill_free(t, d, prefix, stop, f);
            return;
        }
        if d < prefix.len() {
            t.cells[d] = prefix[d];
            self.dfs(t, d + 1, prefix, stop, alive_stack, next_start, next_end, f);
        } else if d + 1 == stop {
            // Leaf-parent fast path: check all `radix` values of the final cell
            // without recursive frame overhead.
            let radix = self.radix;
            for v in 0..radix {
                t.cells[d] = v;
                let mut ok = true;
                for idx in next_start..next_end {
                    let (g, j) = unsafe { *alive_stack.get_unchecked(idx) };
                    let sym = unsafe { syms.get_unchecked(g as usize) };
                    let mut i = j as usize;
                    while i < stop {
                        let src_i = unsafe { *sym.src.get_unchecked(i) } as usize;
                        if src_i >= stop {
                            break;
                        }
                        let a = unsafe { *t.cells.get_unchecked(i) };
                        let b = unsafe {
                            *sym.cmap
                                .get_unchecked(*t.cells.get_unchecked(src_i) as usize)
                        };
                        if b < a {
                            ok = false;
                            break;
                        }
                        if b > a {
                            break;
                        }
                        i += 1;
                    }
                    if !ok {
                        break;
                    }
                }
                if ok {
                    f(t);
                }
            }
        } else {
            for v in 0..self.radix {
                t.cells[d] = v;
                self.dfs(t, d + 1, prefix, stop, alive_stack, next_start, next_end, f);
            }
        }
        t.cells[d] = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Orbit count three ways: orderly generation, brute-force minimality, Burnside.
    fn check_class(m: u8, n: u8, orbits: u64, with_halt: u64) {
        let en = Enumerator::new(m, n);
        let len = m as usize * n as usize;
        let radix = Table::radix(m, n) as u64;

        let mut generated = 0u64;
        let mut generated_halt = 0u64;
        en.for_each(&[], &mut |t: &Table| {
            assert!(en.is_canonical(t));
            generated += 1;
            generated_halt += (t.halt_count() > 0) as u64;
        });
        assert_eq!((generated, generated_halt), (orbits, with_halt));

        let mut minimal = 0u64;
        let mut stabilizers = 0u64;
        let mut t = Table::all_halt(m, n);
        for code in 0..radix.pow(len as u32) {
            let mut c = code;
            for cell in t.cells[..len].iter_mut().rev() {
                *cell = (c % radix) as u8;
                c /= radix;
            }
            minimal += en.is_canonical(&t) as u64;
            stabilizers += en.stabilizer_order(&t) as u64;
        }
        assert_eq!(minimal, orbits);
        assert_eq!(stabilizers, orbits * en.group_order() as u64);
    }

    #[test]
    fn orbit_counts_agree_three_ways() {
        check_class(2, 2, 1_681, 625);
        check_class(2, 3, 604_999, 230_599);
        check_class(3, 2, 403_361, 153_929);
    }

    #[test]
    fn four_by_two_orbit_count() {
        let en = Enumerator::new(4, 2);
        let (mut all, mut with_halt) = (0u64, 0u64);
        en.for_each(&[], &mut |t: &Table| {
            all += 1;
            with_halt += (t.halt_count() > 0) as u64;
        });
        assert_eq!((all, with_halt), (145_577_049, 55_958_553));
    }

    #[test]
    fn prefixes_partition_the_representatives() {
        let en = Enumerator::new(2, 3);
        let mut total = 0u64;
        for p in en.prefixes(3) {
            en.for_each(&p, &mut |_t: &Table| total += 1);
        }
        assert_eq!(total, 604_999);
    }

    #[test]
    fn canonicalize_is_orbit_invariant_and_roundtrips() {
        let en = Enumerator::new(3, 2);
        let m = Machine::parse_standard("1RB1LC_1RC1RB_1LA---").unwrap();
        let t = Table::from_machine(&m).unwrap();
        assert_eq!(t.to_machine(), m);
        let canon = en.canonicalize(&t);
        assert!(en.is_canonical(&canon));
        for g in symmetries(3, 2) {
            assert_eq!(en.canonicalize(&g.apply(&t)), canon);
        }
    }
}
