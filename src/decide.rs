//! Splitting a machine's configurations for a decider.
//!
//! A decider for one machine needs a set `N` of configurations that never
//! halt and a reason why a run from outside `N` cannot go on for ever without
//! entering it. With both, the decider is simulation: run until the machine
//! halts or the configuration is in `N`.
//!
//! `N` is the marked set of a [`Mitm`], so it is closed and regular. It does
//! not have to be every configuration that never halts, which matters because
//! that set is not always regular; it only has to absorb every run that never
//! halts. [`fate`] follows one run to a halt or into `N`, [`audit`] does so
//! for every start configuration up to a span, and [`find_split`] looks for
//! the smallest certificate that leaves no run undecided in the audit, among
//! sets grown from nothing by deriving each side automaton from the other in
//! turn and sets derived from a side learned from halting behaviour.
//! None of this proves the runs outside `N` end; that is the job of a rank
//! that falls at every step outside `N`.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::ControlFlow;

use crate::enumerate::Table;
use crate::regular::{Mitm, Side};
use crate::search::{minimize, search, Limits};
use crate::survey::{Surveyor, MAX_SPAN};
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

/// Packed transition table for [`FateBuf`]:
/// `0` => Halt; non-zero => `(next_row_off << 16) | (dir_tag << 8) | write`
/// where `dir_tag` is `1` for Left and `2` for Right (so a step is never `0`).
#[inline]
fn pack_fate_table(table: &Table) -> [u32; 16] {
    let n = table.n as u32;
    let mut acts = [0u32; 16];
    for i in 0..table.len() {
        let code = table.cells[i];
        if code != 0 {
            let c = code - 1;
            let wd = c / table.m;
            let write = (wd / 2) as u32;
            let dir_tag = 1u32 + (wd & 1) as u32;
            let next_off = ((c % table.m) as u32) * n;
            acts[i] = (next_off << 16) | (dir_tag << 8) | write;
        }
    }
    acts
}

#[inline]
fn cert_bounds_valid(c: &Mitm) -> bool {
    c.kl >= 1
        && c.kr >= 1
        && c.dl.len() == c.kl * c.n
        && c.dr.len() == c.kr * c.n
        && c.nonhalt.len() == c.kl * c.m * c.n * c.kr
        && c.kl < (1 << 24)
        && c.kr < (1 << 24)
        && c.dl.iter().all(|&a| (a as usize) < c.kl)
        && c.dr.iter().all(|&b| (b as usize) < c.kr)
}

/// Reusable zipper workspace for [`fate`], [`audit`], [`audit_if_settled`],
/// [`settles`], and [`first_unresolved`].
///
/// Each stack stores packed `u32` entries `(aut_state << 8) | symbol`, with a
/// permanent `0` sentinel at index `0` so popping requires a single branch.
struct FateBuf {
    left: Vec<u32>,
    right: Vec<u32>,
    saved_left: Vec<u32>,
    saved_right: Vec<u32>,
    r_snap: Vec<u32>,
    l_snap: Vec<u32>,
}

impl FateBuf {
    fn new() -> Self {
        let mut left = Vec::with_capacity(512);
        let mut right = Vec::with_capacity(512);
        left.push(0);
        right.push(0);
        FateBuf {
            left,
            right,
            saved_left: Vec::new(),
            saved_right: Vec::new(),
            r_snap: Vec::new(),
            l_snap: Vec::new(),
        }
    }

    /// Run starting from precomputed side automaton states `(a0, b0)` for
    /// `cells[..head]` and `cells[head + 1..]`.
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn run_pre(
        &mut self,
        acts: &[u32; 16],
        c: &Mitm,
        valid: bool,
        a0: usize,
        b0: usize,
        state: usize,
        cells: &[u8],
        head: usize,
        max_steps: u32,
    ) -> Fate {
        let (m, n, kr) = (c.m, c.n, c.kr);
        let mn = m * n;
        let s0 = cells[head] as usize;
        let q0_off = state * n;
        let nonhalt = &c.nonhalt;
        if nonhalt[(a0 * mn + q0_off + s0) * kr + b0] {
            return Fate::Absorbed(0);
        }
        let first_act = acts[q0_off + s0];
        if first_act == 0 {
            return Fate::Halt(1);
        }
        if max_steps == 0 {
            return Fate::Unresolved;
        }
        if !valid {
            return self.run_checked(acts, c, state, cells, head, max_steps);
        }

        let dl_ptr = c.dl.as_ptr();
        let dr_ptr = c.dr.as_ptr();
        let nh_ptr = nonhalt.as_ptr();
        let blank_l0 = unsafe { *dl_ptr == 0 };
        let blank_r0 = unsafe { *dr_ptr == 0 };
        let can_detect = blank_l0 && blank_r0;

        // Populate stacks with far-blank trimming when `dl[0] == 0` / `dr[0] == 0`.
        self.left.truncate(1);
        self.right.truncate(1);
        let mut a = 0usize;
        for &x in &cells[..head] {
            if blank_l0 && self.left.len() == 1 && x == 0 {
                continue;
            }
            a = unsafe { *dl_ptr.add(a * n + x as usize) } as usize;
            self.left.push(((a as u32) << 8) | x as u32);
        }
        let mut b = 0usize;
        for &x in cells[head + 1..].iter().rev() {
            if blank_r0 && self.right.len() == 1 && x == 0 {
                continue;
            }
            b = unsafe { *dr_ptr.add(b * n + x as usize) } as usize;
            self.right.push(((b as u32) << 8) | x as u32);
        }

        let mut entry = first_act;

        // Exact Brent cycle + automaton-aware translated cycle detection
        // (activated only after 64 steps so short runs pay zero overhead).
        let mut saved_q_off = usize::MAX;
        let mut saved_s = 0usize;
        let mut saved_l_len = 0usize;
        let mut saved_r_len = 0usize;
        let mut power = 64u32;
        let mut lam = 0u32;

        // Translated cycle trackers (right-moving when `right.len() == 1`,
        // left-moving when `left.len() == 1`).
        let mut r_set = false;
        let mut r_q_off = 0usize;
        let mut r_s = 0usize;
        let mut r_pos = 0usize;
        let mut r_turn = 0usize;
        let mut r_count = 0u32;

        let mut l_set = false;
        let mut l_q_off = 0usize;
        let mut l_s = 0usize;
        let mut l_pos = 0usize;
        let mut l_turn = 0usize;
        let mut l_count = 0u32;

        for step in 1..=max_steps {
            let write = (entry & 0xFF) as usize;
            let is_right = ((entry >> 8) & 0xFF) == 2;
            let q_off = (entry >> 16) as usize;
            let s: usize;

            if is_right {
                if !blank_l0 || self.left.len() > 1 || write != 0 {
                    a = unsafe { *dl_ptr.add(a * n + write) } as usize;
                    self.left.push(((a as u32) << 8) | write as u32);
                }
                let r_len = self.right.len();
                if r_len > 1 {
                    let top = unsafe { *self.right.get_unchecked(r_len - 1) };
                    let prev = unsafe { *self.right.get_unchecked(r_len - 2) };
                    unsafe { self.right.set_len(r_len - 1) };
                    s = (top & 0xFF) as usize;
                    b = (prev >> 8) as usize;
                    if r_len - 1 < l_turn {
                        l_turn = r_len - 1;
                    }
                } else {
                    s = 0;
                    b = 0;
                    l_turn = 0;
                }
            } else {
                if !blank_r0 || self.right.len() > 1 || write != 0 {
                    b = unsafe { *dr_ptr.add(b * n + write) } as usize;
                    self.right.push(((b as u32) << 8) | write as u32);
                }
                let l_len = self.left.len();
                if l_len > 1 {
                    let top = unsafe { *self.left.get_unchecked(l_len - 1) };
                    let prev = unsafe { *self.left.get_unchecked(l_len - 2) };
                    unsafe { self.left.set_len(l_len - 1) };
                    s = (top & 0xFF) as usize;
                    a = (prev >> 8) as usize;
                    if l_len - 1 < r_turn {
                        r_turn = l_len - 1;
                    }
                } else {
                    s = 0;
                    a = 0;
                    r_turn = 0;
                }
            }

            if unsafe { *nh_ptr.add((a * mn + q_off + s) * kr + b) } {
                return Fate::Absorbed(step);
            }
            entry = unsafe { *acts.get_unchecked(q_off + s) };
            if entry == 0 {
                return Fate::Halt(step + 1);
            }

            if can_detect && step >= 64 {
                // 1. Exact configuration repeat.
                if q_off == saved_q_off
                    && s == saved_s
                    && self.left.len() == saved_l_len
                    && self.right.len() == saved_r_len
                    && self.left[1..] == self.saved_left[..]
                    && self.right[1..] == self.saved_right[..]
                {
                    return Fate::Unresolved;
                }
                lam += 1;
                if lam == power {
                    saved_q_off = q_off;
                    saved_s = s;
                    saved_l_len = self.left.len();
                    saved_r_len = self.right.len();
                    self.saved_left.clear();
                    self.saved_left.extend_from_slice(&self.left[1..]);
                    self.saved_right.clear();
                    self.saved_right.extend_from_slice(&self.right[1..]);
                    power = power.saturating_mul(2);
                    lam = 0;
                }

                // 2. Automaton-invariant translated cycle: when the far side
                // is all-blank (`right.len() == 1` or `left.len() == 1`) and
                // the active tape window AND entering side-automaton state
                // repeat shifted, every future `(a, q, s, b)` class is already
                // in the non-halting, unmarked cycle.
                if self.right.len() == 1 {
                    let cur_pos = self.left.len();
                    if r_set && cur_pos > r_pos && r_turn >= 1 && q_off == r_q_off && s == r_s {
                        let shift = cur_pos - r_pos;
                        if (self.left[r_turn - 1 + shift] >> 8) == (self.r_snap[r_turn - 1] >> 8)
                            && self.left[r_turn + shift..cur_pos] == self.r_snap[r_turn..r_pos]
                        {
                            return Fate::Unresolved;
                        }
                    }
                    r_count += 1;
                    if !r_set || (cur_pos > r_pos && r_count.is_power_of_two()) {
                        r_set = true;
                        r_q_off = q_off;
                        r_s = s;
                        r_pos = cur_pos;
                        r_turn = cur_pos;
                        self.r_snap.clear();
                        self.r_snap.extend_from_slice(&self.left[..cur_pos]);
                    }
                } else if self.left.len() == 1 {
                    let cur_pos = self.right.len();
                    if l_set && cur_pos > l_pos && l_turn >= 1 && q_off == l_q_off && s == l_s {
                        let shift = cur_pos - l_pos;
                        if (self.right[l_turn - 1 + shift] >> 8) == (self.l_snap[l_turn - 1] >> 8)
                            && self.right[l_turn + shift..cur_pos] == self.l_snap[l_turn..l_pos]
                        {
                            return Fate::Unresolved;
                        }
                    }
                    l_count += 1;
                    if !l_set || (cur_pos > l_pos && l_count.is_power_of_two()) {
                        l_set = true;
                        l_q_off = q_off;
                        l_s = s;
                        l_pos = cur_pos;
                        l_turn = cur_pos;
                        self.l_snap.clear();
                        self.l_snap.extend_from_slice(&self.right[..cur_pos]);
                    }
                }
            }
        }
        Fate::Unresolved
    }

    #[cold]
    fn run_checked(
        &mut self,
        acts: &[u32; 16],
        c: &Mitm,
        state: usize,
        cells: &[u8],
        head: usize,
        max_steps: u32,
    ) -> Fate {
        let (m, n, kr) = (c.m, c.n, c.kr);
        let mn = m * n;
        let dl = &c.dl;
        let dr = &c.dr;
        let nonhalt = &c.nonhalt;
        let mut left: Vec<(u8, u32)> = Vec::with_capacity(cells.len() + 32);
        let mut right: Vec<(u8, u32)> = Vec::with_capacity(cells.len() + 32);
        let mut a = 0usize;
        for &x in &cells[..head] {
            a = dl[a * n + x as usize] as usize;
            left.push((x, a as u32));
        }
        let mut b = 0usize;
        for &x in cells[head + 1..].iter().rev() {
            b = dr[b * n + x as usize] as usize;
            right.push((x, b as u32));
        }
        let mut q_off = state * n;
        let mut s = cells[head] as usize;
        for step in 0..=max_steps {
            if nonhalt[(a * mn + q_off + s) * kr + b] {
                return Fate::Absorbed(step);
            }
            let entry = acts[q_off + s];
            if entry == 0 {
                return Fate::Halt(step + 1);
            }
            if step == max_steps {
                break;
            }
            let write = (entry & 0xFF) as u8;
            let is_right = ((entry >> 8) & 0xFF) == 2;
            q_off = (entry >> 16) as usize;
            if is_right {
                a = dl[a * n + write as usize] as usize;
                left.push((write, a as u32));
                if let Some((x, _)) = right.pop() {
                    s = x as usize;
                    b = right.last().map_or(0, |&(_, st)| st as usize);
                } else {
                    s = 0;
                    b = 0;
                }
            } else {
                b = dr[b * n + write as usize] as usize;
                right.push((write, b as u32));
                if let Some((x, _)) = left.pop() {
                    s = x as usize;
                    a = left.last().map_or(0, |&(_, st)| st as usize);
                } else {
                    s = 0;
                    a = 0;
                }
            }
        }
        Fate::Unresolved
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn run(
        &mut self,
        acts: &[u32; 16],
        c: &Mitm,
        valid: bool,
        state: usize,
        cells: &[u8],
        head: usize,
        max_steps: u32,
    ) -> Fate {
        let n = c.n;
        let mut a0 = 0usize;
        for &x in &cells[..head] {
            a0 = c.dl[a0 * n + x as usize] as usize;
        }
        let mut b0 = 0usize;
        for &x in cells[head + 1..].iter().rev() {
            b0 = c.dr[b0 * n + x as usize] as usize;
        }
        self.run_pre(acts, c, valid, a0, b0, state, cells, head, max_steps)
    }
}

/// Call `f(cells, head)` for every `(cells, head)` start tape of span
/// `1..=max_span` (before looping over `state in 0..m`), stopping early on
/// `ControlFlow::Break`.
#[inline]
fn try_for_each_start_tape<B>(
    n: usize,
    max_span: usize,
    mut f: impl FnMut(&[u8], usize) -> ControlFlow<B>,
) -> ControlFlow<B> {
    assert!((1..=MAX_SPAN).contains(&max_span));
    let n_u8 = n as u8;
    let mut cells = [0u8; MAX_SPAN];
    for span in 1..=max_span {
        cells[..span].fill(0);
        loop {
            if span == 1 || cells[0] != 0 || cells[span - 1] != 0 {
                let first_head = if cells[span - 1] != 0 { 0 } else { span - 1 };
                let last_head = if cells[0] != 0 { span - 1 } else { 0 };
                for head in first_head..=last_head {
                    f(&cells[..span], head)?;
                }
            }
            let mut pos = 0;
            while pos < span {
                cells[pos] += 1;
                if cells[pos] < n_u8 {
                    break;
                }
                cells[pos] = 0;
                pos += 1;
            }
            if pos == span {
                break;
            }
        }
    }
    ControlFlow::Continue(())
}

/// Call `f(state, cells, head)` for every start configuration of span
/// `1..=max_span`, stopping early if `f` returns `ControlFlow::Break`.
pub(crate) fn try_for_each_start<B>(
    m: usize,
    n: usize,
    max_span: usize,
    mut f: impl FnMut(usize, &[u8], usize) -> ControlFlow<B>,
) -> ControlFlow<B> {
    try_for_each_start_tape(n, max_span, |cells, head| {
        for state in 0..m {
            f(state, cells, head)?;
        }
        ControlFlow::Continue(())
    })
}

impl Mitm {
    /// Whether the unmarked classes are closed under the step relation: from
    /// an unmarked class that does not halt at once, every class the step can
    /// lead to, whatever cell comes into view, is unmarked. Then no run enters
    /// the marked set from outside, and every configuration outside has to
    /// halt.
    pub fn complement_closed(&self, table: &Table) -> bool {
        let (m, n, kl, kr) = (self.m, self.n, self.kl, self.kr);
        let at =
            |a: usize, q: usize, s: usize, b: usize| self.nonhalt[((a * m + q) * n + s) * kr + b];
        for q in 0..m {
            for s in 0..n {
                let Action::Step { write, dir, next } =
                    Table::decode(table.m, table.cells[q * n + s])
                else {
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
                                    if !at(a, q, s, b) && at(a2, q2, x, b2) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                    Dir::Left => {
                        for b in 0..kr {
                            let b2 = self.dr[b * n + w] as usize;
                            for a2 in 0..kl {
                                for x in 0..n {
                                    let a = self.dl[a2 * n + x] as usize;
                                    if !at(a, q, s, b) && at(a2, q2, x, b2) {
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
}

/// How a run ends relative to a certificate's marked set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fate {
    /// Halted after this many steps, the halting step included.
    Halt(u32),
    /// Entered the marked set after this many steps; `0` if it started there.
    Absorbed(u32),
    /// Neither within the step cap.
    Unresolved,
}

/// Follow `table` from one start configuration until it halts, enters the
/// marked set of `c`, or has taken `max_steps` steps.
///
/// The two half-tapes are stacks with the cell next to the head on top, and
/// beside each cell sits the automaton state of the half-tape from the far end
/// up to that cell, so the class of a configuration is read off the two tops.
pub fn fate(
    table: &Table,
    c: &Mitm,
    state: usize,
    cells: &[u8],
    head: usize,
    max_steps: u32,
) -> Fate {
    let acts = pack_fate_table(table);
    let valid = cert_bounds_valid(c);
    let mut buf = FateBuf::new();
    buf.run(&acts, c, valid, state, cells, head, max_steps)
}

/// The fates of every start configuration up to a span.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Audit {
    pub configs: u64,
    /// Started in the marked set.
    pub marked: u64,
    /// Started outside it and halted.
    pub halted: u64,
    /// Started outside it and entered it later.
    pub absorbed: u64,
    /// Started outside it and did neither within the step cap.
    pub unresolved: u64,
    /// Slowest halt from outside the marked set.
    pub max_halt: u32,
    /// Longest run from outside the marked set into it.
    pub max_absorb: u32,
}

impl Audit {
    /// Every run halted or entered the marked set.
    pub fn settled(&self) -> bool {
        self.unresolved == 0
    }
}

/// Call `f(state, cells, head)` for every start configuration of span
/// `1..=max_span`: the cells are exactly the hull of the head and the
/// non-blank cells.
pub fn for_each_start(m: usize, n: usize, max_span: usize, mut f: impl FnMut(usize, &[u8], usize)) {
    let _ = try_for_each_start::<()>(m, n, max_span, |state, cells, head| {
        f(state, cells, head);
        ControlFlow::Continue(())
    });
}

/// Follow every start configuration of span at most `max_span` to its fate.
pub fn audit(table: &Table, c: &Mitm, max_span: usize, max_steps: u32) -> Audit {
    let acts = pack_fate_table(table);
    let valid = cert_bounds_valid(c);
    let (m, n) = (table.m as usize, table.n as usize);
    let mut buf = FateBuf::new();
    let mut out = Audit::default();
    let _ = try_for_each_start_tape::<()>(n, max_span, |cells, head| {
        let mut a0 = 0usize;
        for &x in &cells[..head] {
            a0 = c.dl[a0 * n + x as usize] as usize;
        }
        let mut b0 = 0usize;
        for &x in cells[head + 1..].iter().rev() {
            b0 = c.dr[b0 * n + x as usize] as usize;
        }
        for state in 0..m {
            out.configs += 1;
            match buf.run_pre(&acts, c, valid, a0, b0, state, cells, head, max_steps) {
                Fate::Absorbed(0) => out.marked += 1,
                Fate::Absorbed(steps) => {
                    out.absorbed += 1;
                    out.max_absorb = out.max_absorb.max(steps);
                }
                Fate::Halt(steps) => {
                    out.halted += 1;
                    out.max_halt = out.max_halt.max(steps);
                }
                Fate::Unresolved => out.unresolved += 1,
            }
        }
        ControlFlow::Continue(())
    });
    out
}

/// Like [`audit`], stopping at the first unresolved start configuration and
/// returning `None` if any exists, reusing `buf`.
fn audit_if_settled_with(
    buf: &mut FateBuf,
    acts: &[u32; 16],
    m: usize,
    n: usize,
    c: &Mitm,
    max_span: usize,
    max_steps: u32,
) -> Option<Audit> {
    let valid = cert_bounds_valid(c);
    let trivial_l = c.kl == 1;
    let trivial_r = c.kr == 1;
    let mut out = Audit::default();
    match try_for_each_start_tape(n, max_span, |cells, head| {
        let a0 = if trivial_l {
            0
        } else {
            let mut a = 0usize;
            for &x in &cells[..head] {
                a = c.dl[a * n + x as usize] as usize;
            }
            a
        };
        let b0 = if trivial_r {
            0
        } else {
            let mut b = 0usize;
            for &x in cells[head + 1..].iter().rev() {
                b = c.dr[b * n + x as usize] as usize;
            }
            b
        };
        for state in 0..m {
            out.configs += 1;
            match buf.run_pre(acts, c, valid, a0, b0, state, cells, head, max_steps) {
                Fate::Absorbed(0) => out.marked += 1,
                Fate::Absorbed(steps) => {
                    out.absorbed += 1;
                    out.max_absorb = out.max_absorb.max(steps);
                }
                Fate::Halt(steps) => {
                    out.halted += 1;
                    out.max_halt = out.max_halt.max(steps);
                }
                Fate::Unresolved => return ControlFlow::Break(()),
            }
        }
        ControlFlow::Continue(())
    }) {
        ControlFlow::Continue(()) => Some(out),
        ControlFlow::Break(()) => None,
    }
}

/// Like [`audit`], stopping at the first unresolved start configuration and
/// returning `None` if any exists.
pub(crate) fn audit_if_settled(
    table: &Table,
    c: &Mitm,
    max_span: usize,
    max_steps: u32,
) -> Option<Audit> {
    let acts = pack_fate_table(table);
    let mut buf = FateBuf::new();
    audit_if_settled_with(
        &mut buf,
        &acts,
        table.m as usize,
        table.n as usize,
        c,
        max_span,
        max_steps,
    )
}

/// Whether every start configuration of span at most `max_span` halts or
/// enters the marked set within `max_steps`; stops at the first that does not.
pub fn settles(table: &Table, c: &Mitm, max_span: usize, max_steps: u32) -> bool {
    let acts = pack_fate_table(table);
    let valid = cert_bounds_valid(c);
    let (m, n) = (table.m as usize, table.n as usize);
    let mut buf = FateBuf::new();
    try_for_each_start_tape(n, max_span, |cells, head| {
        let mut a0 = 0usize;
        for &x in &cells[..head] {
            a0 = c.dl[a0 * n + x as usize] as usize;
        }
        let mut b0 = 0usize;
        for &x in cells[head + 1..].iter().rev() {
            b0 = c.dr[b0 * n + x as usize] as usize;
        }
        for state in 0..m {
            if buf.run_pre(&acts, c, valid, a0, b0, state, cells, head, max_steps)
                == Fate::Unresolved
            {
                return ControlFlow::Break(());
            }
        }
        ControlFlow::Continue(())
    })
    .is_continue()
}

/// Certificates from deriving each side from the other in turn. The first
/// fixes a one-state automaton on one side (the left one if `left_first`);
/// each later one fixes the side the previous derivation produced. A
/// derivation gives the greatest closed set its fixed side allows, so the
/// marked sets grow along the list. Ends at a repeat, when a side outgrows
/// `max_states`, or after `max_rounds`.
pub fn alternation(
    table: &Table,
    left_first: bool,
    max_states: usize,
    max_rounds: usize,
) -> Vec<Mitm> {
    let n = table.n as usize;
    let mut out: Vec<Mitm> = Vec::new();
    let mut fix_left = left_first;
    for _ in 0..max_rounds {
        let side = match out.last() {
            None => Side::window(n, 0),
            Some(c) if fix_left => Side {
                k: c.kl,
                d: c.dl.clone(),
            },
            Some(c) => Side {
                k: c.kr,
                d: c.dr.clone(),
            },
        };
        let next = if fix_left {
            Mitm::from_left(table, &side, max_states)
        } else {
            Mitm::from_right(table, &side, max_states)
        };
        let Some(next) = next else { break };
        if out
            .last()
            .is_some_and(|c| c.kl == next.kl && c.kr == next.kr && c.marked() == next.marked())
        {
            break;
        }
        out.push(next);
        fix_left = !fix_left;
    }
    out
}

/// A certificate that settles every small start configuration, and where it
/// came from.
#[derive(Clone, Debug)]
pub struct Split {
    pub cert: Mitm,
    pub audit: Audit,
    /// Which construction gave it, for example `alternate-left-2` or
    /// `learn-right-3`.
    pub source: String,
}

/// How hard [`find_split`] looks.
#[derive(Clone, Copy, Debug)]
pub struct Effort {
    /// Rounds of [`alternation`] from each side.
    pub rounds: usize,
    /// Longest experiments for a side learned from halting behaviour.
    pub experiments: usize,
    /// Largest derived side.
    pub max_states: usize,
    /// Start configurations up to this span have to settle.
    pub max_span: usize,
    /// Within this many steps.
    pub max_steps: u32,
}

/// Every candidate certificate, smallest first: alternations from both sides,
/// and sides learned from halting behaviour (with `surveyor` as the oracle)
/// with the other side derived.
pub fn candidates(surveyor: &mut Surveyor, table: &Table, effort: Effort) -> Vec<(String, Mitm)> {
    let mut out: Vec<(String, Mitm)> = Vec::new();
    surveyor.clear_oracle_cache();
    let max_learn = surveyor.max_states_limit();
    for left in [true, false] {
        let name = if left { "left" } else { "right" };
        for (i, c) in alternation(table, left, effort.max_states, effort.rounds)
            .into_iter()
            .enumerate()
        {
            out.push((format!("alternate-{name}-{}", i + 1), c));
        }
        for e in 1..=effort.experiments {
            let Some(side) = surveyor.learn_side_internal(table, left, e, max_learn) else {
                break;
            };
            let c = if left {
                Mitm::from_left(table, &side, effort.max_states)
            } else {
                Mitm::from_right(table, &side, effort.max_states)
            };
            if let Some(c) = c {
                out.push((format!("learn-{name}-{e}"), c));
            }
        }
    }
    out.sort_by_key(|(_, c)| c.kl * c.kr);
    out.dedup_by(|a, b| a.1.dl == b.1.dl && a.1.dr == b.1.dr && a.1.nonhalt == b.1.nonhalt);
    out
}

/// The certificate whose marked set is the union of two: side automata are
/// the reachable parts of the two products, and a class is marked if either
/// projection is. A union of closed sets is closed, and each class's
/// successors project to successors, so the result passes the check when both
/// arguments do.
pub fn union(x: &Mitm, y: &Mitm) -> Mitm {
    assert!(x.m == y.m && x.n == y.n);
    let (m, n) = (x.m, x.n);
    // Reachable pairs of one side, numbered from the start pair, with their
    // transition table.
    let product = |kx: usize, ky: usize, dx: &[u32], dy: &[u32]| -> (Vec<(u32, u32)>, Vec<u32>) {
        let mut pairs = vec![(0u32, 0u32)];
        let mut d = Vec::new();
        if kx * ky <= 65_536 {
            let mut index = vec![u32::MAX; kx * ky];
            index[0] = 0;
            let mut i = 0;
            while i < pairs.len() {
                let (a, b) = pairs[i];
                for sym in 0..n {
                    let na = dx[a as usize * n + sym];
                    let nb = dy[b as usize * n + sym];
                    let slot = &mut index[na as usize * ky + nb as usize];
                    let id = if *slot != u32::MAX {
                        *slot
                    } else {
                        let id = pairs.len() as u32;
                        *slot = id;
                        pairs.push((na, nb));
                        id
                    };
                    d.push(id);
                }
                i += 1;
            }
        } else {
            let mut index: FxMap<u64, u32> = FxMap::default();
            index.insert(0, 0);
            let mut i = 0;
            while i < pairs.len() {
                let (a, b) = pairs[i];
                for sym in 0..n {
                    let na = dx[a as usize * n + sym];
                    let nb = dy[b as usize * n + sym];
                    let key = ((na as u64) << 32) | (nb as u64);
                    let id = *index.entry(key).or_insert_with(|| {
                        pairs.push((na, nb));
                        pairs.len() as u32 - 1
                    });
                    d.push(id);
                }
                i += 1;
            }
        }
        (pairs, d)
    };
    let (lp, dl) = product(x.kl, y.kl, &x.dl, &y.dl);
    let (rp, dr) = product(x.kr, y.kr, &x.dr, &y.dr);
    let (kl, kr) = (lp.len(), rp.len());
    let mut nonhalt = vec![false; kl * m * n * kr];
    for (a, &(ax, ay)) in lp.iter().enumerate() {
        for q in 0..m {
            for s in 0..n {
                let dst_base = ((a * m + q) * n + s) * kr;
                let x_base = ((ax as usize * m + q) * n + s) * x.kr;
                let y_base = ((ay as usize * m + q) * n + s) * y.kr;
                for (b, &(bx, by)) in rp.iter().enumerate() {
                    nonhalt[dst_base + b] =
                        x.nonhalt[x_base + bx as usize] || y.nonhalt[y_base + by as usize];
                }
            }
        }
    }
    Mitm {
        m,
        n,
        kl,
        kr,
        dl,
        dr,
        nonhalt,
    }
}

/// The first start configuration up to `max_span` that neither halts nor
/// enters the marked set of `c` within `max_steps`.
pub fn first_unresolved(
    table: &Table,
    c: &Mitm,
    max_span: usize,
    max_steps: u32,
) -> Option<(usize, Vec<u8>, usize)> {
    let acts = pack_fate_table(table);
    let valid = cert_bounds_valid(c);
    let (m, n) = (table.m as usize, table.n as usize);
    let mut buf = FateBuf::new();
    match try_for_each_start_tape(n, max_span, |cells, head| {
        let mut a0 = 0usize;
        for &x in &cells[..head] {
            a0 = c.dl[a0 * n + x as usize] as usize;
        }
        let mut b0 = 0usize;
        for &x in cells[head + 1..].iter().rev() {
            b0 = c.dr[b0 * n + x as usize] as usize;
        }
        for state in 0..m {
            if buf.run_pre(&acts, c, valid, a0, b0, state, cells, head, max_steps)
                == Fate::Unresolved
            {
                return ControlFlow::Break((state, cells.to_vec(), head));
            }
        }
        ControlFlow::Continue(())
    }) {
        ControlFlow::Break(found) => Some(found),
        ControlFlow::Continue(()) => None,
    }
}

/// Where a run has got to after `steps` steps: state, the hull of the head
/// and the non-blank cells, and the head's place in it. `None` if it halts
/// first.
fn advance(
    table: &Table,
    state: usize,
    cells: &[u8],
    head: usize,
    steps: u32,
) -> Option<(usize, Vec<u8>, usize)> {
    let n = table.n as usize;
    let mut left: Vec<u8> = cells[..head].to_vec();
    let mut right: Vec<u8> = cells[head + 1..].iter().rev().copied().collect();
    let (mut q, mut s) = (state, cells[head]);
    for _ in 0..steps {
        let Action::Step { write, dir, next } =
            Table::decode(table.m, table.cells[q * n + s as usize])
        else {
            return None;
        };
        match dir {
            Dir::Right => {
                left.push(write);
                s = right.pop().unwrap_or(0);
            }
            Dir::Left => {
                right.push(write);
                s = left.pop().unwrap_or(0);
            }
        }
        q = next as usize;
    }
    let skip = left.iter().take_while(|&&x| x == 0).count();
    let mut hull: Vec<u8> = left[skip..].to_vec();
    let at = hull.len();
    hull.push(s);
    let keep = right.len() - right.iter().take_while(|&&x| x == 0).count();
    hull.extend(right[right.len() - keep..].iter().rev());
    Some((q, hull, at))
}

/// Most certificates [`patched`] joins.
const MAX_PATCHES: usize = 24;
/// Live states of a searched side automaton in [`patched`]: a quick pass and
/// a deeper one.
const PATCH_STATES: [usize; 2] = [6, 9];
/// Widest window of a least closed set in [`patched`].
const PATCH_WINDOW: usize = 8;
/// How far a run is followed before [`patched`] looks for a closed set
/// around where it has got to.
const PATCH_ADVANCE: u32 = 200;

/// A checked closed set containing one configuration that never halts, from
/// the cheapest source that has one: a small searched side automaton, the
/// least closed set over windows (a pattern travelling through blank tape has
/// one of those and no small side automaton), then a larger searched one.
fn patch(table: &Table, state: usize, cells: &[u8], head: usize) -> Option<Mitm> {
    let searched = |states: usize| {
        search(table, state, cells, head, &Limits::new(states))
            .found
            .map(|f| f.cert)
    };
    if let Some(c) = searched(PATCH_STATES[0]) {
        return Some(c);
    }
    for window in 1..=PATCH_WINDOW {
        if let Some(c) = Mitm::local_closure(table, state, cells, head, window) {
            return Some(minimize(&c));
        }
    }
    searched(PATCH_STATES[1])
}

/// Grow a certificate one closed set at a time: while some start
/// configuration is undecided, find a closed set containing where its run has
/// got to after a few steps (or the configuration itself), join it on, and
/// widen the join by deriving each side from the other. `None` when an
/// undecided configuration has no such set (a run that is merely slow has
/// none) or the joins outgrow `effort.max_states` a side.
pub fn patched(table: &Table, base: Mitm, effort: Effort) -> Option<(Mitm, usize)> {
    let mut cert = base;
    for patches in 0..=MAX_PATCHES {
        let Some((state, cells, head)) =
            first_unresolved(table, &cert, effort.max_span, effort.max_steps)
        else {
            return Some((cert, patches));
        };
        if patches == MAX_PATCHES {
            break;
        }
        let (q, hull, at) = advance(table, state, &cells, head, PATCH_ADVANCE)?;
        let found = patch(table, q, &hull, at).or_else(|| patch(table, state, &cells, head))?;
        cert = minimize(&union(&cert, &found));
        // Each side of the join, kept fixed, allows a greatest closed set that
        // contains the join; taking it tends to cover a whole family of runs
        // where the join covers one member.
        if let Some(wider) = Mitm::from_left(
            table,
            &Side {
                k: cert.kl,
                d: cert.dl.clone(),
            },
            effort.max_states,
        ) {
            cert = minimize(&wider);
        }
        if let Some(wider) = Mitm::from_right(
            table,
            &Side {
                k: cert.kr,
                d: cert.dr.clone(),
            },
            effort.max_states,
        ) {
            cert = minimize(&wider);
        }
        if cert.kl > effort.max_states || cert.kr > effort.max_states {
            break;
        }
    }
    None
}

/// The smallest candidate certificate that leaves no start configuration up
/// to `effort.max_span` undecided within `effort.max_steps`; failing all of
/// them, a certificate patched together from searched closed sets.
///
/// Exact precedence matches [`candidates`] (`alternate-left`, `learn-left`,
/// `alternate-right`, `learn-right`, stably sorted by `kl * kr`): alternations
/// are tested first so learned sides that cannot beat the best settling
/// alternation (in size and stable tie-break order) are skipped or state-capped.
pub fn find_split(surveyor: &mut Surveyor, table: &Table, effort: Effort) -> Option<Split> {
    let acts = pack_fate_table(table);
    let (m, n) = (table.m as usize, table.n as usize);
    let mut buf = FateBuf::new();

    // Group precedence in `candidates`: 0 = alternate-left, 1 = learn-left,
    // 2 = alternate-right, 3 = learn-right.
    let mut alts: Vec<(u8, String, Mitm)> = Vec::new();
    let alt_left = alternation(table, true, effort.max_states, effort.rounds);
    let has_alt_left_1 = !alt_left.is_empty();
    for (i, c) in alt_left.into_iter().enumerate() {
        alts.push((0, format!("alternate-left-{}", i + 1), c));
    }
    let alt_right = alternation(table, false, effort.max_states, effort.rounds);
    let has_alt_right_1 = !alt_right.is_empty();
    for (i, c) in alt_right.into_iter().enumerate() {
        alts.push((2, format!("alternate-right-{}", i + 1), c));
    }
    alts.sort_by_key(|(_, _, c)| c.kl * c.kr);

    let mut best: Option<(u8, usize, Split)> = None;
    let mut prev_cert: Option<Mitm> = None;
    for (group, source, cert) in alts {
        if prev_cert
            .as_ref()
            .is_some_and(|p| p.dl == cert.dl && p.dr == cert.dr && p.nonhalt == cert.nonhalt)
        {
            continue;
        }
        if let Some(audit) = audit_if_settled_with(
            &mut buf,
            &acts,
            m,
            n,
            &cert,
            effort.max_span,
            effort.max_steps,
        ) {
            let size = cert.kl * cert.kr;
            best = Some((
                group,
                size,
                Split {
                    cert,
                    audit,
                    source,
                },
            ));
            break;
        }
        prev_cert = Some(cert);
    }

    // Check whether `learn-left` (group 1) or `learn-right` (group 3) can beat `best`.
    let mut cache_cleared = false;
    let max_learn = surveyor.max_states_limit();

    // 1. `learn-left` (group 1): precedes `alternate-right` (2) on ties, follows `alternate-left` (0).
    let max_prod_left = match best {
        None => usize::MAX,
        Some((0, s, _)) => s.saturating_sub(1),
        Some((_, s, _)) => s,
    };
    // Any `learn-left` with `kl == 1` has `side == window(0)`, already in `alternate-left-1`.
    let need_learn_left =
        effort.experiments > 0 && (max_prod_left >= 2 || (!has_alt_left_1 && max_prod_left >= 1));
    if need_learn_left {
        surveyor.clear_oracle_cache();
        cache_cleared = true;
        let cap_k = max_learn.min(max_prod_left);
        let mut learned: Vec<(String, Mitm)> = Vec::new();
        for e in 1..=effort.experiments {
            let Some(side) = surveyor.learn_side_internal(table, true, e, cap_k) else {
                break;
            };
            if side.k == 1 && has_alt_left_1 {
                continue;
            }
            let max_derived = effort.max_states.min(max_prod_left / side.k);
            if max_derived == 0 {
                continue;
            }
            if let Some(c) = Mitm::from_left(table, &side, max_derived) {
                if c.kl * c.kr <= max_prod_left {
                    learned.push((format!("learn-left-{e}"), c));
                }
            }
        }
        learned.sort_by_key(|(_, c)| c.kl * c.kr);
        learned.dedup_by(|a, b| a.1.dl == b.1.dl && a.1.dr == b.1.dr && a.1.nonhalt == b.1.nonhalt);
        for (source, cert) in learned {
            if let Some(audit) = audit_if_settled_with(
                &mut buf,
                &acts,
                m,
                n,
                &cert,
                effort.max_span,
                effort.max_steps,
            ) {
                let size = cert.kl * cert.kr;
                best = Some((
                    1,
                    size,
                    Split {
                        cert,
                        audit,
                        source,
                    },
                ));
                break;
            }
        }
    }

    // 2. `learn-right` (group 3): follows groups 0, 1, and 2 on ties, so must be strictly smaller.
    let max_prod_right = match best {
        None => usize::MAX,
        Some((_, s, _)) => s.saturating_sub(1),
    };
    let need_learn_right = effort.experiments > 0
        && (max_prod_right >= 2 || (!has_alt_right_1 && max_prod_right >= 1));
    if need_learn_right {
        if !cache_cleared {
            surveyor.clear_oracle_cache();
        }
        let cap_k = max_learn.min(max_prod_right);
        let mut learned: Vec<(String, Mitm)> = Vec::new();
        for e in 1..=effort.experiments {
            let Some(side) = surveyor.learn_side_internal(table, false, e, cap_k) else {
                break;
            };
            if side.k == 1 && has_alt_right_1 {
                continue;
            }
            let max_derived = effort.max_states.min(max_prod_right / side.k);
            if max_derived == 0 {
                continue;
            }
            if let Some(c) = Mitm::from_right(table, &side, max_derived) {
                if c.kl * c.kr <= max_prod_right {
                    learned.push((format!("learn-right-{e}"), c));
                }
            }
        }
        learned.sort_by_key(|(_, c)| c.kl * c.kr);
        learned.dedup_by(|a, b| a.1.dl == b.1.dl && a.1.dr == b.1.dr && a.1.nonhalt == b.1.nonhalt);
        for (source, cert) in learned {
            if let Some(audit) = audit_if_settled_with(
                &mut buf,
                &acts,
                m,
                n,
                &cert,
                effort.max_span,
                effort.max_steps,
            ) {
                let size = cert.kl * cert.kr;
                best = Some((
                    3,
                    size,
                    Split {
                        cert,
                        audit,
                        source,
                    },
                ));
                break;
            }
        }
    }

    if let Some((_, _, split)) = best {
        return Some(split);
    }

    let empty = Mitm::over(m, n, Side::window(n, 0), Side::window(n, 0));
    let (cert, patches) = patched(table, empty, effort)?;
    let audit = audit(table, &cert, effort.max_span, effort.max_steps);
    Some(Split {
        cert,
        audit,
        source: format!("patched-{patches}"),
    })
}

/// One line per candidate of [`find_split`], saying how far it got.
pub fn trace_split(surveyor: &mut Surveyor, table: &Table, effort: Effort) -> Vec<String> {
    candidates(surveyor, table, effort)
        .into_iter()
        .map(|(source, cert)| {
            let a = audit(table, &cert, effort.max_span, effort.max_steps);
            format!(
                "{source}: {}x{} marked_classes={} complement_closed={} halted={} absorbed={} unresolved={} max_halt={} max_absorb={}",
                cert.kl,
                cert.kr,
                cert.marked(),
                cert.complement_closed(table),
                a.halted,
                a.absorbed,
                a.unresolved,
                a.max_halt,
                a.max_absorb
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::survey::Verdict;
    use crate::Machine;

    fn table(spec: &str) -> Table {
        Table::from_machine(&Machine::parse_standard(spec).unwrap()).unwrap()
    }

    /// With nothing marked, a fate is a plain run: halting step counts agree
    /// with the survey's simulator on every small start configuration.
    #[test]
    fn fates_agree_with_the_survey_on_halting() {
        for spec in [
            "1LA0RA1LB_2RA0RB---",
            "1RB1LB_1LA---",
            "1LB---_1RC0LB_1RB1RA",
        ] {
            let t = table(spec);
            let empty = Mitm::over(
                t.m as usize,
                t.n as usize,
                Side::window(t.n as usize, 0),
                Side::window(t.n as usize, 0),
            );
            let mut surveyor = Surveyor::new(t.n, 3000);
            let mut halts = 0;
            for_each_start(t.m as usize, t.n as usize, 5, |state, cells, head| {
                let want = surveyor.classify(&t, state as u8, cells, head);
                let got = fate(&t, &empty, state, cells, head, 3000);
                match want {
                    Verdict::Halt(steps) => {
                        halts += 1;
                        assert_eq!(got, Fate::Halt(steps), "{spec} {state} {cells:?} {head}");
                    }
                    _ => assert_eq!(got, Fate::Unresolved, "{spec} {state} {cells:?} {head}"),
                }
            });
            assert!(halts > 0 || spec.starts_with("1LB---"), "{spec}");
        }
    }

    /// A fate into the marked set agrees with membership recomputed from
    /// scratch along the run.
    #[test]
    fn absorption_agrees_with_membership() {
        let t = table("1LA0RA1LB_2RA0RB---");
        let side = Surveyor::new(3, 4000).learn_side(&t, false, 1).unwrap();
        let c = Mitm::from_right(&t, &side, 256).unwrap();
        assert!(c.check(&t) && c.marked() > 0);
        let (mut absorbed, mut late) = (0, 0);
        for_each_start(2, 3, 5, |state, cells, head| {
            let got = fate(&t, &c, state, cells, head, 4000);
            assert_eq!(got == Fate::Absorbed(0), c.contains(state, cells, head));
            if let Fate::Absorbed(steps) = got {
                absorbed += 1;
                late += (steps > 0) as u32;
                // Replay on an explicit tape and test membership at the end.
                let mut tape = vec![0u8; 9000];
                let origin = 4500;
                tape[origin..origin + cells.len()].copy_from_slice(cells);
                let (mut q, mut pos) = (state, origin + head);
                for _ in 0..steps {
                    let Action::Step { write, dir, next } =
                        Table::decode(t.m, t.cells[q * 3 + tape[pos] as usize])
                    else {
                        panic!("halted before absorption");
                    };
                    tape[pos] = write;
                    pos = if dir == Dir::Right { pos + 1 } else { pos - 1 };
                    q = next as usize;
                }
                let lo = tape
                    .iter()
                    .position(|&x| x != 0)
                    .map_or(pos, |i| i.min(pos));
                let hi = tape
                    .iter()
                    .rposition(|&x| x != 0)
                    .map_or(pos, |i| i.max(pos));
                assert!(c.contains(q, &tape[lo..=hi], pos - lo));
            }
        });
        assert!(absorbed > 0 && late > 0);
    }

    fn effort(max_span: usize, max_steps: u32) -> Effort {
        Effort {
            rounds: 6,
            experiments: 4,
            max_states: 256,
            max_span,
            max_steps,
        }
    }

    /// Exponential halters, bouncers and a machine whose runs escape to both
    /// sides get a certificate that passes the check and leaves no small
    /// start configuration undecided.
    #[test]
    fn splits_settle_small_configurations() {
        for spec in [
            "1LA0RA1LB_2RA0RB---",
            "1LA1RB---_1LB2LA0RB",
            "1LB1RB---_2RA0LB1LB",
            "1LB---_1RC0LB_1RB1RA",
            "0LA---0LB_0RB0LA2RB",
        ] {
            let t = table(spec);
            let mut surveyor = Surveyor::new(t.n, 20_000).with_max_states(40);
            let s = find_split(&mut surveyor, &t, effort(5, 20_000))
                .unwrap_or_else(|| panic!("{spec}"));
            assert!(s.cert.check(&t), "{spec}");
            assert!(
                s.audit.settled() && s.audit.marked > 0,
                "{spec}: {:?}",
                s.audit
            );
        }
    }

    /// A machine whose runs end in several periodic sweeps, which no single
    /// derived or learned candidate absorbs, is settled by joining searched
    /// closed sets, and the join passes the check.
    #[test]
    fn patching_settles_periodic_sweeps() {
        let t = table("1LB2RA1LA_2LA---1RA");
        let mut surveyor = Surveyor::new(t.n, 4000).with_max_states(40);
        let s = find_split(&mut surveyor, &t, effort(5, 4000)).expect("split");
        assert!(s.source.starts_with("patched-"), "{}", s.source);
        assert!(s.cert.check(&t) && s.audit.settled(), "{:?}", s.audit);
    }

    /// The union of two certificates passes the check and marks exactly the
    /// configurations either marks.
    #[test]
    fn union_marks_either() {
        let t = table("0LA---0LB_0RB0LA2RB");
        let x = Mitm::from_left(&t, &Side::window(3, 0), 256).unwrap();
        let y = Mitm::from_right(&t, &Side::window(3, 0), 256).unwrap();
        let u = union(&x, &y);
        assert!(x.check(&t) && y.check(&t) && u.check(&t));
        let mut both = 0;
        for_each_start(2, 3, 5, |state, cells, head| {
            let want = x.contains(state, cells, head) || y.contains(state, cells, head);
            assert_eq!(u.contains(state, cells, head), want);
            both += want as u32;
        });
        assert!(both > 0);
    }

    /// Along an alternation every certificate passes the check and the marked
    /// set does not shrink on small configurations.
    #[test]
    fn alternation_grows() {
        for spec in [
            "0LA---0LB_0RB0LA2RB",
            "1LA0RA1LB_2RA0RB---",
            "---0LB1LB_2RB2LA1RB",
        ] {
            let t = table(spec);
            for left in [true, false] {
                let list = alternation(&t, left, 256, 6);
                assert!(!list.is_empty(), "{spec}");
                let mut before = 0;
                for c in &list {
                    assert!(c.check(&t), "{spec}");
                    let a = audit(&t, c, 4, 50);
                    assert!(a.marked >= before, "{spec}: {} then {}", before, a.marked);
                    before = a.marked;
                }
            }
        }
    }

    /// A certificate with nothing marked has a closed complement, and marking
    /// one class of a machine that always halts breaks the check instead.
    #[test]
    fn complement_closed_on_trivial_markings() {
        let t = table("1RB---_1LA---");
        let mut c = Mitm::over(2, 2, Side::window(2, 1), Side::window(2, 1));
        assert!(c.complement_closed(&t));
        c.nonhalt.fill(true);
        assert!(c.complement_closed(&t) && !c.check(&t));
    }

    #[test]
    fn start_enumeration_matches_the_survey_count() {
        let mut count = 0u64;
        for_each_start(1, 2, 3, |_, _, _| count += 1);
        assert_eq!(count, 16);
    }
}
