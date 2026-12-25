//! Arbitrary-input survey: run every small start configuration of a machine
//! and sort the runs into halting, provably non-halting, and unresolved.
//!
//! This is reconnaissance, not proof. It answers "which machines of a class
//! are hard on finite inputs, and what do the hard ones look like" before any
//! decider is designed for them.
//!
//! A start configuration of span `L` is a state, `L` consecutive cells and a
//! head position among them, such that the cells are exactly the hull of the
//! head and the non-blank cells (so no configuration is counted at two spans).
//!
//! Start states from which no halting cell is reachable in the state graph
//! never halt on any tape and are settled without simulation. Two non-halting
//! detectors run alongside the simulation of the rest:
//!
//! - **Cycle.** The configuration repeats exactly (Brent's algorithm over a
//!   Zobrist hash of the tape; a 64-bit hash match is taken as equality).
//! - **Translated cycle.** The head reaches a new extreme position twice in the
//!   same state, and the tape between the far turning point and the head agrees
//!   at both times up to the shift. Everything beyond a new extreme is blank,
//!   so the run repeats shifted forever.
//!
//! A third rung keeps, per machine, a list of closed regular sets of
//! configurations ([`crate::regular::Mitm`]); a run that enters one never
//! halts. A set is added when a run reaches the step cap outside all of them:
//! the least closed set grown from the configuration the run has reached, at
//! the smallest window that works. The first time that fails, the machine
//! also gets the greatest closed sets over a few fixed side automata, learned
//! from its halting behaviour on small configurations or remembering the
//! cells nearest the head. Every set is checked before it is used.

use crate::enumerate::Table;
use crate::regular::{Mitm, Side};

/// Largest start span the survey supports.
pub const MAX_SPAN: usize = 24;

/// Default bound on the states of a learned side automaton.
pub const MAX_STATES: usize = 20;

/// Outcome of one run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verdict {
    /// Halted; the count includes the halting step, as `Utmost.run` does.
    Halt(u32),
    /// No state with a halt transition is reachable from the start state.
    NoHaltReachable,
    Cycle,
    TranslatedCycle,
    /// The run entered a marked class of a closed regular set.
    ClosedSet,
    Unresolved,
}

/// Bitmask of the states from which some halt transition is reachable through
/// the state graph (an edge `q → q'` for every step transition of `q`).
pub fn halt_reachable_states(table: &Table) -> u32 {
    let (m, n) = (table.m as usize, table.n as usize);
    let mut can = 0u32;
    for q in 0..m {
        if (0..n).any(|s| table.cells[q * n + s] == 0) {
            can |= 1 << q;
        }
    }
    loop {
        let mut grew = false;
        for q in 0..m {
            if can & (1 << q) != 0 {
                continue;
            }
            let reaches = (0..n).any(|s| {
                let code = table.cells[q * n + s];
                code != 0 && can & (1 << ((code - 1) % table.m)) != 0
            });
            if reaches {
                can |= 1 << q;
                grew = true;
            }
        }
        if !grew {
            return can;
        }
    }
}

/// One start configuration.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Start {
    pub state: u8,
    pub head: u8,
    pub span: u8,
    pub cells: [u8; MAX_SPAN],
}

impl Start {
    /// Parse the format [`Start::format`] writes, e.g. `B:01[2]0`.
    pub fn parse(text: &str) -> Option<Start> {
        let (state, rest) = text.split_once(':')?;
        let &[state] = state.as_bytes() else { return None };
        if !state.is_ascii_uppercase() {
            return None;
        }
        let mut start = Start {
            state: state - b'A',
            head: 0,
            span: 0,
            cells: [0; MAX_SPAN],
        };
        let mut head = None;
        let mut bracket = false;
        for ch in rest.chars() {
            match ch {
                '[' if head.is_none() && !bracket => bracket = true,
                ']' if bracket && head.is_some() => bracket = false,
                _ => {
                    let c = ch.to_digit(36)? as u8;
                    let i = start.span as usize;
                    if i >= MAX_SPAN || bracket && head.is_some() {
                        return None;
                    }
                    if bracket {
                        head = Some(i as u8);
                    }
                    start.cells[i] = c;
                    start.span += 1;
                }
            }
        }
        start.head = head?;
        (!bracket).then_some(start)
    }

    /// `B:01[2]0` style: state, then the cells with the head cell bracketed.
    pub fn format(&self) -> String {
        let mut s = String::new();
        s.push((b'A' + self.state) as char);
        s.push(':');
        for i in 0..self.span as usize {
            let c = self.cells[i];
            let ch = if c < 10 { b'0' + c } else { b'a' + c - 10 } as char;
            if i == self.head as usize {
                s.push('[');
                s.push(ch);
                s.push(']');
            } else {
                s.push(ch);
            }
        }
        s
    }
}

/// Per-machine totals over all start configurations up to a span.
#[derive(Clone, Debug)]
pub struct MachineStats {
    pub configs: u64,
    pub halted: u64,
    pub no_halt_reachable: u64,
    pub cycles: u64,
    pub translated: u64,
    pub closed: u64,
    pub unresolved: u64,
    pub max_halt: u32,
    pub max_halt_by_span: [u32; MAX_SPAN + 1],
    pub unresolved_by_span: [u32; MAX_SPAN + 1],
    pub worst_halt: Option<Start>,
    pub first_unresolved: Option<Start>,
}

impl Default for MachineStats {
    fn default() -> Self {
        MachineStats {
            configs: 0,
            halted: 0,
            no_halt_reachable: 0,
            cycles: 0,
            translated: 0,
            closed: 0,
            unresolved: 0,
            max_halt: 0,
            max_halt_by_span: [0; MAX_SPAN + 1],
            unresolved_by_span: [0; MAX_SPAN + 1],
            worst_halt: None,
            first_unresolved: None,
        }
    }
}

/// Transition table unpacked for the inner loop.
#[derive(Clone, Copy)]
struct Packed {
    n: usize,
    halt: [bool; 16],
    write: [u8; 16],
    right: [bool; 16],
    next: [u8; 16],
}

impl Packed {
    fn new(t: &Table) -> Self {
        let mut p = Packed {
            n: t.n as usize,
            halt: [true; 16],
            write: [0; 16],
            right: [false; 16],
            next: [0; 16],
        };
        for i in 0..t.len() {
            let code = t.cells[i];
            if code != 0 {
                let c = code - 1;
                let wd = c / t.m;
                p.halt[i] = false;
                p.write[i] = wd / 2;
                p.right[i] = wd % 2 == 1;
                p.next[i] = c % t.m;
            }
        }
        p
    }
}

/// Record of the head reaching a new extreme, kept for the translated-cycle check.
struct Extreme {
    set: bool,
    state: usize,
    pos: usize,
    /// Tape between the far touched bound and `pos` at the time of the record.
    snap: Vec<u8>,
    /// Position of `snap[0]`.
    snap_lo: usize,
    /// Farthest the head has gone back from `pos` since.
    turn: usize,
    count: u32,
}

impl Extreme {
    fn new() -> Self {
        Extreme {
            set: false,
            state: 0,
            pos: 0,
            snap: Vec::new(),
            snap_lo: 0,
            turn: 0,
            count: 0,
        }
    }

    fn reset(&mut self) {
        self.set = false;
        self.count = 0;
    }

    #[inline]
    fn at(&self, x: usize) -> u8 {
        if x >= self.snap_lo && x - self.snap_lo < self.snap.len() {
            self.snap[x - self.snap_lo]
        } else {
            0
        }
    }
}

/// The configuration a run had reached when it was cut off.
#[derive(Clone, Debug, Default)]
pub struct Reached {
    pub state: usize,
    pub head: usize,
    pub cells: Vec<u8>,
}

/// Most run-grown closed sets kept per machine.
const MAX_CLOSED_SETS: usize = 12;

/// Most states the derived side of a fixed-side closed set may have.
pub const MAX_DERIVED_STATES: usize = 256;

/// Reusable simulator state for one thread.
pub struct Surveyor {
    symbols: usize,
    max_steps: u32,
    /// Largest window for closed sets grown from a run; `0` turns them off.
    windows: usize,
    /// Longest experiments for learned side automata; `0` turns them off.
    experiments: usize,
    max_states: usize,
    /// Where a run stood when it reached the step cap.
    last: Reached,
    origin: usize,
    tape: Vec<u8>,
    zobrist: Vec<u64>,
    right: Extreme,
    left: Extreme,
}

fn splitmix64(x: &mut u64) -> u64 {
    *x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

impl Surveyor {
    pub fn new(symbols: u8, max_steps: u32) -> Self {
        let symbols = symbols as usize;
        let width = 2 * max_steps as usize + MAX_SPAN + 8;
        let mut seed = 0x5EED_0F_A7A9E_u64;
        let mut zobrist = vec![0u64; width * symbols];
        for (i, z) in zobrist.iter_mut().enumerate() {
            // The blank symbol contributes nothing, so untouched cells are free.
            if i % symbols != 0 {
                *z = splitmix64(&mut seed);
            }
        }
        Surveyor {
            symbols,
            max_steps,
            windows: 0,
            experiments: 0,
            max_states: MAX_STATES,
            last: Reached::default(),
            origin: max_steps as usize + 4,
            tape: vec![0u8; width],
            zobrist,
            right: Extreme::new(),
            left: Extreme::new(),
        }
    }

    /// Grow closed sets from runs that reach the step cap, trying windows
    /// `1..=windows`.
    pub fn with_windows(mut self, windows: usize) -> Self {
        self.windows = windows;
        self
    }

    /// The configuration the last unresolved run had reached.
    pub fn reached(&self) -> &Reached {
        &self.last
    }

    /// Learn side automata with experiments on half-tapes of length
    /// `1..=experiments`.
    pub fn with_experiments(mut self, experiments: usize) -> Self {
        self.experiments = experiments;
        self
    }

    /// Bound the states of each learned side automaton.
    pub fn with_max_states(mut self, max_states: usize) -> Self {
        self.max_states = max_states;
        self
    }

    /// A side automaton learned with this surveyor as the halting oracle.
    pub fn learn_side(&mut self, table: &Table, left: bool, experiment_len: usize) -> Option<Side> {
        let packed = Packed::new(table);
        let can_halt = halt_reachable_states(table);
        let (m, n) = (table.m as usize, table.n as usize);
        let max_states = self.max_states;
        let mut oracle = |q: usize, cells: &[u8], head: usize| {
            can_halt & (1 << q) != 0
                && matches!(
                    self.classify_packed(&packed, &[], q as u8, cells, head),
                    Verdict::Halt(_)
                )
        };
        Side::learn(m, n, left, experiment_len, max_states, MAX_SPAN, &mut oracle)
    }

    /// The greatest closed sets over fixed side automata, in both
    /// orientations: sides learned at experiment lengths `1..=experiments`,
    /// and window sides of depth `0..=windows`. Empty sets and repeats are
    /// left out, and every set returned has passed its check.
    pub fn fixed_side_sets(&mut self, table: &Table) -> Vec<Mitm> {
        let n = table.n as usize;
        let mut out: Vec<Mitm> = Vec::new();
        for left in [true, false] {
            let mut sides: Vec<Side> = (0..=self.windows)
                .map(|depth| Side::window(n, depth))
                .collect();
            for e in 1..=self.experiments {
                sides.extend(self.learn_side(table, left, e));
            }
            for side in &sides {
                let c = if left {
                    Mitm::from_left(table, side, MAX_DERIVED_STATES)
                } else {
                    Mitm::from_right(table, side, MAX_DERIVED_STATES)
                };
                let Some(c) = c else { continue };
                if c.marked() > 0 && !out.contains(&c) {
                    assert!(c.check(table), "fixed-side closed set fails its check");
                    out.push(c);
                }
            }
        }
        out
    }

    /// Run `table` from `state` on `cells` with the head on `cells[head]`.
    pub fn classify(&mut self, table: &Table, state: u8, cells: &[u8], head: usize) -> Verdict {
        assert_eq!(table.n as usize, self.symbols);
        let packed = Packed::new(table);
        self.classify_packed(&packed, &[], state, cells, head)
    }

    /// As [`Surveyor::classify`], also watching for the run to enter one of
    /// the closed sets.
    pub fn classify_with(
        &mut self,
        table: &Table,
        closed: &[Mitm],
        state: u8,
        cells: &[u8],
        head: usize,
    ) -> Verdict {
        assert_eq!(table.n as usize, self.symbols);
        let packed = Packed::new(table);
        self.classify_packed(&packed, closed, state, cells, head)
    }

    /// On `Verdict::Unresolved` the configuration reached is left in `self.last`.
    fn classify_packed(
        &mut self,
        tab: &Packed,
        closed: &[Mitm],
        state: u8,
        cells: &[u8],
        head: usize,
    ) -> Verdict {
        debug_assert!(!cells.is_empty() && cells.len() <= MAX_SPAN && head < cells.len());
        let n = tab.n;
        let o = self.origin;
        let mut hash = 0u64;
        for (i, &c) in cells.iter().enumerate() {
            self.tape[o + i] = c;
            hash ^= self.zobrist[(o + i) * n + c as usize];
        }
        // Touched bounds: everything outside `[lo, hi]` is blank and unvisited.
        let mut lo = o;
        let mut hi = o + cells.len() - 1;
        let mut pos = o + head;
        let mut q = state as usize;
        let mut steps = 0u32;
        self.right.reset();
        self.left.reset();

        // Brent's cycle detection over (state, position, tape hash).
        let (mut t_q, mut t_pos, mut t_hash) = (q, pos, hash);
        let mut power = 1u32;
        let mut lam = 0u32;

        let verdict = loop {
            let s = self.tape[pos] as usize;
            let e = q * n + s;
            if tab.halt[e] {
                break Verdict::Halt(steps + 1);
            }
            if steps >= self.max_steps {
                if closed
                    .iter()
                    .any(|c| c.contains(q, &self.tape[lo..=hi], pos - lo))
                {
                    break Verdict::ClosedSet;
                }
                self.last.state = q;
                self.last.head = pos - lo;
                self.last.cells.clear();
                self.last.cells.extend_from_slice(&self.tape[lo..=hi]);
                break Verdict::Unresolved;
            }
            let w = tab.write[e] as usize;
            if w != s {
                hash ^= self.zobrist[pos * n + s] ^ self.zobrist[pos * n + w];
                self.tape[pos] = w as u8;
            }
            q = tab.next[e] as usize;
            if tab.right[e] {
                pos += 1;
            } else {
                pos -= 1;
            }
            steps += 1;

            if pos < self.right.turn {
                self.right.turn = pos;
            }
            if pos > self.left.turn {
                self.left.turn = pos;
            }

            if pos > hi {
                hi = pos;
                let r = &mut self.right;
                r.count += 1;
                if r.set && r.state == q {
                    let shift = pos - r.pos;
                    let mut same = true;
                    let mut x = r.turn;
                    while x <= r.pos {
                        if r.at(x) != self.tape[x + shift] {
                            same = false;
                            break;
                        }
                        x += 1;
                    }
                    if same {
                        break Verdict::TranslatedCycle;
                    }
                }
                if r.count.is_power_of_two() {
                    r.set = true;
                    r.state = q;
                    r.pos = pos;
                    r.snap_lo = lo;
                    r.snap.clear();
                    r.snap.extend_from_slice(&self.tape[lo..=pos]);
                    r.turn = pos;
                }
            } else if pos < lo {
                lo = pos;
                let l = &mut self.left;
                l.count += 1;
                if l.set && l.state == q {
                    let shift = l.pos - pos;
                    let mut same = true;
                    let mut x = l.pos;
                    while x <= l.turn {
                        if l.at(x) != self.tape[x - shift] {
                            same = false;
                            break;
                        }
                        x += 1;
                    }
                    if same {
                        break Verdict::TranslatedCycle;
                    }
                }
                if l.count.is_power_of_two() {
                    l.set = true;
                    l.state = q;
                    l.pos = pos;
                    l.snap_lo = pos;
                    l.snap.clear();
                    l.snap.extend_from_slice(&self.tape[pos..=hi]);
                    l.turn = pos;
                }
            }

            if q == t_q && pos == t_pos && hash == t_hash {
                break Verdict::Cycle;
            }
            lam += 1;
            if lam == power {
                // Checkpoints double, so the closed-set test costs O(span · log steps).
                if power >= 16
                    && closed
                        .iter()
                        .any(|c| c.contains(q, &self.tape[lo..=hi], pos - lo))
                {
                    break Verdict::ClosedSet;
                }
                t_q = q;
                t_pos = pos;
                t_hash = hash;
                power = power.saturating_mul(2);
                lam = 0;
            }
        };

        for c in &mut self.tape[lo..=hi] {
            *c = 0;
        }
        verdict
    }

    /// Try to certify the configuration in `self.last` as non-halting with a
    /// new closed set, keeping the set for later runs of the same machine.
    fn settle(&mut self, table: &Table, closed: &mut Vec<Mitm>, fixed_tried: &mut bool) -> bool {
        let found = (1..=self.windows).find_map(|w| {
            Mitm::local_closure(table, self.last.state, &self.last.cells, self.last.head, w)
        });
        if let Some(c) = found {
            // Every closed-set verdict rests on a certificate that passed the
            // same check the Lean kernel runs.
            assert!(c.check(table), "run-grown closed set fails its check");
            if closed.len() < MAX_CLOSED_SETS {
                closed.push(c);
            }
            return true;
        }
        if !*fixed_tried {
            *fixed_tried = true;
            let reached = self.last.clone();
            let sets = self.fixed_side_sets(table);
            let inside = sets
                .iter()
                .any(|c| c.contains(reached.state, &reached.cells, reached.head));
            closed.extend(sets);
            return inside;
        }
        false
    }

    /// Survey every start configuration of span `1..=max_span`.
    pub fn survey(&mut self, table: &Table, max_span: usize) -> MachineStats {
        assert!(max_span >= 1 && max_span <= MAX_SPAN);
        assert_eq!(table.n as usize, self.symbols);
        let packed = Packed::new(table);
        let can_halt = halt_reachable_states(table);
        let n = self.symbols;
        let mut stats = MachineStats::default();
        // Closed sets found so far for this machine.
        let mut closed: Vec<Mitm> = Vec::new();
        let mut fixed_tried = false;
        let mut cells = [0u8; MAX_SPAN];
        for span in 1..=max_span {
            let total = (n as u64).pow(span as u32);
            for code in 0..total {
                let mut c = code;
                for cell in cells.iter_mut().take(span) {
                    *cell = (c % n as u64) as u8;
                    c /= n as u64;
                }
                for head in 0..span {
                    let left_ok = head == 0 || cells[0] != 0;
                    let right_ok = head == span - 1 || cells[span - 1] != 0;
                    if !(left_ok && right_ok) {
                        continue;
                    }
                    for state in 0..table.m {
                        let v = if can_halt & (1 << state) == 0 {
                            Verdict::NoHaltReachable
                        } else {
                            let v = self.classify_packed(&packed, &closed, state, &cells[..span], head);
                            if v == Verdict::Unresolved
                                && self.settle(table, &mut closed, &mut fixed_tried)
                            {
                                Verdict::ClosedSet
                            } else {
                                v
                            }
                        };
                        stats.configs += 1;
                        let start = Start {
                            state,
                            head: head as u8,
                            span: span as u8,
                            cells,
                        };
                        match v {
                            Verdict::Halt(k) => {
                                stats.halted += 1;
                                if k > stats.max_halt_by_span[span] {
                                    stats.max_halt_by_span[span] = k;
                                }
                                if k > stats.max_halt {
                                    stats.max_halt = k;
                                    stats.worst_halt = Some(start);
                                }
                            }
                            Verdict::NoHaltReachable => stats.no_halt_reachable += 1,
                            Verdict::Cycle => stats.cycles += 1,
                            Verdict::TranslatedCycle => stats.translated += 1,
                            Verdict::ClosedSet => stats.closed += 1,
                            Verdict::Unresolved => {
                                stats.unresolved += 1;
                                stats.unresolved_by_span[span] += 1;
                                if stats.first_unresolved.is_none() {
                                    stats.first_unresolved = Some(start);
                                }
                            }
                        }
                    }
                }
            }
        }
        stats
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::enumerate::symmetries;
    use crate::reference;

    fn random_table(m: u8, n: u8, seed: &mut u64) -> Table {
        let mut t = Table::all_halt(m, n);
        let radix = Table::radix(m, n) as u64;
        for i in 0..t.len() {
            // Halt on roughly one cell in six, so most tables can halt.
            t.cells[i] = if splitmix64(seed) % 6 == 0 {
                0
            } else {
                1 + (splitmix64(seed) % (radix - 1)) as u8
            };
        }
        t
    }

    /// Halting runs match the reference step count; runs declared non-halting
    /// are still running long after the survey gave up watching.
    #[test]
    fn verdicts_agree_with_reference() {
        let mut seed = 7u64;
        let (mut halts, mut nonhalts) = (0u32, 0u32);
        for &(m, n) in &[(2u8, 3u8), (4, 2), (3, 3), (2, 4)] {
            let mut sv = Surveyor::new(n, 300);
            for _ in 0..400 {
                let t = random_table(m, n, &mut seed);
                let machine = t.to_machine();
                for _ in 0..12 {
                    let span = 1 + (splitmix64(&mut seed) % 6) as usize;
                    let cells: Vec<u8> = (0..span)
                        .map(|_| (splitmix64(&mut seed) % n as u64) as u8)
                        .collect();
                    let state = (splitmix64(&mut seed) % m as u64) as u8;
                    let truth = reference::run(&machine, state, &cells, 20_000);
                    match sv.classify(&t, state, &cells, 0) {
                        Verdict::Halt(k) => {
                            assert!(truth.halted());
                            assert_eq!(truth.steps(), k as u64);
                            halts += 1;
                        }
                        Verdict::Cycle | Verdict::TranslatedCycle => {
                            assert!(!truth.halted(), "{} {:?}", machine.format_standard(), cells);
                            nonhalts += 1;
                        }
                        Verdict::NoHaltReachable | Verdict::ClosedSet | Verdict::Unresolved => {}
                    }
                    if halt_reachable_states(&t) & (1 << state) == 0 {
                        assert!(!truth.halted());
                    }
                }
            }
        }
        assert!(halts > 1_000 && nonhalts > 1_000, "{halts} {nonhalts}");
    }

    /// A symmetry carries each run to a run with the same verdict, which checks
    /// the group action and the left/right balance of the detectors together.
    #[test]
    fn symmetries_preserve_verdicts() {
        let mut seed = 11u64;
        for &(m, n) in &[(2u8, 3u8), (4, 2), (3, 3)] {
            let group = symmetries(m, n);
            let mut sv = Surveyor::new(n, 400);
            for _ in 0..150 {
                let t = random_table(m, n, &mut seed);
                for _ in 0..6 {
                    let span = 1 + (splitmix64(&mut seed) % 6) as usize;
                    let cells: Vec<u8> = (0..span)
                        .map(|_| (splitmix64(&mut seed) % n as u64) as u8)
                        .collect();
                    let head = (splitmix64(&mut seed) % span as u64) as usize;
                    let state = (splitmix64(&mut seed) % m as u64) as u8;
                    let base = sv.classify(&t, state, &cells, head);
                    for g in &group {
                        let mut img: Vec<u8> =
                            cells.iter().map(|&c| g.symbol_perm[c as usize]).collect();
                        let mut img_head = head;
                        if g.flip {
                            img.reverse();
                            img_head = span - 1 - head;
                        }
                        let got =
                            sv.classify(&g.apply(&t), g.state_perm[state as usize], &img, img_head);
                        assert_eq!(got, base);
                    }
                }
            }
        }
    }

    #[test]
    fn span_enumeration_counts_each_configuration_once() {
        // Spans 1..=3 over 2 symbols: 2 + 4 + 10 = 16 hull-exact (cells, head) pairs.
        let t = Table::all_halt(1, 2);
        let mut sv = Surveyor::new(2, 10);
        let stats = sv.survey(&t, 3);
        assert_eq!(stats.configs, 16);
        assert_eq!(stats.halted, 16);
        assert_eq!(stats.max_halt, 1);
    }
}
