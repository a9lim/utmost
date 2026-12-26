//! The 2-tag universal machines: Rogozhin's `UTM(2,18)` and `UTM(4,6)`
//! (Theoret. Comput. Sci. 168 (1996) 215-240) and Kudlek and Rogozhin's
//! `UTM(3,9)` (DLT 2001, LNCS 2295 (2002) 311-318).
//!
//! All three keep the tape as `P R S`: `P` codes the productions, `S` codes the
//! current word in unary, and `R` is what is left of the symbols already
//! consumed, all rewritten to the plain `1`. One production is simulated by one
//! cycle, and each machine has a transition that opens the next cycle (`U(2,18)`
//! uses it once more, in the step before it halts); the bench stops there and
//! decodes the whole tape.
//!
//! Tables are written with the papers' symbol names (`x<` and `x>` for a left
//! or right arrow over `x`) and the blank symbol first, so the blank is `0`.

use std::collections::VecDeque;

use crate::tm::{Action, Dir, Machine};
use crate::universal::neary_woods::Tracked;
use crate::universal::sim::{Sim, Stop};
use crate::universal::tag::TwoTag;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rz {
    U2x18,
    U3x9,
    U4x6,
}

pub const ALL: [Rz; 3] = [Rz::U2x18, Rz::U3x9, Rz::U4x6];

const NAMES_2X18: [&str; 18] = [
    "1<", "1", "1>", "11>", "11<", "b", "b>", "b<", "b1>", "b1<", "b2", "b3", "c", "c>", "c<",
    "c1>", "c1<", "c2",
];
const NAMES_3X9: [&str; 9] = ["1<", "1", "1>", "b", "b<", "b>", "c", "c<", "c>"];
const NAMES_4X6: [&str; 6] = ["0", "1", "b", "b<", "b>", "c"];

/// `state read write move next`, one transition per line; `-` halts.
const SPEC_2X18: &str = "
    1 1   c2  L 1    2 1   1<  R 2
    1 1>  11< R 1    2 1>  1<  R 2
    1 1<  c2  L 1    2 1<  1>  L 2
    1 11> 1   R 1    2 11> 11< R 2
    1 11< 11> L 1    2 11< 1   L 2
    1 b   b<  R 1    2 b   b2  R 1
    1 b>  b1< R 1    2 b>  b<  R 2
    1 b<  b   L 1    2 b<  b>  L 2
    1 b1> b   R 1    2 b1> b1< R 2
    1 b1< b1> L 1    2 b1< b>  L 2
    1 b2  b3  L 2    2 b2  b   R 1
    1 b3  b1> L 2    2 b3  b1< R 2
    1 c   1>  L 2    2 c   c<  R 2
    1 c>  c<  R 1    2 c>  c<  R 2
    1 c<  c1> L 1    2 c<  c>  L 2
    1 c1> c1< R 2    2 c1> c2  R 2
    1 c1< -   - -    2 c1< c2  L 1
    1 c2  1<  R 1    2 c2  c   L 2
";

const SPEC_3X9: &str = "
    1 b  b< R 1    2 b  b> L 3    3 b  c> R 1
    1 b< b  L 1    2 b< b> L 2    3 b< b> L 3
    1 b> b< R 1    2 b> b< R 2    3 b> b  R 3
    1 1  c> L 1    2 1  1< R 2    3 1  1  R 3
    1 1> c< R 1    2 1> 1< R 2    3 1> -  - -
    1 1< c> L 1    2 1< 1> L 2    3 1< c  L 3
    1 c  1> L 2    2 c  c< R 2    3 c  1  R 1
    1 c< 1  L 3    2 c< c> L 2    3 c< 1  L 3
    1 c> 1< R 1    2 c> c< R 2    3 c> b> L 2
";

const SPEC_4X6: &str = "
    1 1  b< L 1    2 1  0  R 2    3 1  1  R 3    4 1  0  R 4
    1 b  b> R 1    2 b  b> L 3    3 b  b< R 4    4 b  c  L 2
    1 b> b  L 1    2 b> b< R 2    3 b> b  R 3    4 b> b< R 4
    1 b< 0  R 1    2 b< b> L 2    3 b< -  - -    4 b< -  - -
    1 0  b< L 1    2 0  1  L 2    3 0  c  R 1    4 0  c  L 2
    1 c  0  R 4    2 c  b  R 2    3 c  1  R 1    4 c  b  R 4
";

fn build(names: &[&str], states: u8, spec: &str) -> Machine {
    let sym = |s: &str| {
        names
            .iter()
            .position(|n| *n == s)
            .unwrap_or_else(|| panic!("unknown symbol {s}")) as u8
    };
    let n = names.len();
    let mut table = vec![None; states as usize * n];
    let tok: Vec<&str> = spec.split_whitespace().collect();
    assert!(tok.len() % 5 == 0, "spec is not a list of quintuples");
    for q in tok.chunks(5) {
        let state: u8 = q[0].parse().expect("state number");
        let slot = (state as usize - 1) * n + sym(q[1]) as usize;
        assert!(table[slot].is_none(), "entry given twice");
        table[slot] = Some(if q[2] == "-" {
            Action::Halt
        } else {
            let dir = match q[3] {
                "L" => Dir::Left,
                "R" => Dir::Right,
                other => panic!("bad move {other}"),
            };
            let next: u8 = q[4].parse().expect("next state");
            Action::Step {
                write: sym(q[2]),
                dir,
                next: next - 1,
            }
        });
    }
    let table: Vec<Action> = table
        .into_iter()
        .map(|a| a.expect("entry missing from spec"))
        .collect();
    Machine::new(states, n as u8, table).expect("valid table")
}

/// A universal machine's initial tape for one tag system and word.
#[derive(Debug, Clone)]
pub struct Encoded {
    pub cells: Vec<u8>,
    pub head: usize,
    /// Length of the production code `P`, which starts at cell 0.
    pub program_len: usize,
}

impl Rz {
    pub fn name(self) -> &'static str {
        match self {
            Rz::U2x18 => "U(2,18)",
            Rz::U3x9 => "U(3,9)",
            Rz::U4x6 => "U(4,6)",
        }
    }

    pub fn names(self) -> &'static [&'static str] {
        match self {
            Rz::U2x18 => &NAMES_2X18,
            Rz::U3x9 => &NAMES_3X9,
            Rz::U4x6 => &NAMES_4X6,
        }
    }

    pub fn machine(self) -> Machine {
        match self {
            Rz::U2x18 => build(&NAMES_2X18, 2, SPEC_2X18),
            Rz::U3x9 => build(&NAMES_3X9, 3, SPEC_3X9),
            Rz::U4x6 => build(&NAMES_4X6, 4, SPEC_4X6),
        }
    }

    fn sym(self, name: &str) -> u8 {
        self.names()
            .iter()
            .position(|n| *n == name)
            .expect("symbol name") as u8
    }

    /// State the machine is started in (0-based).
    pub fn start_state(self) -> u8 {
        match self {
            Rz::U2x18 | Rz::U4x6 => 0,
            Rz::U3x9 => 2,
        }
    }

    /// The transition that opens a cycle, as `(state, symbol)`.
    pub fn boundary(self) -> (u8, u8) {
        match self {
            Rz::U2x18 => (1, self.sym("c1<")),
            Rz::U3x9 => (2, self.sym("c")),
            Rz::U4x6 => (2, self.sym("c")),
        }
    }

    /// Whether the machine can take `t`: every production must be non-empty
    /// and the one halting symbol last; `U(4,6)` further needs Rogozhin's
    /// class `T2` (productions `a_n a_n beta` with `beta` non-empty, except
    /// `a_n -> a_n a_n`, where `a_n` is the last non-halting symbol).
    pub fn accepts(self, t: &TwoTag) -> bool {
        if !t.rogozhin_form() {
            return false;
        }
        if self != Rz::U4x6 {
            return true;
        }
        let n = t.prods.len() - 1;
        if n < 1 {
            return false;
        }
        let an = (n - 1) as u32;
        t.prods[..n].iter().enumerate().all(|(i, p)| {
            let w = p.as_ref().expect("rogozhin_form");
            w.len() >= 2
                && w[0] == an
                && w[1] == an
                && if i == n - 1 {
                    w.len() == 2
                } else {
                    w.len() > 2
                }
        })
    }

    /// Unary code lengths `N_1 .. N_{n+1}` (index 0 is symbol 0).
    pub fn lengths(self, t: &TwoTag) -> Vec<usize> {
        let mut n = vec![1usize];
        for p in &t.prods[..t.prods.len() - 1] {
            let m = p.as_ref().expect("rogozhin_form").len();
            let last = *n.last().expect("non-empty");
            n.push(match self {
                Rz::U2x18 => last + m + 1,
                Rz::U3x9 => last + 2 * m + 2,
                Rz::U4x6 => last + 2 * m,
            });
        }
        n
    }

    /// The production code `P = P_{n+1} P_n ... P_1 P_0`.
    pub fn program(self, t: &TwoTag) -> Vec<u8> {
        let len = self.lengths(t);
        let n = t.prods.len() - 1;
        let (one, b) = (self.sym("1"), self.sym("b"));
        let mut out = Vec::new();
        match self {
            Rz::U2x18 => out.extend([self.sym("c1<"), self.sym("c1<")]),
            Rz::U3x9 => out.extend([self.sym("1>"), b]),
            Rz::U4x6 => out.extend([self.sym("b<"), b]),
        }
        for i in (0..n).rev() {
            let w = t.prods[i].as_ref().expect("rogozhin_form");
            match self {
                Rz::U2x18 => {
                    // bb 1^{N(last)} 1b 1^{N(..)} ... 1b 1^{N(first)}
                    out.extend([b, b]);
                    for (j, &a) in w.iter().rev().enumerate() {
                        if j > 0 {
                            out.extend([one, b]);
                        }
                        out.extend(std::iter::repeat_n(one, len[a as usize]));
                    }
                }
                Rz::U3x9 => {
                    // b1b bb 1^{N(last)} bb ... bb 1^{N(first)}
                    out.extend([b, one, b]);
                    for &a in w.iter().rev() {
                        out.extend([b, b]);
                        out.extend(std::iter::repeat_n(one, len[a as usize]));
                    }
                }
                Rz::U4x6 => {
                    // b1b 1^{N(last)} bb ... 1^{N(third)} bb 1^{N_n} bb 1^{N_n - N_i}
                    out.extend([b, one, b]);
                    for &a in w[2..].iter().rev() {
                        out.extend(std::iter::repeat_n(one, len[a as usize]));
                        out.extend([b, b]);
                    }
                    out.extend(std::iter::repeat_n(one, len[n - 1]));
                    out.extend([b, b]);
                    out.extend(std::iter::repeat_n(one, len[n - 1] - len[i]));
                }
            }
        }
        match self {
            Rz::U2x18 => out.extend([b, b]),
            Rz::U3x9 | Rz::U4x6 => out.push(b),
        }
        out
    }

    /// The code `S` of a word, including any end marker.
    pub fn dataword(self, t: &TwoTag, word: &[u32]) -> Vec<u8> {
        let len = self.lengths(t);
        let (one, c) = (self.sym("1"), self.sym("c"));
        let mut out = Vec::new();
        for (i, &a) in word.iter().enumerate() {
            let ones = std::iter::repeat_n(one, len[a as usize]);
            match self {
                Rz::U2x18 => {
                    out.extend(ones);
                    out.push(c);
                }
                Rz::U3x9 => {
                    out.push(c);
                    out.extend(ones);
                }
                Rz::U4x6 => {
                    if i > 0 {
                        out.push(c);
                    }
                    out.extend(ones);
                }
            }
        }
        if self == Rz::U3x9 {
            out.push(self.sym("c>"));
        }
        out
    }

    pub fn encode(self, t: &TwoTag, word: &[u32]) -> Encoded {
        assert!(self.accepts(t), "tag system outside the machine's class");
        let mut cells = self.program(t);
        let program_len = cells.len();
        cells.extend(self.dataword(t, word));
        let head = match self {
            Rz::U2x18 => program_len - 1,
            Rz::U3x9 | Rz::U4x6 => program_len,
        };
        Encoded {
            cells,
            head,
            program_len,
        }
    }
}

/// Render a tape slice with run lengths, for diagnostics.
pub fn show(rz: Rz, cells: &[u8]) -> String {
    let names = rz.names();
    let mut out = String::new();
    let mut i = 0;
    while i < cells.len() {
        let mut j = i;
        while j < cells.len() && cells[j] == cells[i] {
            j += 1;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(names[cells[i] as usize]);
        if j - i > 1 {
            out.push_str(&format!("^{}", j - i));
        }
        i = j;
    }
    out
}

/// Decode the tape at a cycle boundary into the word it codes, or say what is
/// wrong with it. `sim` has just applied the boundary transition (or has not
/// moved yet). The tape must be `P R S` with `P` intact, `R` made only of the
/// machine's filler symbols, and nothing outside.
fn decode(rz: Rz, t: &TwoTag, enc: &Encoded, sim: &Sim, opened: bool) -> Result<Vec<u32>, String> {
    let len = rz.lengths(t);
    let base = sim.origin;
    let (lo, hi) = sim.span();
    if lo < base {
        return Err("wrote left of the production code".into());
    }
    let tape = &sim.tape[base..hi];
    if tape.len() < enc.program_len || tape[..enc.program_len] != enc.cells[..enc.program_len] {
        return Err(format!(
            "production code not restored: {}",
            show(rz, &tape[..enc.program_len.min(tape.len())])
        ));
    }
    let head = sim.head - base;
    let (one, c) = (rz.sym("1"), rz.sym("c"));
    // Where S starts, and the cells of S with the opening transition undone.
    let (s_start, mut s): (usize, Vec<u8>) = match rz {
        // Opened by (q2, c1<) -> c2 L q1: the head is one left of the c2 that
        // precedes S. Before the first cycle the head is on the last cell of P.
        Rz::U2x18 => {
            if opened {
                if tape.get(head + 1) != Some(&rz.sym("c2")) {
                    return Err("no c2 right of the head".into());
                }
                (head + 2, tape[head + 2..].to_vec())
            } else {
                (head + 1, tape[head + 1..].to_vec())
            }
        }
        // Opened by (q3, c) -> 1 R q1: the head is one right of the first c of S.
        Rz::U3x9 => {
            if opened {
                let mut s = tape[head - 1..].to_vec();
                s[0] = c;
                (head - 1, s)
            } else {
                (head, tape[head..].to_vec())
            }
        }
        // Opened by (q3, c) -> 1 R q1 as well, but here that c separates the
        // consumed part from S.
        Rz::U4x6 => (head, tape[head..].to_vec()),
    };
    // The consumed symbols are left as plain 1s by all three machines.
    let filler = [one];
    let r_end = match rz {
        Rz::U2x18 if opened => s_start - 1,
        _ => s_start,
    };
    if let Some(bad) = tape[enc.program_len..r_end.max(enc.program_len)]
        .iter()
        .find(|x| !filler.contains(x))
    {
        return Err(format!(
            "unexpected {} between the code and the word",
            rz.names()[*bad as usize]
        ));
    }
    // Parse S.
    if rz == Rz::U3x9 {
        match s.pop() {
            Some(x) if x == rz.sym("c>") => {}
            _ => return Err("word code does not end in c>".into()),
        }
    }
    let mut word = Vec::new();
    let mut i = 0;
    let lookup = |ones: usize| -> Result<u32, String> {
        len.iter()
            .position(|&l| l == ones)
            .map(|p| p as u32)
            .ok_or(format!("no symbol has code length {ones}"))
    };
    while i < s.len() {
        if rz == Rz::U3x9 {
            if s[i] != c {
                return Err(format!("expected c at offset {i} of the word code"));
            }
            i += 1;
        }
        let mut j = i;
        while j < s.len() && s[j] == one {
            j += 1;
        }
        word.push(lookup(j - i)?);
        i = j;
        match rz {
            Rz::U2x18 => {
                if s.get(i) != Some(&c) {
                    return Err(format!("expected c at offset {i} of the word code"));
                }
                i += 1;
            }
            Rz::U4x6 => {
                if i < s.len() {
                    if s[i] != c {
                        return Err(format!("expected c at offset {i} of the word code"));
                    }
                    i += 1;
                    if i == s.len() {
                        return Err("word code ends in c".into());
                    }
                }
            }
            Rz::U3x9 => {}
        }
    }
    Ok(word)
}

/// Run `rz` on the encoding of `(t, word)` and check it cycle by cycle against
/// the tag system: at every boundary the tape decodes to exactly the tag
/// system's current word, and the machine halts exactly when the tag system
/// reaches its halting symbol.
///
/// Stops with `halted: false` after `max_macro` productions, unless the tag
/// system is halted there, in which case the machine is run on to its halt. `fuel` bounds the
/// machine steps spent on any one production.
pub fn track(
    rz: Rz,
    t: &TwoTag,
    word: &[u32],
    max_macro: u64,
    fuel: u64,
) -> Result<Tracked, String> {
    let machine = rz.machine();
    let enc = rz.encode(t, word);
    let mut sim = Sim::new(&machine, rz.start_state(), &enc.cells, enc.head);
    let (bq, bs) = rz.boundary();
    sim.flag(bq, bs);
    let mut w: VecDeque<u32> = word.iter().copied().collect();
    let halt_symbol = t.symbols() - 1;
    let same = |seen: Vec<u32>, w: &VecDeque<u32>, k: u64| -> Result<(), String> {
        if seen.iter().eq(w.iter()) {
            Ok(())
        } else {
            Err(format!(
                "{}: after {k} productions the tape codes {seen:?}, tag system has {w:?}",
                rz.name()
            ))
        }
    };
    same(decode(rz, t, &enc, &sim, false)?, &w, 0)?;
    // U(3,9) opens its first cycle with the boundary transition, so its first
    // checkpoint restates the initial word; the other two start inside a cycle.
    let mut restate = rz == Rz::U3x9;
    let mut macro_steps = 0u64;
    loop {
        if macro_steps == max_macro && !restate && w.front() != Some(&halt_symbol) {
            return Ok(Tracked {
                macro_steps,
                steps: sim.steps,
                halted: false,
                uses: sim.uses.clone(),
            });
        }
        match sim.run(fuel) {
            Stop::Fuel => {
                return Err(format!(
                    "{}: out of fuel in production {macro_steps}",
                    rz.name()
                ))
            }
            Stop::Halted => {
                if w.front() != Some(&halt_symbol) {
                    return Err(format!(
                        "{}: halted after {macro_steps} productions, tag system has not",
                        rz.name()
                    ));
                }
                return Ok(Tracked {
                    macro_steps,
                    steps: sim.steps,
                    halted: true,
                    uses: sim.uses.clone(),
                });
            }
            Stop::Checkpoint => {
                // U(2,18) uses its boundary transition a second time: on the
                // right cell of the halting code `c1< c1<`, one step before it
                // halts on the left cell.
                if rz == Rz::U2x18 && sim.head - sim.origin < enc.program_len {
                    continue;
                }
                if restate {
                    restate = false;
                } else {
                    if w.len() < 2 || w.front() == Some(&halt_symbol) {
                        return Err(format!(
                            "{}: new cycle after {macro_steps} productions, tag system is halted",
                            rz.name()
                        ));
                    }
                    t.step(&mut w);
                    macro_steps += 1;
                }
                same(decode(rz, t, &enc, &sim, true)?, &w, macro_steps)?;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn instruction_counts() {
        assert_eq!(Rz::U2x18.machine().active_instruction_count(), 35);
        assert_eq!(Rz::U3x9.machine().active_instruction_count(), 26);
        assert_eq!(Rz::U4x6.machine().active_instruction_count(), 22);
    }

    /// Kudlek and Rogozhin's worked example: `a1 -> a2 a1 a3`, `a2 -> a3`,
    /// `a3 -> a1 a2` on `a3 a2 a1 a3 a2`. The paper gives the initial tape of
    /// `U(3,9)` for it in full.
    #[test]
    fn kudlek_rogozhin_example() {
        let t = TwoTag::new(vec![
            Some(vec![1, 0, 2]),
            Some(vec![2]),
            Some(vec![0, 1]),
            None,
        ])
        .unwrap();
        let word = [2u32, 1, 0, 2, 1];
        assert_eq!(Rz::U3x9.lengths(&t), [1, 9, 13, 19]);
        let enc = Rz::U3x9.encode(&t, &word);
        assert_eq!(
            show(Rz::U3x9, &enc.cells),
            "1> b^2 1 b^3 1^9 b^2 1 b 1 b^3 1^13 b 1 b^3 1^13 b^2 1 b^2 1^9 b c 1^13 c 1^9 c 1 c 1^13 c 1^9 c>"
        );
        for rz in [Rz::U3x9, Rz::U2x18] {
            let r = track(rz, &t, &word, 120, 50_000_000).unwrap();
            assert!(!r.halted && r.macro_steps == 120, "{}", rz.name());
        }
    }

    /// A system in the class `T2` that reaches its halting symbol.
    #[test]
    fn t2_system_halts_on_all_three() {
        // a1 -> a3 a3 a1 a2, a2 -> a3 a3 a4, a3 -> a3 a3, a4 halts.
        let t = TwoTag::new(vec![
            Some(vec![2, 2, 0, 1]),
            Some(vec![2, 2, 3]),
            Some(vec![2, 2]),
            None,
        ])
        .unwrap();
        let word = [0u32, 1, 1, 0];
        let mut w: VecDeque<u32> = word.iter().copied().collect();
        let crate::universal::tag::Outcome::Halted { steps } = t.run(&mut w, 1000) else {
            panic!("does not halt")
        };
        assert_eq!(w.front(), Some(&3));
        for rz in ALL {
            let r = track(rz, &t, &word, 1000, 50_000_000).unwrap();
            assert!(r.halted && r.macro_steps == steps, "{}", rz.name());
        }
    }
}
