//! The four bi-tag universal machines of Neary & Woods, "Four small universal
//! Turing machines", Fundamenta Informaticae 91 (2009) 105–126: transition
//! tables (Tables 4, 8, 12, 16) and tape encodings (Definition 3.1, Equations
//! (4) and (5), Tables 1–3).
//!
//! Tape symbols follow the paper with blank `c = 0`, `b = 1`, `δ = 2`,
//! `g = 3`, `d = 4`; states `u1, u2, …` are `A, B, …`.

use std::collections::VecDeque;

use super::bitag::{BiTag, Prod, Sym};
use super::sim::{Sim, Stop};
use crate::tm::Machine;

const C: u8 = 0;
const B: u8 = 1;
const DL: u8 = 2;
const G: u8 = 3;
const D: u8 = 4;

/// One of the four machines.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Nw {
    U5x5,
    U6x4,
    U9x3,
    U15x2,
}

pub const ALL: [Nw; 4] = [Nw::U5x5, Nw::U6x4, Nw::U9x3, Nw::U15x2];

/// An encoded bi-tag configuration: the cells, the head offset into them and
/// the length of the encoded system `⟨B⟩` at the left end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Encoded {
    pub cells: Vec<u8>,
    pub head: usize,
    pub program_len: usize,
}

fn rep(out: &mut Vec<u8>, word: &[u8], times: u64) {
    for _ in 0..times {
        out.extend_from_slice(word);
    }
}

impl Nw {
    pub fn name(self) -> &'static str {
        match self {
            Nw::U5x5 => "U(5,5)",
            Nw::U6x4 => "U(6,4)",
            Nw::U9x3 => "U(9,3)",
            Nw::U15x2 => "U(15,2)",
        }
    }

    /// The transition table in standard text format.
    pub fn text(self) -> &'static str {
        match self {
            Nw::U5x5 => "2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD",
            Nw::U6x4 => "2LA3LA0RB1LA_3RE3RB0RB3RA_2LC1LE2LE1LC_0RE3RD0RD1RB_1LC3RF2RE1LF_---3RE3RA1LD",
            Nw::U9x3 => "1RA0LB2RC_0LC0LB2LB_0LC1LD2RA_1LI1LD2LD_0RF---2LH_1LD1RF2RF_2LD1RG2RG_0RG0RI2RH_1LE0RH0RA",
            Nw::U15x2 => {
                "0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN"
            }
        }
    }

    pub fn machine(self) -> Machine {
        Machine::parse_standard(self.text()).expect("table literal parses")
    }

    /// The transition whose application ends a simulated production: the
    /// machine is then back in `u1` at the start of the next one (for
    /// `U(15,2)`, two steps before that).
    pub fn boundary(self) -> (u8, u8) {
        match self {
            Nw::U5x5 => (4, DL),
            Nw::U6x4 => (5, DL),
            Nw::U9x3 => (8, DL),
            Nw::U15x2 => (13, C),
        }
    }

    /// `⟨a_i⟩` for `i ≥ 1`.
    fn enc_a(self, i: u64, out: &mut Vec<u8>) {
        match self {
            Nw::U5x5 | Nw::U9x3 => rep(out, &[B], 4 * i - 1),
            Nw::U6x4 => rep(out, &[B], 8 * i - 5),
            Nw::U15x2 => rep(out, &[C, B], 8 * i - 5),
        }
    }

    /// `⟨a_k⟩` as printed in the middle of a three-symbol production. Only
    /// `U(6,4)` differs: it prints an index into a second copy of the
    /// `P(a)` productions, which then prints the usual `⟨a_k⟩`.
    fn enc_a_mid(self, k: u64, q: u64, h: u64, out: &mut Vec<u8>) {
        match self {
            Nw::U6x4 => rep(out, &[B], 8 * h * q + 8 * k - 3),
            _ => self.enc_a(k, out),
        }
    }

    /// `⟨e_j⟩` for `1 ≤ j ≤ h`, the halt symbol being `e_h`.
    fn enc_e(self, j: u64, q: u64, h: u64, out: &mut Vec<u8>) {
        let halt = j == h;
        match self {
            Nw::U5x5 if halt => {
                rep(out, &[B], 4 * h * q + 3);
                out.push(DL);
            }
            Nw::U5x5 | Nw::U9x3 => rep(out, &[B], 4 * j * q),
            Nw::U6x4 if halt => {
                rep(out, &[B], 8 * q * (h + 1) + 5);
                out.push(DL);
            }
            Nw::U6x4 => rep(out, &[B], 8 * j * q),
            Nw::U15x2 if halt => {
                rep(out, &[C, B], 8 * h * q + 3);
                out.extend_from_slice(&[B, B]);
            }
            Nw::U15x2 => rep(out, &[C, B], 8 * j * q),
        }
    }

    /// The separator `N` after each `⟨a⟩`.
    fn sep(self) -> &'static [u8] {
        match self {
            Nw::U15x2 => &[B, B],
            _ => &[DL],
        }
    }

    fn v(self) -> &'static [u8] {
        match self {
            Nw::U5x5 | Nw::U6x4 => &[DL],
            Nw::U9x3 => &[DL, C, C],
            Nw::U15x2 => &[C, B],
        }
    }

    /// `⟨P(a_i)⟩`.
    fn prod_a(self, i: u64, out: &mut Vec<u8>) {
        match self {
            Nw::U5x5 => {
                out.extend_from_slice(&[DL, DL]);
                rep(out, &[D], 16 * i - 6);
            }
            Nw::U6x4 => {
                rep(out, &[DL], 5);
                rep(out, &[G], 12 * i - 10);
                out.push(DL);
            }
            Nw::U9x3 => {
                out.extend_from_slice(&[DL, DL, C, C, DL]);
                rep(out, &[C], 8 * i);
            }
            Nw::U15x2 => {
                rep(out, &[C, B], 4);
                rep(out, &[C, C, C, B], 2);
                rep(out, &[C, C], 8 * i - 5);
            }
        }
    }

    /// `⟨P(e, a)⟩` for the value `p` (symbols 0-based), in a system with
    /// `|A| = q` and `|E| = h`.
    fn prod_e(self, p: Prod, q: u64, h: u64, out: &mut Vec<u8>) {
        let m = p.next_e() as u64 + 1;
        let halt = m == h;
        match (self, p) {
            (Nw::U5x5, Prod::One { k, .. }) => {
                out.extend_from_slice(&[DL, DL]);
                rep(out, &[D], if halt { 16 * h * q + 14 } else { 16 * m * q });
                out.push(DL);
                rep(out, &[D], 16 * (k as u64 + 1) - 6);
            }
            (Nw::U5x5, Prod::Two { v, k, .. }) => {
                out.push(DL);
                rep(out, &[D], if halt { 16 * h * q + 14 } else { 16 * m * q });
                out.push(DL);
                rep(out, &[D], 16 * (k as u64 + 1) - 2);
                out.push(DL);
                rep(out, &[D], 16 * (v as u64 + 1) - 6);
            }
            (Nw::U6x4, Prod::One { k, .. }) => {
                rep(out, &[DL], 4);
                rep(
                    out,
                    &[G],
                    if halt {
                        12 * q * (h + 1) + 8
                    } else {
                        12 * m * q
                    },
                );
                out.extend_from_slice(&[DL, DL]);
                rep(out, &[G], 12 * (k as u64 + 1) - 10);
                out.push(DL);
            }
            (Nw::U6x4, Prod::Two { v, k, .. }) => {
                rep(out, &[DL], 2);
                rep(
                    out,
                    &[G],
                    if halt {
                        12 * q * (h + 1) + 8
                    } else {
                        12 * m * q
                    },
                );
                out.extend_from_slice(&[DL, DL]);
                rep(out, &[G], 12 * h * q + 12 * (k as u64 + 1) - 4);
                out.extend_from_slice(&[DL, DL]);
                rep(out, &[G], 12 * (v as u64 + 1) - 10);
                out.push(DL);
            }
            (Nw::U9x3, Prod::One { k, .. }) => {
                out.extend_from_slice(&[DL, C, C, DL, DL]);
                rep(out, &[C], 8 * m * q + 2);
                out.push(DL);
                rep(out, &[C], 8 * (k as u64 + 1));
            }
            (Nw::U9x3, Prod::Two { v, k, .. }) => {
                out.extend_from_slice(&[DL, DL]);
                rep(out, &[C], 8 * m * q + 2);
                out.push(DL);
                rep(out, &[C], 8 * (k as u64 + 1));
                out.push(DL);
                rep(out, &[C], 8 * (v as u64 + 1));
            }
            (Nw::U15x2, Prod::One { k, .. }) => {
                if halt {
                    rep(out, &[C, B], 3);
                    rep(out, &[C, C, C, B], 2);
                    rep(out, &[C, C], 8 * h * q + 3);
                } else {
                    rep(out, &[C, B], 5);
                    rep(out, &[C, C], 8 * m * q);
                }
                rep(out, &[C, C, C, B], 2);
                rep(out, &[C, C], 8 * (k as u64 + 1) - 5);
            }
            (Nw::U15x2, Prod::Two { v, k, .. }) => {
                if halt {
                    rep(out, &[C, B], 1);
                    rep(out, &[C, C, C, B], 2);
                    rep(out, &[C, C], 8 * h * q + 3);
                } else {
                    rep(out, &[C, B], 3);
                    rep(out, &[C, C], 8 * m * q);
                }
                rep(out, &[C, C, C, B], 2);
                rep(out, &[C, C], 8 * (k as u64 + 1) - 5);
                rep(out, &[C, C, C, B], 2);
                rep(out, &[C, C], 8 * (v as u64 + 1) - 5);
            }
        }
    }

    /// `V²⟨P(a_q)⟩ V² … V²⟨P(a_1)⟩ V³`.
    fn a_block(self, q: u64, out: &mut Vec<u8>) {
        for i in (1..=q).rev() {
            rep(out, self.v(), 2);
            self.prod_a(i, out);
        }
        rep(out, self.v(), 3);
    }

    /// `⟨B⟩` (Equation (4)).
    pub fn program(self, b: &BiTag) -> Vec<u8> {
        let (q, h) = (b.a as u64, b.e as u64);
        let mut out = Vec::new();
        match self {
            Nw::U5x5 => out.extend_from_slice(&[C, D, DL]),
            Nw::U6x4 => {
                // Equation (5): H carries a second copy of the P(a) block.
                out.extend_from_slice(&[C, G, B]);
                self.a_block(q, &mut out);
            }
            Nw::U9x3 => out.extend_from_slice(&[B, C, C, B, C]),
            Nw::U15x2 => out.extend_from_slice(&[B, B, C, C, C, B]),
        }
        let mut first = true;
        for j in (0..b.e - 1).rev() {
            for i in (0..b.a).rev() {
                if !first {
                    out.extend_from_slice(self.v());
                }
                first = false;
                self.prod_e(b.prod(j, i), q, h, &mut out);
            }
        }
        self.a_block(q, &mut out);
        out
    }

    /// The dataword. `mid[n]` says that word symbol `n` was printed as the
    /// middle symbol of a three-symbol production and has not been read since.
    fn dataword(self, b: &BiTag, word: &[Sym], mid: &[bool], out: &mut Vec<u8>) {
        let (q, h) = (b.a as u64, b.e as u64);
        for (n, s) in word.iter().enumerate() {
            match *s {
                Sym::A(i) => {
                    if mid[n] {
                        self.enc_a_mid(i as u64 + 1, q, h, out);
                    } else {
                        self.enc_a(i as u64 + 1, out);
                    }
                    out.extend_from_slice(self.sep());
                }
                Sym::E(j) => self.enc_e(j as u64 + 1, q, h, out),
            }
        }
        if self == Nw::U6x4 {
            out.push(B);
        }
    }

    /// The initial tape for `b` on `word` (Definition 3.1 with `S*` empty).
    pub fn encode(self, b: &BiTag, word: &[Sym]) -> Encoded {
        let mut cells = self.program(b);
        let program_len = cells.len();
        if self == Nw::U15x2 {
            cells.extend_from_slice(&[B, C]);
        }
        let head = if self == Nw::U15x2 {
            cells.len() - 1
        } else {
            cells.len()
        };
        self.dataword(b, word, &vec![false; word.len()], &mut cells);
        Encoded {
            cells,
            head,
            program_len,
        }
    }
}

/// Result of driving a machine against a bi-tag system.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tracked {
    /// Bi-tag steps simulated and checked.
    pub macro_steps: u64,
    /// Machine steps taken.
    pub steps: u64,
    pub halted: bool,
    /// Uses of each table entry.
    pub uses: Vec<u64>,
}

/// Drive `nw` on the encoding of `(b, word)` for at most `max_macro` bi-tag
/// steps and `fuel` machine steps. After each simulated production the tape
/// must be exactly: the unchanged `⟨B⟩`, garbage cells, then the encoding of
/// the bi-tag system's next word, with the head on its first cell. The machine
/// must halt exactly when the halt symbol reaches the front of the word.
pub fn track(
    nw: Nw,
    b: &BiTag,
    word: &[Sym],
    max_macro: u64,
    fuel: u64,
) -> Result<Tracked, String> {
    if !b.is_config(word) {
        return Err("not a bi-tag configuration".into());
    }
    let enc = nw.encode(b, word);
    let program = enc.cells[..enc.program_len].to_vec();
    let machine = nw.machine();
    let mut sim = Sim::new(&machine, 0, &enc.cells, enc.head);
    let (bs, by) = nw.boundary();
    sim.flag(bs, by);
    let mut w: VecDeque<Sym> = word.iter().copied().collect();
    let mut mid: VecDeque<bool> = word.iter().map(|_| false).collect();
    let mut macro_steps = 0u64;
    let fail = |sim: &Sim, what: &str, n: u64| -> String {
        format!(
            "{}: {what} after {n} bi-tag steps, {} machine steps",
            nw.name(),
            sim.steps
        )
    };
    loop {
        let halting = b.is_halted(&w);
        if !halting && macro_steps >= max_macro {
            break;
        }
        let left = fuel.saturating_sub(sim.steps);
        match sim.run(left) {
            Stop::Fuel => {
                return if left == 0 || sim.steps >= fuel {
                    Ok(Tracked {
                        macro_steps,
                        steps: sim.steps,
                        halted: false,
                        uses: sim.uses.clone(),
                    })
                } else {
                    Err(fail(&sim, "stalled", macro_steps))
                };
            }
            Stop::Halted => {
                return if halting {
                    Ok(Tracked {
                        macro_steps,
                        steps: sim.steps,
                        halted: true,
                        uses: sim.uses.clone(),
                    })
                } else {
                    Err(fail(
                        &sim,
                        "machine halted but the bi-tag system has not",
                        macro_steps,
                    ))
                };
            }
            Stop::Checkpoint => {}
        }
        if halting {
            return Err(fail(
                &sim,
                "machine went on past the halt symbol",
                macro_steps,
            ));
        }
        // Advance the bi-tag system by the production just simulated.
        let was_e = matches!(w.front(), Some(Sym::E(_)));
        let before = w.len();
        b.step(&mut w)
            .ok_or_else(|| fail(&sim, "bi-tag system stuck", macro_steps))?;
        mid.pop_front();
        if was_e {
            mid.pop_front();
            let three = w.len() == before + 1;
            if three {
                mid.extend([false, true, false]);
            } else {
                mid.extend([false, false]);
            }
        } else {
            mid.push_back(false);
        }
        macro_steps += 1;
        if nw == Nw::U15x2 {
            // The boundary transition leaves two more steps to reach `u1`.
            if sim.run(2) != Stop::Fuel {
                return Err(fail(
                    &sim,
                    "unexpected stop in the boundary steps",
                    macro_steps,
                ));
            }
        }
        if sim.state != 0 {
            return Err(fail(
                &sim,
                "not in the start state at a boundary",
                macro_steps,
            ));
        }
        // Compare the tape with the expected configuration.
        let base = sim.origin;
        if sim.tape[base..base + program.len()] != program[..] {
            return Err(fail(&sim, "encoded system not restored", macro_steps));
        }
        let data_start = if nw == Nw::U15x2 {
            sim.head + 1
        } else {
            sim.head
        };
        let garbage = &sim.tape[base + program.len()..data_start];
        let garbage_ok = match nw {
            Nw::U5x5 => garbage.iter().all(|&c| c == D) && garbage.len() % 2 == 0,
            Nw::U6x4 => garbage.iter().all(|&c| c == G) && garbage.len() % 2 == 0,
            Nw::U9x3 => garbage.iter().all(|&c| c == C) && garbage.len() % 2 == 0,
            Nw::U15x2 => {
                let n = garbage.len();
                n >= 2
                    && n % 4 == 2
                    && garbage[..n - 2].iter().all(|&c| c == C)
                    && garbage[n - 2..] == [B, C]
            }
        };
        if !garbage_ok {
            return Err(fail(
                &sim,
                "unexpected cells between the system and the dataword",
                macro_steps,
            ));
        }
        let mut want = Vec::new();
        let mid_now: Vec<bool> = mid.iter().copied().collect();
        nw.dataword(b, w.make_contiguous(), &mid_now, &mut want);
        let (_, hi) = sim.span();
        if sim.tape[data_start..hi.max(data_start)] != want[..] {
            return Err(fail(
                &sim,
                "dataword differs from the bi-tag word",
                macro_steps,
            ));
        }
        if sim.tape[..base].iter().any(|&c| c != 0) {
            return Err(fail(
                &sim,
                "cells written left of the encoded system",
                macro_steps,
            ));
        }
    }
    Ok(Tracked {
        macro_steps,
        steps: sim.steps,
        halted: false,
        uses: sim.uses.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example() -> BiTag {
        BiTag::new(
            2,
            3,
            vec![
                Prod::One { k: 1, m: 0 },
                Prod::One { k: 1, m: 2 },
                Prod::One { k: 0, m: 0 },
                Prod::One { k: 1, m: 2 },
            ],
        )
        .unwrap()
    }

    #[test]
    fn tables_have_the_published_instruction_counts() {
        for (nw, states, symbols, instructions) in [
            (Nw::U5x5, 5, 5, 22),
            (Nw::U6x4, 6, 4, 23),
            (Nw::U9x3, 9, 3, 26),
            (Nw::U15x2, 15, 2, 29),
        ] {
            let m = nw.machine();
            assert_eq!((m.states, m.symbols), (states, symbols));
            assert_eq!(m.active_instruction_count(), instructions);
        }
    }

    /// `lean/Universality/M5N5.lean` checks in the kernel that `U(5,5)` halts
    /// after exactly this many steps on the same system and word, from the
    /// tape of its own encoder. Here the count comes from this file's encoder
    /// and simulator, so the two sides agree on the table, on the code and on
    /// what a step is, the halting step included.
    #[test]
    fn u5x5_steps_match_the_lean_example() {
        let tiny = BiTag::new(1, 2, vec![Prod::One { k: 0, m: 1 }]).unwrap();
        let word = [Sym::A(0), Sym::E(0), Sym::A(0)];
        let t = track(Nw::U5x5, &tiny, &word, 1_000, 50_000_000).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!((t.halted, t.macro_steps, t.steps), (true, 4, 5_118));
    }

    #[test]
    fn paper_example_on_all_four() {
        let b = example();
        let word = [Sym::A(1), Sym::E(0), Sym::A(0)];
        for nw in ALL {
            let t = track(nw, &b, &word, 1_000, 50_000_000).unwrap_or_else(|e| panic!("{e}"));
            assert!(t.halted, "{}", nw.name());
            assert_eq!(t.macro_steps, 7, "{}", nw.name());
        }
    }
}
