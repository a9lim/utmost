//! Batteries that drive the universal machines end to end.

use std::collections::VecDeque;

use super::bitag::{BiTag, Outcome, Prod, Sym};
use super::clockwise::{bitag_word, check_chain, Clockwise, TmConfig};
use super::neary_woods::{track, Nw, Tracked};
use crate::tm::{Action, Dir, Machine};

/// Deterministic generator (xorshift64*), so batteries are reproducible.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// A random bi-tag system and configuration. Roughly one production in
/// `halt_one_in` prints the halt symbol. The word has at least three symbols:
/// `U(9,3)` runs off to the right on a word that is only a pair `e a`, since
/// it finds the end of the pair by the first cell of the symbol behind it.
/// Words that come from a Turing machine have at least four symbols and
/// never shrink.
pub fn random_bitag(rng: &mut Rng, max_a: u32, max_e: u32, halt_one_in: u64) -> (BiTag, Vec<Sym>) {
    let a = 1 + rng.below(max_a as u64) as u32;
    let e = 2 + rng.below(max_e as u64 - 1) as u32;
    let mut prods = Vec::new();
    for _ in 0..(e - 1) * a {
        let m = if rng.below(halt_one_in) == 0 { e - 1 } else { rng.below(e as u64 - 1) as u32 };
        let k = rng.below(a as u64) as u32;
        prods.push(if rng.below(3) == 0 {
            Prod::Two { v: rng.below(a as u64) as u32, k, m }
        } else {
            Prod::One { k, m }
        });
    }
    let b = BiTag::new(a, e, prods).expect("in range by construction");
    let len = 2 + rng.below(4) as usize;
    let mut word: Vec<Sym> = (0..len).map(|_| Sym::A(rng.below(a as u64) as u32)).collect();
    let at = rng.below(len as u64 + 1) as usize;
    word.insert(at, Sym::E(rng.below(e as u64 - 1) as u32));
    (b, word)
}

/// Totals over a battery.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Summary {
    pub cases: u64,
    pub halting: u64,
    pub macro_steps: u64,
    pub steps: u64,
    /// Uses of each table entry, summed over the battery.
    pub uses: Vec<u64>,
}

impl Summary {
    fn add(&mut self, t: &Tracked) {
        self.cases += 1;
        self.halting += t.halted as u64;
        self.macro_steps += t.macro_steps;
        self.steps += t.steps;
        if self.uses.is_empty() {
            self.uses = t.uses.clone();
        } else {
            for (u, v) in self.uses.iter_mut().zip(&t.uses) {
                *u += v;
            }
        }
    }
}

/// Drive `nw` on `cases` random bi-tag systems, each for at most `max_macro`
/// productions. The bi-tag system is run first on its own, so that a machine
/// that stops tracking is reported rather than taken for a halt.
pub fn bitag_battery(nw: Nw, seed: u64, cases: u64, max_macro: u64, fuel: u64) -> Result<Summary, String> {
    let mut rng = Rng(seed);
    let mut sum = Summary::default();
    for case in 0..cases {
        let (b, word) = random_bitag(&mut rng, 4, 4, 6);
        let mut w: VecDeque<Sym> = word.iter().copied().collect();
        let expect = b.run(&mut w, max_macro);
        let t = track(nw, &b, &word, max_macro, fuel).map_err(|e| format!("case {case}: {e}"))?;
        match expect {
            Outcome::Halted { steps } => {
                if !(t.halted && t.macro_steps == steps) {
                    return Err(format!("case {case}: bi-tag system halts after {steps}, machine reported {t:?}"));
                }
            }
            Outcome::Fuel => {
                if t.halted {
                    return Err(format!("case {case}: machine halted on a running bi-tag system"));
                }
            }
            Outcome::Stuck { .. } => return Err(format!("case {case}: generated word is not a configuration")),
        }
        sum.add(&t);
    }
    Ok(sum)
}

/// A random binary machine with at most `max_states` states.
pub fn random_tm(rng: &mut Rng, max_states: u8) -> Machine {
    let states = 1 + rng.below(max_states as u64) as u8;
    let mut table = Vec::new();
    for _ in 0..states * 2 {
        let r = rng.next();
        table.push(if r % 7 == 0 {
            Action::Halt
        } else {
            Action::Step {
                write: ((r >> 8) & 1) as u8,
                dir: if (r >> 16) & 1 == 0 { Dir::Left } else { Dir::Right },
                next: ((r >> 24) % states as u64) as u8,
            }
        });
    }
    Machine::new(states, 2, table).expect("in range by construction")
}

/// One end-to-end case: a binary machine and start configuration.
#[derive(Debug, Clone)]
pub struct Source {
    pub machine: Machine,
    pub start: TmConfig,
}

/// Outcome of one end-to-end run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EndToEnd {
    /// Source steps covered (all of them if the source halted).
    pub tm_steps: u64,
    pub tm_halted: bool,
    pub tracked: Tracked,
}

/// Run a source machine for at most `max_tm_steps` steps through the whole
/// chain: binary machine → clockwise machine → bi-tag system → `nw`. The
/// first three levels are checked against each other configuration by
/// configuration; the universal machine is then driven for exactly the
/// bi-tag steps those source steps take, its tape compared with the bi-tag
/// word after every production, and it must halt exactly if the source did.
pub fn end_to_end(nw: Nw, src: &Source, max_tm_steps: u64, fuel: u64) -> Result<EndToEnd, String> {
    let rep = check_chain(&src.machine, &src.start, max_tm_steps)?;
    let cw = Clockwise::from_tm(&src.machine, src.start.state);
    let b = cw.to_bitag();
    let word: Vec<Sym> = bitag_word(&cw.encode(&src.start)).into_iter().collect();
    let t = track(nw, &b, &word, rep.bitag_steps, fuel)?;
    if t.macro_steps < rep.bitag_steps && !t.halted {
        return Err(format!(
            "{}: out of fuel after {} of {} bi-tag steps ({} machine steps)",
            nw.name(),
            t.macro_steps,
            rep.bitag_steps,
            t.steps
        ));
    }
    if t.halted != rep.tm_halted {
        return Err(format!("{}: source halted = {}, machine halted = {}", nw.name(), rep.tm_halted, t.halted));
    }
    Ok(EndToEnd { tm_steps: rep.tm_steps, tm_halted: rep.tm_halted, tracked: t })
}

/// The standard halting sources: busy beavers already used by the crate's
/// tests, on a blank tape.
pub fn busy_beavers() -> Vec<(&'static str, Source)> {
    [("BB(1)", "1RZ1RZ"), ("BB(2)", "1RB1LB_1LA1RZ"), ("BB(3)", "1RB1RZ_1LB0RC_1LC1LA"), ("BB(4)", "1RB1LB_1LA0LC_1RZ1LD_1RD0RA")]
        .into_iter()
        .map(|(name, text)| {
            (name, Source { machine: Machine::parse_standard(text).unwrap(), start: TmConfig::new(0, &[], 0) })
        })
        .collect()
}

/// A random source: machine, start state and a short input with the head
/// anywhere on it.
pub fn random_source(rng: &mut Rng, max_states: u8) -> Source {
    let machine = random_tm(rng, max_states);
    let len = rng.below(5) as usize;
    let cells: Vec<u8> = (0..len).map(|_| (rng.next() & 1) as u8).collect();
    let head = if len == 0 { 0 } else { rng.below(len as u64) as usize };
    let state = rng.below(machine.states as u64) as u8;
    Source { machine, start: TmConfig::new(state, &cells, head) }
}

#[cfg(test)]
mod tests {
    use super::super::neary_woods::ALL;
    use super::*;

    #[test]
    fn random_bitag_systems_on_all_four() {
        for nw in ALL {
            let sum = bitag_battery(nw, 0xC0FFEE, 60, 40, 200_000_000).unwrap_or_else(|e| panic!("{}: {e}", nw.name()));
            assert!(sum.halting >= 10 && sum.halting <= 50, "{}: {} halting", nw.name(), sum.halting);
        }
    }

    #[test]
    fn two_symbol_words() {
        let b = BiTag::new(1, 2, vec![Prod::Two { v: 0, k: 0, m: 1 }]).unwrap();
        let word = [Sym::E(0), Sym::A(0)];
        for nw in [Nw::U5x5, Nw::U6x4, Nw::U15x2] {
            let t = track(nw, &b, &word, 10, 10_000_000).unwrap();
            assert!(t.halted && t.macro_steps == 3, "{}", nw.name());
        }
        // U(9,3) never finishes reading the pair.
        let t = track(Nw::U9x3, &b, &word, 10, 10_000_000).unwrap();
        assert!(!t.halted && t.macro_steps == 0);
    }

    #[test]
    fn busy_beavers_end_to_end_small() {
        for nw in ALL {
            for (name, src) in busy_beavers().into_iter().take(2) {
                let r = end_to_end(nw, &src, 1_000, 2_000_000_000).unwrap_or_else(|e| panic!("{name}: {e}"));
                assert!(r.tm_halted && r.tracked.halted, "{} {name}", nw.name());
            }
        }
    }
}
