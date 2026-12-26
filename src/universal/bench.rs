//! Batteries that drive the universal machines end to end.

use std::collections::VecDeque;

use super::bitag::{BiTag, Outcome, Prod, Sym};
use super::clockwise::{bitag_word, check_chain, Clockwise, TmConfig};
use super::neary_woods::{track, Nw, Tracked};
use super::rogozhin::Rz;
use super::tag::TwoTag;
use super::tag_to_bitag::{bitag_system, bitag_word as tag_bitag_word};
use crate::tm::{Action, Dir, Machine};

/// Deterministic generator (xorshift64*), so batteries are reproducible.
pub struct Rng(pub u64);

impl Rng {
    #[allow(clippy::should_implement_trait)]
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
        let m = if rng.below(halt_one_in) == 0 {
            e - 1
        } else {
            rng.below(e as u64 - 1) as u32
        };
        let k = rng.below(a as u64) as u32;
        prods.push(if rng.below(3) == 0 {
            Prod::Two {
                v: rng.below(a as u64) as u32,
                k,
                m,
            }
        } else {
            Prod::One { k, m }
        });
    }
    let b = BiTag::new(a, e, prods).expect("in range by construction");
    let len = 2 + rng.below(4) as usize;
    let mut word: Vec<Sym> = (0..len)
        .map(|_| Sym::A(rng.below(a as u64) as u32))
        .collect();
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
pub fn bitag_battery(
    nw: Nw,
    seed: u64,
    cases: u64,
    max_macro: u64,
    fuel: u64,
) -> Result<Summary, String> {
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
                    return Err(format!(
                        "case {case}: bi-tag system halts after {steps}, machine reported {t:?}"
                    ));
                }
            }
            Outcome::Fuel => {
                if t.halted {
                    return Err(format!(
                        "case {case}: machine halted on a running bi-tag system"
                    ));
                }
            }
            Outcome::Stuck { .. } => {
                return Err(format!(
                    "case {case}: generated word is not a configuration"
                ))
            }
        }
        sum.add(&t);
    }
    Ok(sum)
}

/// A random 2-tag system in the form the 2-tag machines take (one halting
/// symbol, numbered last; no empty production) and a start word. With `t2`
/// set it is in Rogozhin's class `T2`, which `U(4,6)` needs: productions
/// `a_n a_n beta`, and `a_n -> a_n a_n`.
pub fn random_tag(
    rng: &mut Rng,
    max_symbols: u32,
    halt_one_in: u64,
    t2: bool,
) -> (TwoTag, Vec<u32>) {
    let n = if t2 {
        2 + rng.below(max_symbols as u64 - 1) as u32
    } else {
        1 + rng.below(max_symbols as u64) as u32
    };
    let pick = |rng: &mut Rng| {
        if rng.below(halt_one_in) == 0 {
            n
        } else {
            rng.below(n as u64) as u32
        }
    };
    let mut prods = Vec::new();
    for i in 0..n {
        let mut w = if t2 { vec![n - 1, n - 1] } else { Vec::new() };
        if !(t2 && i == n - 1) {
            for _ in 0..1 + rng.below(if t2 { 2 } else { 3 }) {
                w.push(pick(rng));
            }
        }
        prods.push(Some(w));
    }
    prods.push(None);
    let len = 2 + rng.below(5) as usize;
    let word = (0..len).map(|_| rng.below(n as u64) as u32).collect();
    (TwoTag::new(prods).expect("in range by construction"), word)
}

/// A random 2-tag system for the translation to bi-tag systems
/// ([`super::tag_to_bitag`]): one halting symbol, numbered last, and
/// productions of zero to four symbols, with a start word of two to six.
pub fn random_short_tag(rng: &mut Rng, max_symbols: u32, halt_one_in: u64) -> (TwoTag, Vec<u32>) {
    let n = 1 + rng.below(max_symbols as u64) as u32;
    let mut prods = Vec::new();
    for _ in 0..n {
        let len = rng.below(5);
        let w = (0..len)
            .map(|_| {
                if rng.below(halt_one_in) == 0 {
                    n
                } else {
                    rng.below(n as u64) as u32
                }
            })
            .collect();
        prods.push(Some(w));
    }
    prods.push(None);
    let len = 2 + rng.below(5) as usize;
    let word = (0..len).map(|_| rng.below(n as u64) as u32).collect();
    (TwoTag::new(prods).expect("in range by construction"), word)
}

/// Drive `rz` on `cases` random 2-tag systems, each for at most `max_macro`
/// productions. A system whose word drops below two symbols within that many
/// productions is drawn again: the machines are specified on runs that halt
/// only at the halting symbol, which is the Lean side's `TwoTag.Normal`.
/// Two-symbol words are kept.
pub fn tag_battery(
    rz: Rz,
    seed: u64,
    cases: u64,
    max_macro: u64,
    fuel: u64,
) -> Result<Summary, String> {
    let mut rng = Rng(seed);
    let mut sum = Summary::default();
    let mut case = 0;
    while case < cases {
        let (t, word) = random_tag(&mut rng, 5, 5, rz == Rz::U4x6);
        let mut w: VecDeque<u32> = word.iter().copied().collect();
        let mut expect = None;
        let mut short = w.len() < 2;
        for k in 0..max_macro {
            if !t.step(&mut w) {
                expect = Some(k);
                break;
            }
            short |= w.len() < 2;
        }
        if expect.is_none() && t.is_halted(&w) {
            expect = Some(max_macro);
        }
        if short {
            continue;
        }
        let r = super::rogozhin::track(rz, &t, &word, max_macro, fuel)
            .map_err(|e| format!("case {case}: {e}; productions {:?}, word {word:?}", t.prods))?;
        match expect {
            Some(steps) if !(r.halted && r.macro_steps == steps) => {
                return Err(format!(
                    "case {case}: tag system halts after {steps}, machine reported {r:?}"
                ));
            }
            None if r.halted => {
                return Err(format!(
                    "case {case}: machine halted on a running tag system"
                ))
            }
            _ => {}
        }
        sum.add(&r);
        case += 1;
    }
    Ok(sum)
}

/// Drive `nw` on `cases` random 2-tag systems translated to bi-tag systems by
/// [`super::tag_to_bitag`], the route of the Lean reduction, each for at most
/// `max_macro` bi-tag productions. A tag run that gets shorter than two
/// symbols is outside the class the translation is specified on and is drawn
/// again.
pub fn translated_battery(
    nw: Nw,
    seed: u64,
    cases: u64,
    max_macro: u64,
    fuel: u64,
) -> Result<Summary, String> {
    let mut rng = Rng(seed);
    let mut sum = Summary::default();
    let mut case = 0;
    while case < cases {
        let (t, word) = random_short_tag(&mut rng, 2, 5);
        // A tag production takes two turns of a bi-tag word of at least three
        // symbols, so this covers every production the machine will simulate.
        let mut tw: VecDeque<u32> = word.iter().copied().collect();
        let mut short = false;
        for _ in 0..max_macro / 6 + 1 {
            if !t.step(&mut tw) {
                break;
            }
            short |= tw.len() < 2;
        }
        if short {
            continue;
        }
        let b = bitag_system(&t);
        let start = tag_bitag_word(&word);
        let mut w: VecDeque<Sym> = start.iter().copied().collect();
        let expect = b.run(&mut w, max_macro);
        let r = track(nw, &b, &start, max_macro, fuel)
            .map_err(|e| format!("case {case}: {e}; productions {:?}, word {word:?}", t.prods))?;
        match expect {
            Outcome::Halted { steps } => {
                if !(r.halted && r.macro_steps == steps) {
                    return Err(format!(
                        "case {case}: bi-tag system halts after {steps}, machine reported {r:?}"
                    ));
                }
            }
            Outcome::Fuel => {
                if r.halted || r.macro_steps < max_macro {
                    return Err(format!(
                        "case {case}: machine reported {r:?} on a running bi-tag system"
                    ));
                }
            }
            Outcome::Stuck { .. } => {
                return Err(format!(
                    "case {case}: translated word is not a configuration"
                ))
            }
        }
        sum.add(&r);
        case += 1;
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
                dir: if (r >> 16) & 1 == 0 {
                    Dir::Left
                } else {
                    Dir::Right
                },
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
        return Err(format!(
            "{}: source halted = {}, machine halted = {}",
            nw.name(),
            rep.tm_halted,
            t.halted
        ));
    }
    Ok(EndToEnd {
        tm_steps: rep.tm_steps,
        tm_halted: rep.tm_halted,
        tracked: t,
    })
}

/// The standard halting sources: busy beavers already used by the crate's
/// tests, on a blank tape.
pub fn busy_beavers() -> Vec<(&'static str, Source)> {
    [
        ("BB(1)", "1RZ1RZ"),
        ("BB(2)", "1RB1LB_1LA1RZ"),
        ("BB(3)", "1RB1RZ_1LB0RC_1LC1LA"),
        ("BB(4)", "1RB1LB_1LA0LC_1RZ1LD_1RD0RA"),
    ]
    .into_iter()
    .map(|(name, text)| {
        (
            name,
            Source {
                machine: Machine::parse_standard(text).unwrap(),
                start: TmConfig::new(0, &[], 0),
            },
        )
    })
    .collect()
}

/// A random source: machine, start state and a short input with the head
/// anywhere on it.
pub fn random_source(rng: &mut Rng, max_states: u8) -> Source {
    let machine = random_tm(rng, max_states);
    let len = rng.below(5) as usize;
    let cells: Vec<u8> = (0..len).map(|_| (rng.next() & 1) as u8).collect();
    let head = if len == 0 {
        0
    } else {
        rng.below(len as u64) as usize
    };
    let state = rng.below(machine.states as u64) as u8;
    Source {
        machine,
        start: TmConfig::new(state, &cells, head),
    }
}

#[cfg(test)]
mod tests {
    use super::super::neary_woods::ALL;
    use super::*;

    #[test]
    fn random_bitag_systems_on_all_four() {
        for nw in ALL {
            let sum = bitag_battery(nw, 0xC0FFEE, 60, 40, 200_000_000)
                .unwrap_or_else(|e| panic!("{}: {e}", nw.name()));
            assert!(
                sum.halting >= 10 && sum.halting <= 50,
                "{}: {} halting",
                nw.name(),
                sum.halting
            );
        }
    }

    #[test]
    fn random_tag_systems_on_all_three() {
        for rz in super::super::rogozhin::ALL {
            let sum = tag_battery(rz, 0xBEEF, 60, 40, 200_000_000)
                .unwrap_or_else(|e| panic!("{}: {e}", rz.name()));
            assert!(
                sum.halting >= 10 && sum.halting <= 50,
                "{}: {} halting",
                rz.name(),
                sum.halting
            );
        }
    }

    /// Outside `TwoTag.Normal`: `a1 a1` with `a1 -> a2` leaves the halting
    /// symbol alone on the word. `U(2,18)` still halts; `U(3,9)` never finishes
    /// the production. Of 400 random systems (seed 0xBEEF, 30 productions),
    /// the 22 that reach a one-symbol word were the only ones `U(3,9)` failed.
    #[test]
    fn one_symbol_word_is_outside_the_class() {
        use super::super::rogozhin::track as rtrack;
        let t = TwoTag::new(vec![Some(vec![1]), None]).unwrap();
        let r = rtrack(Rz::U2x18, &t, &[0, 0], 10, 10_000_000).unwrap();
        assert!(r.halted && r.macro_steps == 1);
        assert!(rtrack(Rz::U3x9, &t, &[0, 0], 10, 10_000_000)
            .unwrap_err()
            .contains("out of fuel"));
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

    /// The four machines on 2-tag systems translated to bi-tag systems the
    /// way the Lean reduction does it (`lean/Utmost/TagToBiTag.lean`).
    #[test]
    fn translated_tag_systems_on_all_four() {
        for nw in ALL {
            let sum = translated_battery(nw, 0x2B17A6, 16, 150, 400_000_000)
                .unwrap_or_else(|e| panic!("{}: {e}", nw.name()));
            assert!(
                sum.halting >= 4 && sum.halting <= 12,
                "{}: {} halting",
                nw.name(),
                sum.halting
            );
            assert!(
                sum.macro_steps > 1_000,
                "{}: {} productions",
                nw.name(),
                sum.macro_steps
            );
        }
    }

    /// The edge of `BiTag.Normal` that every machine handles: words of three
    /// symbols with the control symbol in each position, and start words that
    /// already hold the halt symbol.
    #[test]
    fn three_symbol_words_and_halt_symbol_in_the_start_word() {
        let b = BiTag::new(
            2,
            3,
            vec![
                Prod::One { k: 1, m: 0 },
                Prod::Two { v: 0, k: 1, m: 2 },
                Prod::One { k: 0, m: 0 },
                Prod::One { k: 1, m: 2 },
            ],
        )
        .unwrap();
        let (a0, a1) = (Sym::A(0), Sym::A(1));
        for word in [
            [Sym::E(0), a0, a1],
            [a0, Sym::E(0), a1],
            [a0, a1, Sym::E(0)],
            [Sym::E(1), a1, a1],
            [Sym::E(2), a0, a1],
            [a1, Sym::E(2), a0],
            [a1, a0, Sym::E(2)],
        ] {
            let mut w: VecDeque<Sym> = word.iter().copied().collect();
            let Outcome::Halted { steps } = b.run(&mut w, 100) else {
                panic!("{word:?} does not halt")
            };
            for nw in ALL {
                let t = track(nw, &b, &word, 100, 10_000_000).unwrap_or_else(|e| panic!("{e}"));
                assert!(
                    t.halted && t.macro_steps == steps,
                    "{} on {word:?}",
                    nw.name()
                );
            }
        }
    }

    /// Outside `BiTag.Normal`: a system whose only control symbol is the halt
    /// symbol. The bi-tag system halts as soon as that symbol is at the front,
    /// and none of the four machines does: with no `P(e, a)` in the encoded
    /// system the count that ends at its left edge is off. Three of them carry
    /// on as if a production had been read; `U(15,2)` never returns.
    #[test]
    fn halt_symbol_alone_is_outside_the_class() {
        let b = BiTag::new(2, 1, vec![]).unwrap();
        let word = [Sym::A(1), Sym::E(0), Sym::A(0)];
        let mut w: VecDeque<Sym> = word.iter().copied().collect();
        assert_eq!(b.run(&mut w, 10), Outcome::Halted { steps: 1 });
        for nw in ALL {
            match track(nw, &b, &word, 10, 5_000_000) {
                Ok(t) => assert!(
                    nw == Nw::U15x2 && !t.halted && t.macro_steps == 1,
                    "{}: {t:?}",
                    nw.name()
                ),
                Err(e) => assert!(
                    nw != Nw::U15x2 && e.contains("went on past the halt symbol"),
                    "{e}"
                ),
            }
        }
    }

    #[test]
    fn busy_beavers_end_to_end_small() {
        for nw in ALL {
            for (name, src) in busy_beavers().into_iter().take(2) {
                let r = end_to_end(nw, &src, 1_000, 2_000_000_000)
                    .unwrap_or_else(|e| panic!("{name}: {e}"));
                assert!(r.tm_halted && r.tracked.halted, "{} {name}", nw.name());
            }
        }
    }
}
