//! From 2-tag systems to bi-tag systems: the executable copy of the Lean
//! translation `TagToBiTag.biTagSystem` (`lean/Utmost/TagToBiTag.lean`),
//! which is the route the kernel-checked reduction from Turing machines takes.
//! [`super::clockwise`] is Neary and Woods's own route and is not this one.
//!
//! A bi-tag system is a machine with a queue: its control symbol takes the
//! data symbol at the front and puts one or two at the back. Two such steps
//! do one 2-tag step when the production has at most four symbols. A short
//! production is filled out with a junk data symbol that later readings skip.
//!
//! For a 2-tag system over `0 .. k-1`: data symbols `0 .. k-1` are the tag
//! symbols and `k` is the junk; control symbol `0` reads the first symbol of
//! the tag word, `x + 1` drops the second after `x` was read, and `k + 1` is
//! the halt symbol.

use super::bitag::{BiTag, Prod, Sym};
use super::tag::TwoTag;

/// The first two symbols of `p`, or junk if `p` is empty, then `m`.
fn print(p: &[u32], junk: u32, m: u32) -> Prod {
    match *p {
        [] => Prod::One { k: junk, m },
        [c] => Prod::One { k: c, m },
        [c, d, ..] => Prod::Two { v: c, k: d, m },
    }
}

/// The bi-tag system of `t`. It simulates `t` on runs that never get shorter
/// than two symbols, provided no production of `t` has more than four.
pub fn bitag_system(t: &TwoTag) -> BiTag {
    let k = t.symbols();
    let (junk, read, halt) = (k, 0, k + 1);
    let mut prods = Vec::with_capacity(((k + 1) * (k + 1)) as usize);
    for x in 0..k {
        prods.push(match &t.prods[x as usize] {
            None => Prod::One { k: x, m: halt },
            Some(p) => print(p, junk, x + 1),
        });
    }
    prods.push(Prod::One { k: junk, m: read });
    for x in 0..k {
        let p: &[u32] = t.prods[x as usize].as_deref().unwrap_or(&[]);
        let rest = print(p.get(2..).unwrap_or(&[]), junk, read);
        for _ in 0..k {
            prods.push(rest);
        }
        prods.push(Prod::One { k: junk, m: x + 1 });
    }
    BiTag::new(k + 1, k + 2, prods).expect("in range by construction")
}

/// The bi-tag start word of a tag word: the reading control symbol, then the
/// word.
pub fn bitag_word(word: &[u32]) -> Vec<Sym> {
    std::iter::once(Sym::E(0))
        .chain(word.iter().map(|&x| Sym::A(x)))
        .collect()
}

/// The tag word a bi-tag word stands for, when the reading control symbol is
/// at its front: the data symbols without the junk.
pub fn decode(k: u32, word: &[Sym]) -> Option<Vec<u32>> {
    match word.split_first() {
        Some((Sym::E(0), rest)) => Some(
            rest.iter()
                .filter_map(|s| match *s {
                    Sym::A(i) if i < k => Some(i),
                    _ => None,
                })
                .collect(),
        ),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::VecDeque;

    use super::super::bench::{random_short_tag, Rng};
    use super::super::bitag::Outcome;
    use super::*;

    /// The system of `tag::tests::halting_symbol_and_fuel`, which halts after
    /// 5 productions. Its bi-tag system halts after exactly 78 steps, the
    /// count the Lean kernel checks in `TagToBiTag.Example`.
    #[test]
    fn small_system_halts_in_step() {
        let t = TwoTag::new(vec![Some(vec![1, 1, 2]), Some(vec![0]), None]).unwrap();
        let b = bitag_system(&t);
        assert_eq!((b.a, b.e), (4, 5));
        let mut w: VecDeque<Sym> = bitag_word(&[0, 1, 1]).into();
        assert!(b.is_config(w.make_contiguous()));
        assert_eq!(b.run(&mut w, 1_000), Outcome::Halted { steps: 78 });
    }

    /// Outside the class: `0 -> 0` on `0 0` leaves the one-symbol word `0`,
    /// on which the tag system is halted. The bi-tag system takes that `0`
    /// for the second symbol of a pair, and is left reading junk for ever.
    #[test]
    fn short_run_is_outside_the_class() {
        let t = TwoTag::new(vec![Some(vec![0]), None]).unwrap();
        let mut tw: VecDeque<u32> = [0, 0].into_iter().collect();
        assert!(t.step(&mut tw) && t.is_halted(&tw) && tw.len() == 1);
        let b = bitag_system(&t);
        let mut w: VecDeque<Sym> = bitag_word(&[0, 0]).into();
        assert_eq!(b.run(&mut w, 10_000), Outcome::Fuel);
        assert!(w.iter().all(|&s| s == Sym::E(0) || s == Sym::A(2)), "{w:?}");
    }

    /// Random 2-tag systems with productions of at most four symbols: each
    /// time the reading control symbol comes to the front, the data symbols
    /// without the junk are the tag system's current or next word, and the
    /// two systems halt together. Runs that get shorter than two symbols are
    /// outside the class and are drawn again.
    #[test]
    fn tracks_random_tag_systems() {
        let mut rng = Rng(0x7A6);
        let (mut cases, mut halting, mut productions) = (0, 0, 0u64);
        while cases < 300 {
            let (t, word) = random_short_tag(&mut rng, 5, 6);
            let b = bitag_system(&t);
            let mut tw: VecDeque<u32> = word.iter().copied().collect();
            let mut bw: VecDeque<Sym> = bitag_word(&word).into();
            let mut short = false;
            let mut fuel = 20_000u64;
            // Once the tag word is halted the bi-tag system needs at most one
            // more turn of the word to see it.
            while !b.is_halted(&bw) && (fuel > 0 || t.is_halted(&tw)) {
                fuel = fuel.saturating_sub(1);
                assert!(b.step(&mut bw).is_some(), "bi-tag system stuck");
                let Some(d) = decode(t.symbols(), bw.make_contiguous()) else {
                    continue;
                };
                if d.iter().ne(tw.iter()) {
                    assert!(
                        t.step(&mut tw),
                        "bi-tag system moved past a halted tag word"
                    );
                    assert!(
                        d.iter().eq(tw.iter()),
                        "decoded word is not the next tag word"
                    );
                    productions += 1;
                    if tw.len() < 2 {
                        short = true;
                        break;
                    }
                }
            }
            if short {
                continue;
            }
            assert_eq!(b.is_halted(&bw), t.is_halted(&tw));
            halting += b.is_halted(&bw) as u32;
            cases += 1;
        }
        assert!(halting > 60 && halting < 240, "{halting} of 300 halted");
        assert!(productions > 5_000, "only {productions} productions");
    }
}
