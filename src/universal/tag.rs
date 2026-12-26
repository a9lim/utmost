//! 2-tag systems.
//!
//! Convention (shared with the Lean side): the alphabet is `0 .. k-1`; each
//! symbol either has a production word or is a halting symbol. A word with
//! fewer than two symbols, or whose first symbol is a halting symbol, is
//! halted. Otherwise one step drops the first two symbols and appends the
//! production of the first.
//!
//! Rogozhin (1996) and Kudlek and Rogozhin (2002) use a narrower class: one
//! halting symbol, numbered last, and no empty production. [`TwoTag::rogozhin_form`]
//! tests for it. Their systems also halt on a word shorter than two symbols,
//! but the universal machines are only specified on computations that end at
//! the halting symbol, so the bench keeps to those.

use std::collections::VecDeque;

/// A 2-tag system: `prods[a]` is the production of `a`, `None` for a halting
/// symbol.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TwoTag {
    pub prods: Vec<Option<Vec<u32>>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// The word reached is halted; `steps` productions were applied.
    Halted { steps: u64 },
    /// Fuel ran out.
    Fuel,
}

impl TwoTag {
    pub fn new(prods: Vec<Option<Vec<u32>>>) -> Result<Self, String> {
        let k = prods.len() as u32;
        for (a, p) in prods.iter().enumerate() {
            if let Some(w) = p {
                if let Some(&bad) = w.iter().find(|&&s| s >= k) {
                    return Err(format!("production of {a} uses symbol {bad} >= {k}"));
                }
            }
        }
        Ok(TwoTag { prods })
    }

    pub fn symbols(&self) -> u32 {
        self.prods.len() as u32
    }

    pub fn is_halted(&self, word: &VecDeque<u32>) -> bool {
        word.len() < 2 || self.prods[word[0] as usize].is_none()
    }

    /// Apply one production; `false` (word untouched) if the word is halted.
    pub fn step(&self, word: &mut VecDeque<u32>) -> bool {
        if self.is_halted(word) {
            return false;
        }
        let a = word[0] as usize;
        word.pop_front();
        word.pop_front();
        word.extend(
            self.prods[a]
                .as_ref()
                .expect("checked by is_halted")
                .iter()
                .copied(),
        );
        true
    }

    pub fn run(&self, word: &mut VecDeque<u32>, fuel: u64) -> Outcome {
        for steps in 0..fuel {
            if !self.step(word) {
                return Outcome::Halted { steps };
            }
        }
        if self.is_halted(word) {
            Outcome::Halted { steps: fuel }
        } else {
            Outcome::Fuel
        }
    }

    /// One halting symbol, numbered last, and every production non-empty.
    pub fn rogozhin_form(&self) -> bool {
        let k = self.prods.len();
        k >= 2
            && self.prods[k - 1].is_none()
            && self.prods[..k - 1]
                .iter()
                .all(|p| p.as_ref().is_some_and(|w| !w.is_empty()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// De Mol's Collatz system `a -> bc, b -> a, c -> aaa` on `a^n`: it visits
    /// `a^m` exactly for the Collatz iterates `m` of `n`, and halts (in this
    /// convention) at the single `a`.
    #[test]
    fn collatz_system() {
        let t = TwoTag::new(vec![Some(vec![1, 2]), Some(vec![0]), Some(vec![0, 0, 0])]).unwrap();
        let mut w: VecDeque<u32> = std::iter::repeat_n(0, 7).collect();
        let mut seen = vec![7u64];
        for _ in 0..10_000 {
            if !t.step(&mut w) {
                break;
            }
            if w.iter().all(|&s| s == 0) {
                seen.push(w.len() as u64);
            }
        }
        assert_eq!(seen, [7, 11, 17, 26, 13, 20, 10, 5, 8, 4, 2, 1]);
        assert!(t.is_halted(&w));
    }

    #[test]
    fn halting_symbol_and_fuel() {
        let t = TwoTag::new(vec![Some(vec![1, 1, 2]), Some(vec![0]), None]).unwrap();
        assert!(t.rogozhin_form());
        // 0 1 1 -> 1 1 1 2 -> 1 2 0 -> 0 0 -> 1 1 2 -> 2 0: halted.
        let mut w: VecDeque<u32> = [0, 1, 1].into_iter().collect();
        assert_eq!(t.run(&mut w, 100), Outcome::Halted { steps: 5 });
        assert_eq!(w, [2, 0]);
        let mut w: VecDeque<u32> = [0, 1, 1].into_iter().collect();
        assert_eq!(t.run(&mut w, 3), Outcome::Fuel);
    }
}
