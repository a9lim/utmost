//! Bi-tag systems (Neary & Woods 2009, Definition 2.2).
//!
//! Two disjoint alphabets: `A` (data) and `E` (control). The word always holds
//! exactly one `E` symbol. A leading `a` is moved to the back unchanged
//! (`P(a) = a`); a leading `e` is removed together with the `a` behind it and
//! `P(e, a)`, a word in `AE` or `AAE`, is appended. The last `E` symbol is the
//! halt symbol: the system halts when it becomes the leftmost symbol.

use std::collections::VecDeque;

/// A symbol of a bi-tag word.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Sym {
    A(u32),
    E(u32),
}

/// The value of `P(e, a)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Prod {
    /// `a_k e_m`
    One { k: u32, m: u32 },
    /// `a_v a_k e_m`
    Two { v: u32, k: u32, m: u32 },
}

impl Prod {
    pub fn next_e(self) -> u32 {
        match self {
            Prod::One { m, .. } | Prod::Two { m, .. } => m,
        }
    }
}

/// A bi-tag system with `A = 0..a`, `E = 0..e`, halt symbol `e - 1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BiTag {
    pub a: u32,
    pub e: u32,
    /// `P(e_j, a_i)` at `j * a + i`, for `j < e - 1`.
    pub prods: Vec<Prod>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Halted {
        steps: u64,
    },
    Fuel,
    /// The word is not a configuration (`e` at the front with no `a` behind it).
    Stuck {
        steps: u64,
    },
}

impl BiTag {
    pub fn new(a: u32, e: u32, prods: Vec<Prod>) -> Result<Self, String> {
        if a == 0 || e == 0 {
            return Err("both alphabets must be non-empty".into());
        }
        if prods.len() != ((e - 1) * a) as usize {
            return Err(format!(
                "expected {} productions, got {}",
                (e - 1) * a,
                prods.len()
            ));
        }
        for p in &prods {
            let ok = match *p {
                Prod::One { k, m } => k < a && m < e,
                Prod::Two { v, k, m } => v < a && k < a && m < e,
            };
            if !ok {
                return Err(format!("production {p:?} out of range"));
            }
        }
        Ok(BiTag { a, e, prods })
    }

    pub fn halt(&self) -> u32 {
        self.e - 1
    }

    pub fn prod(&self, e: u32, a: u32) -> Prod {
        self.prods[(e * self.a + a) as usize]
    }

    /// A word is a configuration when it holds exactly one `E` symbol and at
    /// least one `A` symbol.
    pub fn is_config(&self, word: &[Sym]) -> bool {
        let es = word.iter().filter(|s| matches!(s, Sym::E(_))).count();
        es == 1
            && word.len() >= 2
            && word.iter().all(|s| match *s {
                Sym::A(i) => i < self.a,
                Sym::E(j) => j < self.e,
            })
    }

    /// One step. `None` when the word is halted or is not a configuration.
    pub fn step(&self, word: &mut VecDeque<Sym>) -> Option<()> {
        match *word.front()? {
            Sym::A(i) => {
                word.pop_front();
                word.push_back(Sym::A(i));
                Some(())
            }
            Sym::E(j) if j == self.halt() => None,
            Sym::E(j) => {
                let Some(&Sym::A(i)) = word.get(1) else {
                    return None;
                };
                word.pop_front();
                word.pop_front();
                match self.prod(j, i) {
                    Prod::One { k, m } => {
                        word.push_back(Sym::A(k));
                        word.push_back(Sym::E(m));
                    }
                    Prod::Two { v, k, m } => {
                        word.push_back(Sym::A(v));
                        word.push_back(Sym::A(k));
                        word.push_back(Sym::E(m));
                    }
                }
                Some(())
            }
        }
    }

    pub fn is_halted(&self, word: &VecDeque<Sym>) -> bool {
        word.front() == Some(&Sym::E(self.halt()))
    }

    /// Run for at most `fuel` steps.
    pub fn run(&self, word: &mut VecDeque<Sym>, fuel: u64) -> Outcome {
        for steps in 0..fuel {
            if self.is_halted(word) {
                return Outcome::Halted { steps };
            }
            if self.step(word).is_none() {
                return Outcome::Stuck { steps };
            }
        }
        if self.is_halted(word) {
            Outcome::Halted { steps: fuel }
        } else {
            Outcome::Fuel
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Example 2.1 of Neary & Woods 2009.
    #[test]
    fn paper_example() {
        let b = BiTag::new(
            2,
            3,
            vec![
                Prod::One { k: 1, m: 0 },
                Prod::One { k: 1, m: 2 },
                Prod::One { k: 0, m: 0 },
                Prod::One { k: 1, m: 2 },
            ],
        )
        .unwrap();
        let mut w: VecDeque<Sym> = [Sym::A(1), Sym::E(0), Sym::A(0)].into_iter().collect();
        assert!(b.is_config(w.make_contiguous()));
        assert_eq!(b.run(&mut w, 100), Outcome::Halted { steps: 7 });
        assert_eq!(Vec::from(w), vec![Sym::E(2), Sym::A(1), Sym::A(1)]);
    }
}
