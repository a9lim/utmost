//! Regular sets of configurations written as patterns.
//!
//! A pattern is `Q:LEFT[HEAD]RIGHT`, as a configuration is written elsewhere
//! in this crate, with regular expressions where the half-tapes go:
//!
//! - `Q` is one or more state letters;
//! - `HEAD` is one or more symbols the head may be on, or `.` for any;
//! - `LEFT` and `RIGHT` are regular expressions over the symbols, in tape
//!   order: a digit is a cell holding that symbol, `.` a cell holding any,
//!   and `( )`, `|`, `*`, `+`, `?` mean what they usually do.
//!
//! The tape is blank beyond what an expression describes. So `B:1*[0]01+` is
//! state `B` on a `0`, with nothing to its left but a block of ones, and to
//! its right a `0`, a nonempty block of ones and then blanks. A half-tape
//! matches if the expression matches some finite stretch of it next to the
//! head beyond which it is blank; an expression may spell out some of those
//! blanks or none, and the set is the same.
//!
//! [`parse`] turns a pattern into a [`Mitm`] whose marked classes are exactly
//! the configurations it describes, over the smallest side automata that
//! carry it. This is how a set of configurations whose fate is proved by
//! hand is handed to the rank search ([`crate::rank_cmd`], `--exempt`).

use std::collections::{BTreeSet, HashMap};

use crate::decide;
use crate::regular::{Mitm, Side};
use crate::search;

/// A regular expression over tape symbols.
#[derive(Clone, Debug)]
enum Re {
    /// One cell holding one of the symbols flagged.
    Cell(Vec<bool>),
    /// The parts in order; the empty word if there are none.
    Cat(Vec<Re>),
    Alt(Vec<Re>),
    Star(Box<Re>),
}

struct Parser<'a> {
    text: &'a [u8],
    at: usize,
    n: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.text.get(self.at).copied()
    }

    fn alt(&mut self) -> Result<Re, String> {
        let mut arms = vec![self.cat()?];
        while self.peek() == Some(b'|') {
            self.at += 1;
            arms.push(self.cat()?);
        }
        Ok(if arms.len() == 1 {
            arms.pop().unwrap()
        } else {
            Re::Alt(arms)
        })
    }

    fn cat(&mut self) -> Result<Re, String> {
        let mut parts = Vec::new();
        while let Some(c) = self.peek() {
            if c == b'|' || c == b')' {
                break;
            }
            parts.push(self.rep()?);
        }
        Ok(Re::Cat(parts))
    }

    fn rep(&mut self) -> Result<Re, String> {
        let mut r = self.atom()?;
        loop {
            r = match self.peek() {
                Some(b'*') => Re::Star(Box::new(r)),
                Some(b'+') => Re::Cat(vec![r.clone(), Re::Star(Box::new(r))]),
                Some(b'?') => Re::Alt(vec![r, Re::Cat(Vec::new())]),
                _ => return Ok(r),
            };
            self.at += 1;
        }
    }

    fn atom(&mut self) -> Result<Re, String> {
        let c = self
            .peek()
            .ok_or("expression ends where a cell was expected")?;
        self.at += 1;
        match c {
            b'(' => {
                let r = self.alt()?;
                if self.peek() != Some(b')') {
                    return Err("unclosed '('".into());
                }
                self.at += 1;
                Ok(r)
            }
            b'.' => Ok(Re::Cell(vec![true; self.n])),
            b'0'..=b'9' if ((c - b'0') as usize) < self.n => {
                let mut set = vec![false; self.n];
                set[(c - b'0') as usize] = true;
                Ok(Re::Cell(set))
            }
            _ => Err(format!("unexpected '{}'", c as char)),
        }
    }
}

fn parse_re(text: &str, n: usize) -> Result<Re, String> {
    let mut p = Parser {
        text: text.as_bytes(),
        at: 0,
        n,
    };
    let r = p.alt()?;
    if p.at != text.len() {
        return Err(format!("unexpected '{}'", text.as_bytes()[p.at] as char));
    }
    Ok(r)
}

/// A nondeterministic automaton with empty moves.
#[derive(Default)]
struct Nfa {
    eps: Vec<Vec<usize>>,
    on: Vec<Vec<(usize, usize)>>,
}

impl Nfa {
    fn state(&mut self) -> usize {
        self.eps.push(Vec::new());
        self.on.push(Vec::new());
        self.eps.len() - 1
    }

    /// Add states for `re`, read backwards if `rev`, and return the entry and
    /// the exit.
    fn add(&mut self, re: &Re, rev: bool) -> (usize, usize) {
        match re {
            Re::Cell(set) => {
                let (s, e) = (self.state(), self.state());
                for (x, _) in set.iter().enumerate().filter(|(_, &on)| on) {
                    self.on[s].push((x, e));
                }
                (s, e)
            }
            Re::Cat(parts) => {
                let s = self.state();
                let mut at = s;
                let order: Vec<&Re> = if rev {
                    parts.iter().rev().collect()
                } else {
                    parts.iter().collect()
                };
                for part in order {
                    let (a, b) = self.add(part, rev);
                    self.eps[at].push(a);
                    at = b;
                }
                (s, at)
            }
            Re::Alt(arms) => {
                let (s, e) = (self.state(), self.state());
                for arm in arms {
                    let (a, b) = self.add(arm, rev);
                    self.eps[s].push(a);
                    self.eps[b].push(e);
                }
                (s, e)
            }
            Re::Star(inner) => {
                let (s, e) = (self.state(), self.state());
                let (a, b) = self.add(inner, rev);
                self.eps[s].extend([a, e]);
                self.eps[b].extend([a, e]);
                (s, e)
            }
        }
    }

    fn close(&self, set: &mut BTreeSet<usize>) {
        let mut todo: Vec<usize> = set.iter().copied().collect();
        while let Some(p) = todo.pop() {
            for &q in &self.eps[p] {
                if set.insert(q) {
                    todo.push(q);
                }
            }
        }
    }

    fn step(&self, set: &BTreeSet<usize>, x: usize) -> BTreeSet<usize> {
        let mut out: BTreeSet<usize> = set
            .iter()
            .flat_map(|&p| {
                self.on[p]
                    .iter()
                    .filter(move |&&(y, _)| y == x)
                    .map(|&(_, q)| q)
            })
            .collect();
        self.close(&mut out);
        out
    }
}

/// The smallest side automaton, with its accepting states, for the half-tapes
/// that match `re`. It reads from the far end toward the head, which is tape
/// order on the left (`rev` false) and the reverse on the right.
///
/// The words it accepts are the lists of cells of matching half-tapes, with
/// any number of the far blanks written out. That set is closed under adding
/// and dropping a far blank, which is why the start state reads a blank back
/// to itself.
fn side(re: &Re, n: usize, rev: bool) -> (Side, Vec<bool>) {
    let mut nfa = Nfa::default();
    // `pad` reads far blanks that the expression does not mention.
    let pad = nfa.state();
    let (entry, exit) = nfa.add(re, rev);
    nfa.on[pad].push((0, pad));
    nfa.eps[pad].push(entry);
    // The start set also holds every state reached on blanks alone: far
    // blanks the expression does mention and the list leaves out.
    let mut start = BTreeSet::from([pad]);
    nfa.close(&mut start);
    loop {
        let mut next = nfa.step(&start, 0);
        next.extend(start.iter().copied());
        if next == start {
            break;
        }
        start = next;
    }
    let mut sets = vec![start.clone()];
    let mut index = HashMap::from([(start, 0u32)]);
    let mut d: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < sets.len() {
        for x in 0..n {
            let next = nfa.step(&sets[i], x);
            let id = match index.get(&next) {
                Some(&id) => id,
                None => {
                    sets.push(next.clone());
                    index.insert(next, sets.len() as u32 - 1);
                    sets.len() as u32 - 1
                }
            };
            d.push(id);
        }
        i += 1;
    }
    let accept: Vec<bool> = sets.iter().map(|s| s.contains(&exit)).collect();
    let (class, count) = search::coarsest(sets.len(), n, &d, |a| accept[a]);
    let mut small = vec![0u32; count * n];
    let mut small_accept = vec![false; count];
    for a in 0..sets.len() {
        let c = class[a] as usize;
        small_accept[c] = accept[a];
        for x in 0..n {
            small[c * n + x] = class[d[a * n + x] as usize];
        }
    }
    (Side { k: count, d: small }, small_accept)
}

/// The set of configurations of an `(m, n)` machine that `text` describes, as
/// the marked classes of a [`Mitm`].
pub fn parse(m: usize, n: usize, text: &str) -> Result<Mitm, String> {
    let bad = |why: &str| format!("pattern '{text}': {why}");
    let (states, tape) = text
        .split_once(':')
        .ok_or_else(|| bad("expected Q:LEFT[HEAD]RIGHT"))?;
    let (left, rest) = tape
        .split_once('[')
        .ok_or_else(|| bad("expected Q:LEFT[HEAD]RIGHT"))?;
    let (head, right) = rest
        .split_once(']')
        .ok_or_else(|| bad("expected Q:LEFT[HEAD]RIGHT"))?;
    let mut in_state = vec![false; m];
    for c in states.bytes() {
        let q = c.wrapping_sub(b'A') as usize;
        if !c.is_ascii_uppercase() || q >= m {
            return Err(bad(&format!("'{}' is not a state", c as char)));
        }
        in_state[q] = true;
    }
    let mut in_head = vec![false; n];
    for c in head.bytes() {
        match c {
            b'.' => in_head.fill(true),
            b'0'..=b'9' if ((c - b'0') as usize) < n => in_head[(c - b'0') as usize] = true,
            _ => return Err(bad(&format!("'{}' is not a symbol", c as char))),
        }
    }
    if !in_state.contains(&true) || !in_head.contains(&true) {
        return Err(bad("a state and a head symbol are needed"));
    }
    let (ls, la) = side(&parse_re(left, n).map_err(|e| bad(&e))?, n, false);
    let (rs, ra) = side(&parse_re(right, n).map_err(|e| bad(&e))?, n, true);
    let mut out = Mitm::over(m, n, ls, rs);
    let kr = out.kr;
    for (a, _) in la.iter().enumerate().filter(|(_, &on)| on) {
        for (q, _) in in_state.iter().enumerate().filter(|(_, &on)| on) {
            for (s, _) in in_head.iter().enumerate().filter(|(_, &on)| on) {
                for (b, _) in ra.iter().enumerate().filter(|(_, &on)| on) {
                    out.nonhalt[((a * m + q) * n + s) * kr + b] = true;
                }
            }
        }
    }
    Ok(out)
}

/// The union of the sets the patterns describe, over the smallest side
/// automata that carry it. `None` if there are no patterns.
pub fn parse_all(m: usize, n: usize, patterns: &[String]) -> Result<Option<Mitm>, String> {
    let mut out: Option<Mitm> = None;
    for text in patterns {
        let one = parse(m, n, text)?;
        out = Some(match out {
            None => one,
            Some(sofar) => decide::union(&sofar, &one),
        });
    }
    Ok(out.map(|c| search::minimize(&c)))
}

/// Two marked sets over one pair of side automata: the reachable product of
/// the automata of `x` and of `y`, with the marks of `x` in the first and the
/// marks of `y` in the second.
pub fn over_product(x: &Mitm, y: &Mitm) -> (Mitm, Mitm) {
    let clear = |c: &Mitm| Mitm {
        nonhalt: vec![false; c.nonhalt.len()],
        ..c.clone()
    };
    let (first, second) = (decide::union(x, &clear(y)), decide::union(&clear(x), y));
    assert!(
        first.dl == second.dl && first.dr == second.dr,
        "the product is numbered one way"
    );
    (first, second)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Membership by brute force: the half-tapes as words, matched directly.
    fn matches(re: &Re, word: &[u8]) -> bool {
        fn ends(re: &Re, word: &[u8], from: usize) -> Vec<usize> {
            match re {
                Re::Cell(set) => {
                    if from < word.len() && set[word[from] as usize] {
                        vec![from + 1]
                    } else {
                        Vec::new()
                    }
                }
                Re::Cat(parts) => {
                    let mut at = vec![from];
                    for p in parts {
                        let mut next: Vec<usize> =
                            at.iter().flat_map(|&i| ends(p, word, i)).collect();
                        next.sort_unstable();
                        next.dedup();
                        at = next;
                    }
                    at
                }
                Re::Alt(arms) => {
                    let mut out: Vec<usize> =
                        arms.iter().flat_map(|a| ends(a, word, from)).collect();
                    out.sort_unstable();
                    out.dedup();
                    out
                }
                Re::Star(inner) => {
                    let mut seen = vec![from];
                    let mut todo = vec![from];
                    while let Some(i) = todo.pop() {
                        for j in ends(inner, word, i) {
                            if !seen.contains(&j) {
                                seen.push(j);
                                todo.push(j);
                            }
                        }
                    }
                    seen
                }
            }
        }
        ends(re, word, 0).contains(&word.len())
    }

    /// Whether the half-tape with cells `near` (nearest first, blank beyond)
    /// matches `re` written in tape order on the given side.
    fn half_matches(re: &Re, near: &[u8], left: bool) -> bool {
        // Try every amount of far padding up to a few cells past the word,
        // and every amount of far blanks dropped.
        let mut cells: Vec<u8> = near.to_vec();
        while cells.last() == Some(&0) {
            cells.pop();
        }
        (0..=6).any(|padding| {
            let mut w = cells.clone();
            w.extend(std::iter::repeat_n(0, padding));
            if left {
                w.reverse();
            }
            matches(re, &w)
        })
    }

    fn class(side: &Side, n: usize, near: &[u8]) -> usize {
        near.iter()
            .rev()
            .fold(0usize, |a, &x| side.d[a * n + x as usize] as usize)
    }

    #[test]
    fn side_automata_agree_with_direct_matching() {
        let n = 2;
        for text in [
            "", "0", "1", "01+", "1*", "0*", "(10)*1", "1+0?1", "(0|11)*", ".1.", "1*0+1", "111",
            "00",
        ] {
            let re = parse_re(text, n).unwrap();
            for left in [false, true] {
                let (side, accept) = side(&re, n, !left);
                assert_eq!(
                    side.d[0], 0,
                    "'{text}': the start state must read a blank to itself"
                );
                for len in 0..=7usize {
                    for code in 0..1u32 << len {
                        let near: Vec<u8> = (0..len).map(|i| (code >> i & 1) as u8).collect();
                        assert_eq!(
                            accept[class(&side, n, &near)],
                            half_matches(&re, &near, left),
                            "'{text}' on the {} with cells {near:?}",
                            if left { "left" } else { "right" }
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn pattern_marks_the_configurations_it_describes() {
        let c = parse(4, 2, "B:1*[0]01+").unwrap();
        assert_eq!((c.kl, c.kr), (3, 4));
        assert!(c.contains(1, &[0, 0, 1], 0));
        assert!(c.contains(1, &[1, 1, 0, 0, 1, 1, 0], 2));
        assert!(c.contains(1, &[0, 0, 1, 1, 0, 0, 1, 1, 1], 4));
        assert!(!c.contains(1, &[0, 0], 0));
        assert!(!c.contains(1, &[1, 0, 1, 0, 0, 1], 3));
        assert!(!c.contains(1, &[0, 0, 1, 0, 1], 0));
        assert!(!c.contains(1, &[0, 1, 1], 0));
        assert!(!c.contains(0, &[0, 0, 1], 0));
        assert!(!c.contains(1, &[1, 0, 1], 0));
    }

    #[test]
    fn bad_patterns_are_refused() {
        for text in [
            "B[0]1",
            "B:1[0",
            "E:[0]",
            "B:[2]",
            "B:(1[0]",
            "B:1**[0]2",
            ":[0]",
            "B:[]",
        ] {
            assert!(parse(4, 2, text).is_err(), "{text}");
        }
    }

    #[test]
    fn product_keeps_both_marked_sets() {
        let x = parse(4, 2, "B:.*[0]").unwrap();
        let y = parse_all(4, 2, &["B:1*[0]01+".to_string(), "A:[1]1".to_string()])
            .unwrap()
            .unwrap();
        let (first, second) = over_product(&x, &y);
        for len in 1..=6usize {
            for code in 0..1u32 << len {
                let cells: Vec<u8> = (0..len).map(|i| (code >> i & 1) as u8).collect();
                for head in 0..len {
                    for q in 0..4 {
                        assert_eq!(first.contains(q, &cells, head), x.contains(q, &cells, head));
                        assert_eq!(
                            second.contains(q, &cells, head),
                            y.contains(q, &cells, head)
                        );
                    }
                }
            }
        }
    }
}
