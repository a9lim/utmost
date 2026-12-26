//! Clockwise Turing machines and the Neary–Woods chain
//! binary TM → clockwise TM → bi-tag system (2009, Lemmas 2.1 and 2.2).
//!
//! A clockwise machine has a circular tape and a head that only moves
//! clockwise; a rule overwrites the scanned cell with one symbol or splits it
//! into two. With the head kept at the front, the tape is a queue: read and
//! remove the front, append what the rule writes.
//!
//! The paper assumes a source machine that never writes its blank. This
//! repository's binary machines have blank `0` and write it freely, so the
//! reduction keeps a window of cells that is treated as written (`Z` for a
//! written `0`, `O` for `1`) and extends the window whenever the head leaves
//! it. Reading the left sentinel `L` or the right sentinel `R` is reading a
//! blank, that is a `0`.

use std::collections::{HashMap, VecDeque};

use super::bitag::{BiTag, Prod, Sym};
use crate::tm::{Action, Dir, Machine};

/// Clockwise tape symbols.
pub const Z: u8 = 0;
pub const O: u8 = 1;
/// Blanks to the right of the window.
pub const R: u8 = 2;
/// Blanks to the left of the window.
pub const L: u8 = 3;
/// Marks where the head should end up after a left move.
pub const M: u8 = 4;
pub const SYMBOLS: usize = 5;

/// A configuration of a binary Turing machine as a zipper, trimmed so that it
/// is a canonical form: `left` and `right` are nearest-cell-first and do not
/// end in `0`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TmConfig {
    pub state: u8,
    pub left: Vec<u8>,
    pub head: u8,
    pub right: Vec<u8>,
}

impl TmConfig {
    /// `cells` on an otherwise blank tape, scanning `cells[head]`.
    pub fn new(state: u8, cells: &[u8], head: usize) -> Self {
        assert!(head < cells.len() || (cells.is_empty() && head == 0));
        let mut left: Vec<u8> = cells[..head.min(cells.len())]
            .iter()
            .rev()
            .copied()
            .collect();
        let h = cells.get(head).copied().unwrap_or(0);
        let mut right: Vec<u8> = cells.get(head + 1..).unwrap_or(&[]).to_vec();
        trim(&mut left);
        trim(&mut right);
        TmConfig {
            state,
            left,
            head: h,
            right,
        }
    }

    /// The non-blank stretch of the tape, left to right, with the scanned
    /// cell forgotten.
    pub fn cells(&self) -> Vec<u8> {
        let mut v: Vec<u8> = self.left.iter().rev().copied().collect();
        v.push(self.head);
        v.extend(self.right.iter().copied());
        let lo = v.iter().position(|&c| c != 0).unwrap_or(v.len());
        let hi = v.iter().rposition(|&c| c != 0).map_or(lo, |i| i + 1);
        v[lo..hi].to_vec()
    }

    /// One step of `m`; `None` when the scanned entry is a halt.
    pub fn step(&self, m: &Machine) -> Option<TmConfig> {
        match m.trans(self.state, self.head) {
            Action::Halt => None,
            Action::Step { write, dir, next } => {
                let mut left = self.left.clone();
                let mut right = self.right.clone();
                let head = match dir {
                    Dir::Left => {
                        push_near(&mut right, write);
                        pop_near(&mut left)
                    }
                    Dir::Right => {
                        push_near(&mut left, write);
                        pop_near(&mut right)
                    }
                };
                Some(TmConfig {
                    state: next,
                    left,
                    head,
                    right,
                })
            }
        }
    }
}

fn trim(v: &mut Vec<u8>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

/// Push onto the near end of a nearest-first, far-trimmed list.
fn push_near(v: &mut Vec<u8>, s: u8) {
    if !(v.is_empty() && s == 0) {
        v.insert(0, s);
    }
}

fn pop_near(v: &mut Vec<u8>) -> u8 {
    if v.is_empty() {
        0
    } else {
        v.remove(0)
    }
}

/// What a clockwise state stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Name {
    /// Source state `x`, scanning the head cell.
    Plain(u8),
    /// On the way to source state `x` after a left move, carrying a symbol to
    /// write into the next cell (the whole tape is shifted one cell clockwise).
    Carry(u8, u8),
    /// Source state `x` after extending the window to the right, travelling
    /// round to the right sentinel.
    Round(u8),
    Halt,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Write {
    One(u8),
    Two(u8, u8),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rule {
    pub write: Write,
    pub next: usize,
}

/// A clockwise Turing machine. The halt state is the last one.
#[derive(Debug, Clone)]
pub struct Clockwise {
    pub names: Vec<Name>,
    /// Rule for `(state, symbol)` at `state * SYMBOLS + symbol`. `None` on the
    /// halt state and on pairs that cannot occur.
    pub rules: Vec<Option<Rule>>,
}

/// A clockwise configuration: the tape read clockwise from the head.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CwConfig {
    pub state: usize,
    pub tape: VecDeque<u8>,
}

fn plain_rule(m: &Machine, x: u8, sym: u8) -> Option<(Write, Name)> {
    let read = match sym {
        Z | R | L => 0,
        O => 1,
        _ => return None,
    };
    Some(match (m.trans(x, read), sym) {
        (Action::Halt, s) => (Write::One(s), Name::Halt),
        (
            Action::Step {
                write,
                dir: Dir::Right,
                next,
            },
            Z | O,
        ) => (Write::One(write), Name::Plain(next)),
        (
            Action::Step {
                write,
                dir: Dir::Right,
                next,
            },
            L,
        ) => (Write::Two(L, write), Name::Plain(next)),
        (
            Action::Step {
                write,
                dir: Dir::Right,
                next,
            },
            _,
        ) => (Write::Two(write, R), Name::Round(next)),
        (
            Action::Step {
                write,
                dir: Dir::Left,
                next,
            },
            Z | O,
        ) => (Write::One(M), Name::Carry(next, write)),
        (
            Action::Step {
                write,
                dir: Dir::Left,
                next,
            },
            L,
        ) => (Write::Two(L, M), Name::Carry(next, write)),
        (
            Action::Step {
                write,
                dir: Dir::Left,
                next,
            },
            _,
        ) => (Write::Two(M, write), Name::Carry(next, R)),
    })
}

fn rule_of(m: &Machine, name: Name, sym: u8) -> Option<(Write, Name)> {
    match name {
        Name::Halt => None,
        Name::Plain(x) => plain_rule(m, x, sym),
        Name::Carry(y, n) => {
            if sym == M {
                plain_rule(m, y, n)
            } else {
                Some((Write::One(n), Name::Carry(y, sym)))
            }
        }
        Name::Round(y) => match sym {
            R => plain_rule(m, y, R),
            M => None,
            s => Some((Write::One(s), Name::Round(y))),
        },
    }
}

impl Clockwise {
    /// The clockwise machine simulating binary `m` started in `start`. Only
    /// states reachable in the rule graph are kept, numbered breadth-first.
    pub fn from_tm(m: &Machine, start: u8) -> Self {
        assert_eq!(m.symbols, 2, "the source machine must be binary");
        let mut order = vec![Name::Plain(start)];
        let mut seen: HashMap<Name, ()> = HashMap::new();
        seen.insert(Name::Plain(start), ());
        let mut i = 0;
        while i < order.len() {
            for sym in 0..SYMBOLS as u8 {
                if let Some((_, next)) = rule_of(m, order[i], sym) {
                    if next != Name::Halt && seen.insert(next, ()).is_none() {
                        order.push(next);
                    }
                }
            }
            i += 1;
        }
        order.push(Name::Halt);
        let index: HashMap<Name, usize> = order.iter().enumerate().map(|(i, &n)| (n, i)).collect();
        let mut rules = Vec::with_capacity(order.len() * SYMBOLS);
        for &name in &order {
            for sym in 0..SYMBOLS as u8 {
                rules.push(rule_of(m, name, sym).map(|(write, next)| Rule {
                    write,
                    next: index[&next],
                }));
            }
        }
        Clockwise {
            names: order,
            rules,
        }
    }

    pub fn halt(&self) -> usize {
        self.names.len() - 1
    }

    /// The clockwise configuration standing for a source configuration.
    pub fn encode(&self, c: &TmConfig) -> CwConfig {
        let state = self
            .names
            .iter()
            .position(|&n| n == Name::Plain(c.state))
            .expect("unreachable start state");
        let mut tape = VecDeque::new();
        tape.push_back(c.head);
        tape.extend(c.right.iter().copied());
        tape.push_back(R);
        tape.push_back(L);
        tape.extend(c.left.iter().rev().copied());
        CwConfig { state, tape }
    }

    /// One step; `None` when halted or when no rule applies.
    pub fn step(&self, c: &mut CwConfig) -> Option<()> {
        let sym = *c.tape.front()?;
        let rule = self.rules[c.state * SYMBOLS + sym as usize]?;
        c.tape.pop_front();
        match rule.write {
            Write::One(a) => c.tape.push_back(a),
            Write::Two(a, b) => {
                c.tape.push_back(a);
                c.tape.push_back(b);
            }
        }
        c.state = rule.next;
        Some(())
    }

    /// The source configuration this clockwise configuration stands for, at
    /// the moments when it stands for one: a plain or halt state, a carrying
    /// state scanning the marker, or a round-trip state scanning `R`.
    pub fn decode(&self, c: &CwConfig) -> Option<TmConfig> {
        let front = *c.tape.front()?;
        let (state, front) = match self.names[c.state] {
            Name::Plain(x) => (Some(x), front),
            Name::Halt => (None, front),
            Name::Carry(x, n) if front == M => (Some(x), n),
            Name::Round(x) if front == R => (Some(x), R),
            _ => return None,
        };
        let mut ring: Vec<u8> = c.tape.iter().copied().collect();
        ring[0] = front;
        // Rotate so the ring starts at `L`; `at` is the head's index in it.
        let l = ring.iter().position(|&s| s == L)?;
        ring.rotate_left(l);
        let at = (ring.len() - l) % ring.len();
        if ring.last() != Some(&R) || ring.iter().filter(|&&s| s > O).count() != 2 {
            return None;
        }
        let cells = &ring[1..ring.len() - 1];
        let (mut left, head, mut right): (Vec<u8>, u8, Vec<u8>) = if at == 0 {
            (Vec::new(), 0, cells.to_vec())
        } else if at == ring.len() - 1 {
            (cells.iter().rev().copied().collect(), 0, Vec::new())
        } else {
            (
                cells[..at - 1].iter().rev().copied().collect(),
                cells[at - 1],
                cells[at..].to_vec(),
            )
        };
        trim(&mut left);
        trim(&mut right);
        // A halted machine has no state; report the sentinel `u8::MAX`.
        Some(TmConfig {
            state: state.unwrap_or(u8::MAX),
            left,
            head,
            right,
        })
    }

    /// The bi-tag system simulating this machine: `A` is the tape alphabet,
    /// `E` the states. Pairs with no rule get a production that never halts.
    pub fn to_bitag(&self) -> BiTag {
        let e = self.names.len() as u32;
        let mut prods = Vec::new();
        for j in 0..e - 1 {
            for i in 0..SYMBOLS as u32 {
                prods.push(match self.rules[j as usize * SYMBOLS + i as usize] {
                    None => Prod::One { k: i, m: j },
                    Some(Rule {
                        write: Write::One(k),
                        next,
                    }) => Prod::One {
                        k: k as u32,
                        m: next as u32,
                    },
                    Some(Rule {
                        write: Write::Two(v, k),
                        next,
                    }) => Prod::Two {
                        v: v as u32,
                        k: k as u32,
                        m: next as u32,
                    },
                });
            }
        }
        BiTag::new(SYMBOLS as u32, e, prods).expect("well-formed by construction")
    }
}

/// The bi-tag word standing for a clockwise configuration.
pub fn bitag_word(c: &CwConfig) -> VecDeque<Sym> {
    let mut w = VecDeque::with_capacity(c.tape.len() + 1);
    w.push_back(Sym::E(c.state as u32));
    w.extend(c.tape.iter().map(|&s| Sym::A(s as u32)));
    w
}

/// Result of checking the chain on one source configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChainReport {
    /// Source steps taken (all of them if the source halted).
    pub tm_steps: u64,
    pub tm_halted: bool,
    pub cw_steps: u64,
    pub bitag_steps: u64,
}

/// Run a binary machine, its clockwise machine and its bi-tag system side by
/// side for at most `max_tm_steps` source steps, checking that each level
/// passes through exactly the configurations of the level above, in order,
/// and that all three halt together.
pub fn check_chain(
    m: &Machine,
    start: &TmConfig,
    max_tm_steps: u64,
) -> Result<ChainReport, String> {
    let cw = Clockwise::from_tm(m, start.state);
    let bt = cw.to_bitag();
    let mut tm = start.clone();
    let mut c = cw.encode(start);
    let mut w = bitag_word(&c);
    if !bt.is_config(w.clone().make_contiguous()) {
        return Err("initial bi-tag word is not a configuration".into());
    }
    let mut rep = ChainReport {
        tm_steps: 0,
        tm_halted: false,
        cw_steps: 0,
        bitag_steps: 0,
    };
    let decoded = cw
        .decode(&c)
        .ok_or("initial clockwise configuration does not decode")?;
    if decoded != tm {
        return Err(format!("initial decode mismatch: {decoded:?} vs {tm:?}"));
    }
    loop {
        let next = tm.step(m);
        // Clockwise steps up to the next configuration that decodes.
        let bound = 4 * c.tape.len() as u64 + 16;
        let mut inner = 0u64;
        loop {
            if cw.step(&mut c).is_none() {
                return Err(format!(
                    "clockwise machine stuck in {:?}",
                    cw.names[c.state]
                ));
            }
            rep.cw_steps += 1;
            inner += 1;
            // Bi-tag: one production on (e, a), then rotate e back to the front.
            if bt.step(&mut w).is_none() {
                return Err("bi-tag system stuck".into());
            }
            rep.bitag_steps += 1;
            while !matches!(w.front(), Some(Sym::E(_))) {
                bt.step(&mut w)
                    .ok_or("bi-tag system stuck while rotating")?;
                rep.bitag_steps += 1;
            }
            if w != bitag_word(&c) {
                return Err(format!(
                    "bi-tag word diverged from clockwise configuration at cw step {}",
                    rep.cw_steps
                ));
            }
            if cw.decode(&c).is_some() {
                break;
            }
            if inner > bound {
                return Err("clockwise machine did not return to a decodable configuration".into());
            }
        }
        let got = cw.decode(&c).unwrap();
        match next {
            None => {
                if c.state != cw.halt() || !bt.is_halted(&w) {
                    return Err("source halted but the simulators did not".into());
                }
                // The halting rule still advances the clockwise head, so only
                // the tape contents are compared.
                if got.cells() != tm.cells() {
                    return Err(format!("halting tape mismatch: {got:?} vs {tm:?}"));
                }
                rep.tm_halted = true;
                return Ok(rep);
            }
            Some(n) => {
                if c.state == cw.halt() || bt.is_halted(&w) {
                    return Err("simulators halted but the source did not".into());
                }
                if got != n {
                    return Err(format!(
                        "step {}: decode mismatch: {got:?} vs {n:?}",
                        rep.tm_steps + 1
                    ));
                }
                tm = n;
                rep.tm_steps += 1;
                if rep.tm_steps >= max_tm_steps {
                    return Ok(rep);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chain_tracks_busy_beavers() {
        for (text, steps) in [
            ("1RB1LB_1LA1RZ", 5u64),
            ("1RB1RZ_1LB0RC_1LC1LA", 20),
            ("1RB1LB_1LA0LC_1RZ1LD_1RD0RA", 106),
        ] {
            let m = Machine::parse_standard(text).unwrap();
            let rep = check_chain(&m, &TmConfig::new(0, &[], 0), 10_000).unwrap();
            assert!(rep.tm_halted);
            assert_eq!(rep.tm_steps, steps, "{text}");
        }
    }

    #[test]
    fn chain_tracks_bb5_prefix_and_nonhalters() {
        let bb5 = Machine::parse_standard("1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA").unwrap();
        let rep = check_chain(&bb5, &TmConfig::new(0, &[], 0), 600).unwrap();
        assert!(!rep.tm_halted);
        assert_eq!(rep.tm_steps, 600);
        for text in [
            "1RB0LA_1LA0RB",
            "1RB1RB_1LA1LA",
            "0RA0RA",
            "0LA0LA",
            "1RB0LB_1LA1RA",
        ] {
            let m = Machine::parse_standard(text).unwrap();
            for (cells, head) in [
                (&[][..], 0usize),
                (&[1, 0, 1, 1][..], 2),
                (&[0, 0, 1][..], 0),
            ] {
                let rep = check_chain(&m, &TmConfig::new(0, cells, head), 150).unwrap();
                assert!(!rep.tm_halted, "{text}");
            }
        }
    }

    #[test]
    fn chain_tracks_random_machines_and_tapes() {
        let mut seed: u64 = 0x1234_5678_9ABC_DEF1;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut halted = 0;
        for _ in 0..300 {
            let states = (next() % 4 + 1) as u8;
            let mut table = Vec::new();
            for _ in 0..states * 2 {
                let r = next();
                table.push(if r % 9 == 0 {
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
            let m = Machine::new(states, 2, table).unwrap();
            let len = (next() % 7) as usize;
            let cells: Vec<u8> = (0..len).map(|_| (next() & 1) as u8).collect();
            let head = if len == 0 {
                0
            } else {
                (next() % len as u64) as usize
            };
            let start = TmConfig::new((next() % states as u64) as u8, &cells, head);
            let rep = check_chain(&m, &start, 100)
                .unwrap_or_else(|e| panic!("{}: {e}", m.format_standard()));
            halted += rep.tm_halted as u32;
        }
        assert!(halted > 50, "only {halted} random machines halted");
    }
}
