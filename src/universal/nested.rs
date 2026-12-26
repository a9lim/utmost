//! Nested-production queue systems, and a reduction from binary Turing
//! machines to them.
//!
//! This is an intermediate model, not a machine: no table in this repository
//! simulates it yet. It is here because it answers a design question (see
//! `universality/design.md`, section 3): a universal machine does not need to
//! find the *end* of a production. It is enough that the output for address
//! `n` is everything between the `n`-th marker of the program and the
//! data-side end of the program.
//!
//! A program is a row of cells, listed from the data end: `M` (marker), `U`
//! (unit token) and `S` (separator token). A state is a queue of numbers and
//! an open tail `z`. One step removes the first number `n`. If `n` exceeds the
//! number of markers the system halts. Otherwise the program is cut at the
//! `n`-th marker and the tokens between the cut and the data end are emitted
//! in the order a head walking back to the data meets them: `U` adds one to
//! the tail, `S` appends the tail to the queue as a new number and clears it.
//!
//! [`compile`] turns a binary Turing machine into such a program and
//! [`Compiled::encode`] turns a configuration into a queue, so that the
//! system halts exactly when the machine does. The queue holds a row of cells
//! of a one-way cellular automaton that carries the tape, drifting one cell
//! to the right every second round.

use std::collections::VecDeque;

use crate::tm::{Action, Dir, Machine};

const M: u8 = b'M';
const U: u8 = b'U';
const S: u8 = b'S';

/// A program with the class of every address worked out.
#[derive(Debug, Clone)]
pub struct Program {
    /// Cells from the data end: `b'M'`, `b'U'` or `b'S'`.
    pub cells: Vec<u8>,
    /// Position of the `n`-th marker, 1-based.
    marker_pos: Vec<usize>,
    /// Per marker: the number of separators below it, and the number of units
    /// between it and the nearest of them (or the data end).
    info: Vec<(usize, u64)>,
    /// Units between consecutive separators, from the data end.
    consts: Vec<u64>,
    /// Units below the first separator.
    tail: u64,
}

impl Program {
    pub fn new(cells: Vec<u8>) -> Self {
        let mut marker_pos = vec![0usize];
        let mut info = vec![(0usize, 0u64)];
        let mut consts = Vec::new();
        let (mut seps, mut units, mut tail) = (0usize, 0u64, 0u64);
        for (p, &cell) in cells.iter().enumerate() {
            match cell {
                M => {
                    marker_pos.push(p);
                    info.push((seps, units));
                }
                U => units += 1,
                S => {
                    if seps == 0 {
                        tail = units;
                    } else {
                        consts.push(units);
                    }
                    seps += 1;
                    units = 0;
                }
                _ => panic!("program cells are M, U or S"),
            }
        }
        Program {
            cells,
            marker_pos,
            info,
            consts,
            tail,
        }
    }

    pub fn markers(&self) -> u64 {
        (self.marker_pos.len() - 1) as u64
    }

    /// One step, read off the cells token by token. Returns the new tail, or
    /// `None` when the system halts (or the queue is empty).
    pub fn step_tokens(&self, queue: &mut VecDeque<u64>, mut z: u64) -> Option<u64> {
        let n = queue.pop_front()?;
        if n > self.markers() {
            return None;
        }
        let cut = if n == 0 {
            0
        } else {
            self.marker_pos[n as usize]
        };
        for &cell in self.cells[..cut].iter().rev() {
            match cell {
                U => z += 1,
                S => {
                    queue.push_back(z);
                    z = 0;
                }
                _ => {}
            }
        }
        Some(z)
    }

    /// The same step from the class tables.
    pub fn step(&self, queue: &mut VecDeque<u64>, z: u64) -> Option<u64> {
        let n = queue.pop_front()?;
        if n > self.markers() {
            return None;
        }
        if n == 0 {
            return Some(z);
        }
        let (seps, units) = self.info[n as usize];
        if seps == 0 {
            return Some(z + units);
        }
        queue.push_back(z + units);
        for i in (0..seps - 1).rev() {
            queue.push_back(self.consts[i]);
        }
        Some(self.tail)
    }

    /// A number whose step changes nothing.
    fn is_null(&self, n: u64) -> bool {
        n == 0 || (n <= self.markers() && self.info[n as usize] == (0, 0))
    }

    /// Runs until the system halts, returning the number of real numbers
    /// (those that emit a separator) read before that, or gives up after
    /// `max_reads` of them. Nulls are not put in the queue, which changes
    /// nothing but the running time.
    pub fn run(&self, queue: &mut VecDeque<u64>, mut z: u64, max_reads: u64) -> Option<u64> {
        let keep: Vec<bool> = self.consts.iter().map(|&c| !self.is_null(c)).collect();
        let mut reads = 0;
        while reads < max_reads {
            let n = queue.pop_front()?;
            if n > self.markers() {
                return Some(reads);
            }
            if n == 0 {
                continue;
            }
            let (seps, units) = self.info[n as usize];
            if seps == 0 {
                z += units;
                continue;
            }
            reads += 1;
            queue.push_back(z + units);
            for i in (0..seps - 1).rev() {
                if keep[i] {
                    queue.push_back(self.consts[i]);
                }
            }
            z = self.tail;
        }
        None
    }
}

/// The automaton's local rule: the next state of a cell in state `x` whose
/// left neighbour sent the weight `y`. `None` is the halting number.
///
/// Cell states are numbered `(2 phase + symbol) * (1 + 2m) + h`, where `h` is
/// `0` (no head), `1 + q` (head in state `q`) or `1 + m + q` (the head is
/// about to step left into state `q`); then a latent blank cell, then the
/// spawner that ends the row. A weight is the sender's number plus one, and
/// `0` means that nothing was sent.
fn rule(machine: &Machine, x: usize, y: u64) -> Option<usize> {
    let m = machine.states as usize;
    let heads = 1 + 2 * m;
    let latent = 4 * heads;
    let spawner = latent + 1;
    let regular = |phase: usize, symbol: usize, h: usize| (phase * 2 + symbol) * heads + h;
    if x == spawner {
        return Some(latent);
    }
    let left = match y as usize {
        0 => None,
        l if l > latent => None,
        l => Some((
            (l - 1) / (2 * heads),
            ((l - 1) / heads) % 2,
            (l - 1) % heads,
        )),
    };
    let (phase, symbol, h) = if x == latent {
        match left {
            None => return Some(latent),
            Some((phase, _, _)) => (phase, 0, 0),
        }
    } else {
        (x / (2 * heads), (x / heads) % 2, x % heads)
    };
    let (left_symbol, left_h) = left.map_or((0, 0), |(_, s, h)| (s, h));
    let is_head = |h: usize| (1..=m).contains(&h);
    if phase == 0 {
        // The machine acts. A head stepping right is taken by the cell on its
        // right; a head stepping left stays where it is and waits for the
        // shift.
        if is_head(h) {
            return match machine.trans((h - 1) as u8, symbol as u8) {
                Action::Halt => None,
                Action::Step {
                    write,
                    dir: Dir::Left,
                    next,
                } => Some(regular(1, write as usize, 1 + m + next as usize)),
                Action::Step {
                    write,
                    dir: Dir::Right,
                    ..
                } => Some(regular(1, write as usize, 0)),
            };
        }
        if is_head(left_h) {
            if let Action::Step {
                dir: Dir::Right,
                next,
                ..
            } = machine.trans((left_h - 1) as u8, left_symbol as u8)
            {
                return Some(regular(1, symbol, 1 + next as usize));
            }
        }
        Some(regular(1, symbol, h))
    } else {
        // Every square moves one cell to the right.
        let new_h = if h > m {
            h - m
        } else if is_head(left_h) {
            left_h
        } else {
            0
        };
        Some(regular(0, left_symbol, new_h))
    }
}

/// A binary Turing machine as a nested-production program.
#[derive(Debug, Clone)]
pub struct Compiled {
    pub program: Program,
    heads: usize,
    base: u64,
    tail: u64,
    pulse: u64,
}

/// The program for `machine`.
///
/// With `R` cell states and `B = R + 1`, the cell in state `x` (numbered
/// from 1) that has received weight `y` is the number `tail + B x + y`. Its run of
/// the program holds `B x'` units below its marker, `x'` being the next
/// state, so the number it emits is `tail + B x' + (weight received)`. Below
/// the runs of each state sits one run whose length, read as an address, is a
/// pulse of weight one; every other run has a length that is a null. The
/// spawner's runs are on top, over one run whose length is the spawner itself.
pub fn compile(machine: &Machine) -> Compiled {
    assert_eq!(machine.symbols, 2, "the reduction is for binary machines");
    let heads = 1 + 2 * machine.states as usize;
    let spawner = 4 * heads + 1;
    let r = spawner as u64 + 1;
    let b = r + 1;
    let null = b * (r + 1);
    let pulse = null + 1;
    let tail = pulse + 1;
    let addr = |x: usize, y: u64| tail + b * (x as u64 + 1) + y;
    let mut cells: Vec<u8> = Vec::new();
    let mut put = |cell: u8, count: u64| cells.extend(std::iter::repeat_n(cell, count as usize));
    put(M, null);
    put(U, 1);
    put(M, pulse - null);
    put(U, tail - 1);
    let mut markers = pulse;
    for x in 0..=spawner {
        put(S, 1);
        put(U, pulse);
        if x == spawner {
            put(S, 1);
            put(U, addr(spawner, 0));
        }
        for y in 0..b {
            let units = match rule(machine, x, y) {
                None => b * (r + 1),
                Some(next) => b * (next as u64 + 1),
            };
            let n = addr(x, y);
            put(S, 1);
            put(M, n - 1 - markers);
            put(U, units);
            put(M, 1);
            put(U, null - units);
            markers = n;
        }
    }
    let program = Program::new(cells);
    assert_eq!(program.markers(), addr(spawner, r));
    assert_eq!(program.tail, tail);
    Compiled {
        program,
        heads,
        base: b,
        tail,
        pulse,
    }
}

impl Compiled {
    fn addr(&self, x: usize, y: u64) -> u64 {
        self.tail + self.base * (x as u64 + 1) + y
    }

    /// The queue and tail for the machine in `state` with its head on square
    /// `head` of `tape` (square 0 is `tape[0]`; the head may be outside).
    ///
    /// Cell `i` starts two rounds behind cell `i - 1`, so it holds the square
    /// that will have drifted into it by then: square `2 i` of the row, with
    /// square `2 i - 1` arriving as the two weights it has yet to read.
    pub fn encode(&self, tape: &[u8], head: i64, state: u8) -> (VecDeque<u64>, u64) {
        let heads = self.heads;
        let spawner = 4 * heads + 1;
        let regular =
            |phase: usize, symbol: u8, h: usize| (phase * 2 + symbol as usize) * heads + h;
        let first = tape
            .iter()
            .position(|&s| s != 0)
            .map_or(head, |p| (p as i64).min(head));
        let last = tape
            .iter()
            .rposition(|&s| s != 0)
            .map_or(head, |p| (p as i64).max(head));
        let head_cell = ((head - first + 3) / 2).max(1);
        let cells = head_cell + ((last - head + 1) / 2).max(0) + 1;
        let square = |local: i64| {
            let p = head + local - 2 * head_cell;
            if p >= 0 && (p as usize) < tape.len() {
                tape[p as usize]
            } else {
                0
            }
        };
        let edge = spawner as u64 + 1;
        let mut queue = VecDeque::new();
        for i in 1..=cells {
            let (now, next) = if i == 1 {
                (edge, edge)
            } else {
                let s = square(2 * i - 1);
                (regular(0, s, 0) as u64 + 1, regular(1, s, 0) as u64 + 1)
            };
            if i > 1 {
                queue.extend(std::iter::repeat_n(self.pulse, next as usize));
            }
            let h = if i == head_cell {
                1 + state as usize
            } else {
                0
            };
            queue.push_back(self.addr(regular(0, square(2 * i), h), now));
        }
        queue.push_back(self.addr(spawner, 0));
        (queue, self.tail + edge)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::universal::bench::Rng;
    use std::collections::HashMap;

    fn machine_halts(
        machine: &Machine,
        tape: &[u8],
        mut head: i64,
        mut state: u8,
        fuel: u64,
    ) -> Option<u64> {
        let mut cells: HashMap<i64, u8> = tape
            .iter()
            .enumerate()
            .map(|(i, &s)| (i as i64, s))
            .collect();
        for step in 0..fuel {
            match machine.trans(state, *cells.get(&head).unwrap_or(&0)) {
                Action::Halt => return Some(step),
                Action::Step { write, dir, next } => {
                    cells.insert(head, write);
                    head += if dir == Dir::Right { 1 } else { -1 };
                    state = next;
                }
            }
        }
        None
    }

    #[test]
    fn a_step_from_the_tables_is_the_step_from_the_tokens() {
        let machine = Machine::parse_standard("1RB1LB_1LA---").unwrap();
        let compiled = compile(&machine);
        let count = |tokens: bool| {
            let (mut queue, mut z) = compiled.encode(&[], 0, 0);
            let mut steps = 0u64;
            loop {
                let next = if tokens {
                    compiled.program.step_tokens(&mut queue, z)
                } else {
                    compiled.program.step(&mut queue, z)
                };
                match next {
                    Some(tail) => z = tail,
                    None => return (steps, queue),
                }
                steps += 1;
                assert!(steps < 1_000_000);
            }
        };
        assert_eq!(count(true), count(false));
    }

    #[test]
    fn busy_beavers_halt() {
        for spec in [
            "1RB1LB_1LA---",
            "1RB---_1LB0RC_1LC1LA",
            "1RB1LB_1LA0LC_---1LD_1RD0RA",
        ] {
            let machine = Machine::parse_standard(spec).unwrap();
            let compiled = compile(&machine);
            let (mut queue, z) = compiled.encode(&[], 0, 0);
            assert!(
                compiled.program.run(&mut queue, z, 1_000_000).is_some(),
                "{spec}"
            );
        }
    }

    /// Random machines with two or three states, from the blank tape and from
    /// random tapes with the head anywhere near them. A machine that halts
    /// within `STEPS` steps must make the system halt within the budget, and
    /// the system must never halt for a machine that runs on.
    #[test]
    fn random_machines_halt_exactly_when_the_system_does() {
        const STEPS: u64 = 30;
        // Round `g` reads about `g` cells, and `6 s + 4` rounds cover `s`
        // machine steps wherever the head has gone.
        let budget = (6 * STEPS + 60) * (6 * STEPS + 60);
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let (mut halted, mut running) = (0, 0);
        for _ in 0..60 {
            let states = 2 + rng.below(2) as u8;
            let table = (0..2 * states)
                .map(|_| {
                    if rng.below(6) == 0 {
                        Action::Halt
                    } else {
                        Action::Step {
                            write: rng.below(2) as u8,
                            dir: if rng.below(2) == 0 {
                                Dir::Left
                            } else {
                                Dir::Right
                            },
                            next: rng.below(states as u64) as u8,
                        }
                    }
                })
                .collect();
            let machine = Machine::new(states, 2, table).unwrap();
            let compiled = compile(&machine);
            for trial in 0..3 {
                let tape: Vec<u8> = if trial == 0 {
                    Vec::new()
                } else {
                    (0..9).map(|_| rng.below(2) as u8).collect()
                };
                let head = rng.below(11) as i64 - 1;
                let state = rng.below(states as u64) as u8;
                let want = machine_halts(&machine, &tape, head, state, 20_000);
                let (mut queue, z) = compiled.encode(&tape, head, state);
                let got = compiled.program.run(&mut queue, z, budget);
                match want {
                    Some(steps) if steps <= STEPS => {
                        assert!(got.is_some(), "missed a halt after {steps} steps: {machine:?} {tape:?} {head} {state}");
                        halted += 1;
                    }
                    Some(_) => {}
                    None => {
                        assert!(
                            got.is_none(),
                            "halted on a machine that runs on: {machine:?} {tape:?} {head} {state}"
                        );
                        running += 1;
                    }
                }
            }
        }
        assert!(
            halted >= 20 && running >= 20,
            "{halted} halting and {running} running cases"
        );
    }
}
