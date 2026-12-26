//! The test of `lean/Utmost/OneTurn.lean`, from Rust, one line per machine.
//!
//! ```bash
//! cargo run --release --example oneturn_flags -- machines.txt
//! cargo run --release --example oneturn_flags -- --all 3 2
//! cargo run --release --example oneturn_flags -- --random 4 2 200000 [SEED]
//! ```
//!
//! For every machine of the list (first tab-separated field of each line),
//! of the class (every orbit representative the enumerator yields, with or
//! without a halting transition, connected or not), or of a random sample of
//! tables, this prints five letters.
//!
//! 1. The test `OneTurn` of `examples/structure.rs` on its own: two symbols
//!    and a single instruction in one direction.
//! 2. The test of `Utmost.OneTurn.family` (`oneB M || oneB M.reflect`): two
//!    symbols, a single instruction in one direction, and that instruction
//!    not a loop `(q, 0) -> (1, d, q)` with `(q, 1)` writing `0`.
//! 3. The test `leftB M || leftB M.reflect` of the same file, the shape it
//!    has an argument of its own for: the single instruction is a loop that
//!    reads `1` and writes `1`.
//! 4. The test `turnB M || turnB M.reflect`, the shape of
//!    `lean/Utmost/TurnLoop.lean`: the single instruction is a loop that
//!    reads `0` and writes `1`, and the same state on a `1` halts or writes
//!    `1`.
//! 5. The shape of the single instruction `(q, a) -> (b, d, q')`, for the
//!    direction `d` that has one (left, if both have): `S` if `q' != q`, `P`
//!    if it is a loop that writes `0`, `B` if it is a loop reading and
//!    writing `1`; if it is a loop reading `0` and writing `1`, `A` when
//!    `(q, 1)` halts or writes `1` and `a` when it writes `0`; `-` if the
//!    first letter is `0`.
//!
//! `decidability/open4x2/OneTurnFlags.lean` prints the second, third and
//! fourth letters from the Lean tests, so the two can be compared; the
//! recipe is in its header. Half
//! of a random sample is uniform over tables; in the other half every
//! instruction moves
//! one way except with probability `1 / (states * symbols)`, so that tables
//! with a single instruction in one direction are common.

use std::env;
use std::fs;
use std::io::Write;

use utmost::enumerate::{Enumerator, Table};
use utmost::tm::{Action, Dir, Machine};

/// The table as a list of `(state, symbol, write, dir, next)`.
fn steps(m: &Machine) -> Vec<(usize, usize, usize, Dir, usize)> {
    let mut out = Vec::new();
    for q in 0..m.states {
        for s in 0..m.symbols {
            if let Action::Step { write, dir, next } = m.trans(q, s) {
                out.push((q as usize, s as usize, write as usize, dir, next as usize));
            }
        }
    }
    out
}

/// The single instruction moving in direction `dir`, if there is exactly one.
fn single(
    st: &[(usize, usize, usize, Dir, usize)],
    dir: Dir,
) -> Option<(usize, usize, usize, Dir, usize)> {
    let mut it = st.iter().filter(|x| x.3 == dir);
    let first = it.next()?;
    if it.next().is_some() {
        return None;
    }
    Some(*first)
}

/// `leftB` on one side: the only instruction moving in direction `dir` is
/// `(q, 1) -> (1, dir, q)`.
fn loop_on_one(st: &[(usize, usize, usize, Dir, usize)], dir: Dir) -> bool {
    matches!(single(st, dir), Some((q, 1, 1, _, r)) if q == r)
}

/// The instruction of state `q` on a `1` halts or writes `1`.
fn turn_keeps(st: &[(usize, usize, usize, Dir, usize)], q: usize) -> bool {
    st.iter().all(|x| !(x.0 == q && x.1 == 1) || x.2 == 1)
}

/// `turnB` on one side: the only instruction moving in direction `dir` is
/// `(q, 0) -> (1, dir, q)`, and `(q, 1)` halts or writes `1`.
fn loop_on_zero(st: &[(usize, usize, usize, Dir, usize)], dir: Dir) -> bool {
    matches!(single(st, dir), Some((q, 0, 1, _, r)) if q == r && turn_keeps(st, q))
}

/// `oneB` on one side: there is exactly one instruction moving in direction
/// `dir`, and it is not `(q, 0) -> (1, dir, q)` with `(q, 1)` writing `0`.
fn one(st: &[(usize, usize, usize, Dir, usize)], dir: Dir) -> bool {
    match single(st, dir) {
        Some((q, a, b, _, r)) => !(q == r && a == 0 && b == 1) || turn_keeps(st, q),
        None => false,
    }
}

fn shape(st: &[(usize, usize, usize, Dir, usize)], x: (usize, usize, usize, Dir, usize)) -> char {
    let (q, a, b, _, r) = x;
    if q != r {
        'S'
    } else if b == 0 {
        'P'
    } else if a == 1 {
        'B'
    } else if turn_keeps(st, q) {
        'A'
    } else {
        'a'
    }
}

fn flags(machine: &Machine) -> String {
    let st = steps(machine);
    let two = machine.symbols == 2;
    let left = single(&st, Dir::Left);
    let right = single(&st, Dir::Right);
    let tool = two && (left.is_some() || right.is_some());
    let lean = two && (one(&st, Dir::Left) || one(&st, Dir::Right));
    let lp = two && (loop_on_one(&st, Dir::Left) || loop_on_one(&st, Dir::Right));
    let lz = two && (loop_on_zero(&st, Dir::Left) || loop_on_zero(&st, Dir::Right));
    let sh = if !tool {
        '-'
    } else {
        shape(&st, left.or(right).unwrap())
    };
    let b = |x: bool| if x { '1' } else { '0' };
    format!("{}{}{}{}{}", b(tool), b(lean), b(lp), b(lz), sh)
}

/// A small generator, so that the sample needs no dependency.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 11) % n
    }
}

fn random_spec(rng: &mut Rng, m: u64, n: u64, biased: bool) -> String {
    let toward = if rng.below(2) == 0 { 'L' } else { 'R' };
    let other = if toward == 'L' { 'R' } else { 'L' };
    let mut rows = Vec::new();
    for _ in 0..m {
        let mut row = String::new();
        for _ in 0..n {
            if rng.below(2 * m * n + 1) == 0 {
                row.push_str("---");
                continue;
            }
            let dir = if biased {
                if rng.below(m * n) == 0 {
                    other
                } else {
                    toward
                }
            } else if rng.below(2) == 0 {
                'L'
            } else {
                'R'
            };
            row.push((b'0' + rng.below(n) as u8) as char);
            row.push(dir);
            row.push((b'A' + rng.below(m) as u8) as char);
        }
        rows.push(row);
    }
    rows.join("_")
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    let num = |i: usize| -> u64 { args.get(i).and_then(|s| s.parse().ok()).expect("number") };
    match args.first().map(String::as_str) {
        Some("--all") => {
            let en = Enumerator::new(num(1) as u8, num(2) as u8);
            for prefix in en.prefixes(3) {
                en.for_each(&prefix, &mut |t: &Table| {
                    let machine = t.to_machine();
                    writeln!(out, "{}\t{}", machine.format_standard(), flags(&machine))
                        .expect("write");
                });
            }
        }
        Some("--random") => {
            let (m, n, count) = (num(1), num(2), num(3));
            let seed = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(1u64);
            let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
            for i in 0..count {
                let spec = random_spec(&mut rng, m, n, i % 2 == 1);
                let machine = Machine::parse_standard(&spec).expect("parse");
                writeln!(out, "{spec}\t{}", flags(&machine)).expect("write");
            }
        }
        Some(path) => {
            let text = fs::read_to_string(path).expect("read list");
            for line in text.lines() {
                let spec = line.split('\t').next().unwrap_or("").trim();
                let Ok(machine) = Machine::parse_standard(spec) else {
                    continue;
                };
                writeln!(out, "{spec}\t{}", flags(&machine)).expect("write");
            }
        }
        None => panic!("usage: oneturn_flags FILE | --all M N | --random M N COUNT [SEED]"),
    }
}
