//! The `Sweep` test of `decidability/targets/4x2-structure.md`, section 23.
//!
//! ```bash
//! cargo run --release --example multipliers -- core_4x2.txt [--out FILE] [--show SPEC]
//! ```
//!
//! Reads binary machines, one per line (first tab-separated field), and for
//! each side of each machine builds a table of what the cells beyond the
//! input can hold and what a visit to them does:
//!
//! - `Fin`: finitely many words (the `Margin` side of section 10);
//! - `Sweep`: finitely many words and finitely many *blocks*, a block being
//!   all words `x u^n y` with `n·|u| ≥ LM` cells and `n·|u|` in one residue
//!   class modulo `MC`. For every block and every entering state the table
//!   holds one run, on the shortest word of the class with at least `LV`
//!   cells, together with two cuts of the periodic part, `MC` cells apart,
//!   at which the head crosses in the same states in the same order. The
//!   stretch between two such cuts can be repeated any number of times and
//!   the run stays a run (section 23.3), so the one run is a proof for the
//!   whole class: the visit ends the same way and changes the length of the
//!   periodic part by the same number of cells.
//! - otherwise the reason the table could not be built. `NoCut` is the
//!   signature of a multiplier: some visit crosses every cut of the block a
//!   different number of times.
//!
//! Nothing but the runs is trusted, and each is replayed here. The argument
//! that a machine with one `Fin` side and one `Sweep` side is decided is in
//! the note, not here.

use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs;
use std::thread;

use utmost::tm::{Action, Dir, Machine};

/// Cells: the modulus of a block's length, the least length of a block, and
/// the least length a rule is checked from.
const MC: usize = 12;
const LM: usize = 36;
const LV: usize = 24;
const MAX_AFFIX: usize = 4;
const MAX_WORDS: usize = 400;
const MAX_BLOCKS: usize = 600;
const MAX_CELLS: usize = 72;
const STEPS: usize = 60_000;

/// `[q * 2 + s]`: write, move (`true` is away from the input), next state.
type Tr = Vec<Option<(u8, bool, u8)>>;

fn table(m: &Machine, outward: Dir) -> Tr {
    let mut tr = Vec::new();
    for q in 0..m.states {
        for s in 0..2u8 {
            tr.push(match m.trans(q, s) {
                Action::Step { write, dir, next } => Some((write, dir == outward, next)),
                Action::Halt => None,
            });
        }
    }
    tr
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum End {
    Halt,
    Never,
    Back(u8, Vec<u8>),
    Unknown,
}

struct Run {
    end: End,
    /// For each cut `i` (between cells `i - 1` and `i`), the states in which
    /// the head crossed it, with the direction.
    cross: Vec<Vec<(u8, bool)>>,
    /// In a run that never comes back: the cells the head stays within
    /// from the moment that is known.
    range: (usize, usize),
}

/// One visit: the head on cell 0 of `word` in state `q`, blanks beyond.
fn visit(tr: &Tr, q: u8, word: &[u8], record: bool) -> Run {
    let mut tape: Vec<u8> = word.to_vec();
    tape.resize(word.len() + 8, 0);
    let mut cross: Vec<Vec<(u8, bool)>> = Vec::new();
    let (mut q, mut pos) = (q, 0usize);
    let mut fresh = word.len(); // cells from here on were never visited or written
                                // Per state: the last moment the head stood on a fresh cell in it.
    let mut marks: Vec<Option<(usize, Vec<u8>, usize)>> = vec![None; tr.len() / 2];
    // A configuration kept from an earlier step, to see one come round again,
    // and the cells the head has been on since.
    let mut kept: (u8, usize, Vec<u8>) = (q, 0, tape.clone());
    let (mut lo, mut hi, mut renew) = (0usize, 0usize, 16usize);
    for step in 0..STEPS {
        if step > 0 && q == kept.0 && pos == kept.1 {
            let n = kept.2.len().min(tape.len());
            if kept.2[..n] == tape[..n] && kept.2[n..].iter().chain(&tape[n..]).all(|&c| c == 0) {
                return Run {
                    end: End::Never,
                    cross,
                    range: (lo, hi),
                };
            }
        }
        if step == renew {
            kept = (q, pos, tape.clone());
            (lo, hi, renew) = (pos, pos, renew * 2);
        }
        lo = lo.min(pos);
        hi = hi.max(pos);
        if pos + 2 >= tape.len() {
            tape.resize(tape.len() * 2, 0);
        }
        if pos >= fresh {
            // On a fresh cell: everything from here outward is blank.
            if let Some((then, old, inner)) = &marks[q as usize] {
                let d = pos - then;
                if *inner + d <= pos && tape[inner + d..pos] == old[*inner..*then] {
                    return Run {
                        end: End::Never,
                        cross,
                        range: (*inner + d, usize::MAX),
                    };
                }
            }
            marks[q as usize] = Some((pos, tape[..pos].to_vec(), pos));
            fresh = pos + 1;
        }
        for mark in marks.iter_mut().flatten() {
            if pos < mark.2 {
                mark.2 = pos;
            }
        }
        let Some((w, out, next)) = tr[q as usize * 2 + tape[pos] as usize] else {
            return Run {
                end: End::Halt,
                cross,
                range: (0, 0),
            };
        };
        tape[pos] = w;
        q = next;
        if out {
            pos += 1;
            if record {
                if cross.len() <= pos {
                    cross.resize(pos + 1, Vec::new());
                }
                cross[pos].push((q, true));
            }
        } else {
            if pos == 0 {
                while tape.last() == Some(&0) {
                    tape.pop();
                }
                return Run {
                    end: End::Back(q, tape),
                    cross,
                    range: (0, 0),
                };
            }
            if record {
                if cross.len() <= pos {
                    cross.resize(pos + 1, Vec::new());
                }
                cross[pos].push((q, false));
            }
            pos -= 1;
        }
    }
    Run {
        end: End::Unknown,
        cross,
        range: (0, 0),
    }
}

const UNITS: [&[u8]; 10] = [
    &[1],
    &[0, 1],
    &[1, 0],
    &[0, 0, 1],
    &[0, 1, 0],
    &[1, 0, 0],
    &[0, 1, 1],
    &[1, 0, 1],
    &[1, 1, 0],
    &[0],
];

/// The longest periodic stretch of `w`: where it starts, its unit, how many
/// units. Shorter units and earlier starts win ties.
fn split(w: &[u8]) -> (usize, &'static [u8], usize) {
    let mut best = (0usize, UNITS[0], 0usize);
    for u in UNITS {
        let mut i = 0;
        while i + u.len() <= w.len() {
            let mut n = 0;
            while i + (n + 1) * u.len() <= w.len()
                && w[i + n * u.len()..i + (n + 1) * u.len()] == *u
            {
                n += 1;
            }
            if n * u.len() > best.2 * best.1.len() {
                best = (i, u, n);
            }
            i += if n > 0 { n * u.len() } else { 1 };
        }
    }
    best
}

/// A block: the words `x u^n y` with `n·|u| ≥ LM` and `n·|u| ≡ r (mod MC)`.
type Block = (Vec<u8>, &'static [u8], Vec<u8>, usize);

fn word_of(b: &Block, cells: usize) -> Vec<u8> {
    let mut w = b.0.clone();
    for _ in 0..cells / b.1.len() {
        w.extend_from_slice(b.1);
    }
    w.extend_from_slice(&b.2);
    w
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Side {
    Fin(usize),
    /// Words, blocks, and whether some visit to a block comes back.
    Sweep(usize, usize),
    NoCut,
    Unknown,
    TooMany,
    BadShape,
}

fn side(tr: &Tr, show: bool) -> Side {
    let states = tr.len() / 2;
    let enter: Vec<u8> = (0..states as u8)
        .filter(|&q| tr.iter().flatten().any(|&(_, out, next)| out && next == q))
        .collect();
    let mut words: HashSet<Vec<u8>> = HashSet::new();
    let mut blocks: HashSet<Block> = HashSet::new();
    let mut queue: VecDeque<Result<Vec<u8>, Block>> = VecDeque::new();
    // Files a word under its block if it has one, as itself if not.
    let add = |w: Vec<u8>,
               words: &mut HashSet<Vec<u8>>,
               blocks: &mut HashSet<Block>,
               queue: &mut VecDeque<Result<Vec<u8>, Block>>|
     -> bool {
        let (i, u, n) = split(&w);
        let cells = n * u.len();
        let rest = w.len() - i - cells;
        if cells >= LM && i <= MAX_AFFIX && rest <= MAX_AFFIX {
            let b: Block = (w[..i].to_vec(), u, w[i + cells..].to_vec(), cells % MC);
            if blocks.insert(b.clone()) {
                queue.push_back(Err(b));
            }
            return blocks.len() <= MAX_BLOCKS;
        }
        if w.len() > MAX_CELLS {
            return false;
        }
        if words.insert(w.clone()) {
            queue.push_back(Ok(w));
        }
        words.len() <= MAX_WORDS
    };
    add(Vec::new(), &mut words, &mut blocks, &mut queue);
    while let Some(item) = queue.pop_front() {
        match item {
            Ok(w) => {
                for &q in &enter {
                    match visit(tr, q, &w, false).end {
                        End::Unknown => return Side::Unknown,
                        End::Back(_, out) => {
                            if !add(out, &mut words, &mut blocks, &mut queue) {
                                return Side::TooMany;
                            }
                        }
                        _ => {}
                    }
                }
            }
            Err(b) => {
                let unit = b.1.len();
                let mut cells = LV + (b.3 + MC - LV % MC) % MC;
                if !cells.is_multiple_of(unit) {
                    return Side::BadShape;
                }
                for &q in &enter {
                    let w = word_of(&b, cells);
                    let run = visit(tr, q, &w, true);
                    if run.end == End::Unknown {
                        return Side::Unknown;
                    }
                    // Two cuts of the periodic part, MC cells apart, crossed alike.
                    let empty = Vec::new();
                    let at = |i: usize| run.cross.get(i).unwrap_or(&empty);
                    let (lo, hi) = (b.0.len(), b.0.len() + cells);
                    let mut cut = None;
                    for b1 in lo.max(1)..=hi - MC {
                        if at(b1) == at(b1 + MC)
                            && (run.end != End::Never || b1 + MC <= run.range.0 || b1 > run.range.1)
                        {
                            cut = Some(b1);
                            break;
                        }
                    }
                    let Some(b1) = cut else {
                        if show {
                            println!("  no cut: state {} on {:?}", (b'A' + q) as char, b);
                        }
                        return Side::NoCut;
                    };
                    if check_rules() {
                        // Not part of the table: the rule against plain runs on
                        // longer words of the class.
                        for k in [1usize, 2, 5] {
                            let long = visit(tr, q, &word_of(&b, cells + k * MC), false).end;
                            let same = match (&run.end, &long) {
                                (End::Back(s1, w1), End::Back(s2, w2)) => {
                                    let (i1, u1, n1) = split(w1);
                                    let (i2, u2, n2) = split(w2);
                                    s1 == s2
                                        && u1 == u2
                                        && w1[..i1] == w2[..i2]
                                        && w1[i1 + n1 * u1.len()..] == w2[i2 + n2 * u2.len()..]
                                        && n2 * u2.len() == n1 * u1.len() + k * MC
                                }
                                (x, y) => x == y,
                            };
                            if !same {
                                MISMATCHES.with(|c| c.set(c.get() + 1));
                                if show {
                                    println!(
                                        "MISMATCH state {} block {:?} +{}",
                                        (b'A' + q) as char,
                                        b,
                                        k * MC
                                    );
                                }
                            }
                        }
                    }
                    if let End::Back(q2, out) = &run.end {
                        let (i, u2, n2) = split(out);
                        let cells2 = n2 * u2.len();
                        let rest = out.len() - i - cells2;
                        if !MC.is_multiple_of(u2.len())
                            || i > b1
                            || b1 + MC > i + cells2
                            || i > MAX_AFFIX
                            || rest > MAX_AFFIX
                        {
                            return Side::BadShape;
                        }
                        if show {
                            println!(
                                "  {} {:?} {:?}^({} mod {MC}) {:?} -> {} {:?} {:?}^(n{:+}) {:?}",
                                (b'A' + q) as char,
                                b.0,
                                b.1,
                                b.3,
                                b.2,
                                (b'A' + q2) as char,
                                &out[..i],
                                u2,
                                cells2 as i64 - cells as i64,
                                &out[i + cells2..]
                            );
                        }
                        // The rule holds from `cells` up in steps of MC. A block
                        // starts at LM cells; where the answer is shorter than
                        // that it is filed as a word.
                        let mut len = LM + (b.3 + MC - LM % MC) % MC;
                        loop {
                            let len2 = len + cells2 - cells;
                            if len2 >= LM {
                                let nb: Block =
                                    (out[..i].to_vec(), u2, out[i + cells2..].to_vec(), len2 % MC);
                                if blocks.insert(nb.clone()) {
                                    queue.push_back(Err(nb));
                                }
                                if blocks.len() > MAX_BLOCKS {
                                    return Side::TooMany;
                                }
                                break;
                            }
                            let End::Back(_, small) = visit(tr, q, &word_of(&b, len), false).end
                            else {
                                return Side::BadShape;
                            };
                            if !add(small, &mut words, &mut blocks, &mut queue) {
                                return Side::TooMany;
                            }
                            len += MC;
                        }
                    } else if show {
                        println!(
                            "  {} {:?} {:?}^({} mod {MC}) {:?} -> {:?}",
                            (b'A' + q) as char,
                            b.0,
                            b.1,
                            b.3,
                            b.2,
                            run.end
                        );
                    }
                    cells = LV + (b.3 + MC - LV % MC) % MC;
                }
            }
        }
    }
    if blocks.is_empty() {
        Side::Fin(words.len())
    } else {
        Side::Sweep(words.len(), blocks.len())
    }
}

thread_local! {
    static MISMATCHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// `CHECK=1` in the environment: replay every block rule on longer words.
fn check_rules() -> bool {
    env::var("CHECK").is_ok()
}

fn kind(s: &Side) -> &'static str {
    match s {
        Side::Fin(1) => "Blank",
        Side::Fin(_) => "Fin",
        Side::Sweep(..) => "Sweep",
        Side::NoCut => "NoCut",
        Side::Unknown => "Unknown",
        Side::TooMany => "TooMany",
        Side::BadShape => "BadShape",
    }
}

fn classify(spec: &str, show: bool) -> Option<(Side, Side)> {
    let m = Machine::parse_standard(spec).ok()?;
    if m.symbols != 2 {
        return None;
    }
    let mut sides = Vec::new();
    for (name, dir) in [("left", Dir::Left), ("right", Dir::Right)] {
        if show {
            println!("{name} side of {spec}");
        }
        MISMATCHES.with(|c| c.set(0));
        let s = side(&table(&m, dir), show);
        let bad = MISMATCHES.with(|c| c.get());
        if bad > 0 && matches!(s, Side::Sweep(..)) {
            println!("MISMATCH\t{spec}\t{name}\t{bad}");
        }
        sides.push(s);
    }
    let r = sides.pop()?;
    let l = sides.pop()?;
    Some((l, r))
}

/// Whether some run of `k` instructions can end in a state and on a symbol
/// that halt. The run is followed on cells of which only those written
/// inside the run are known; an instruction must read what its cell is known
/// to hold, and a cell not written inside the run may hold anything.
fn halt_after(m: &Machine, k: usize) -> bool {
    fn go(m: &Machine, q: u8, pos: i32, known: &mut Vec<(i32, u8)>, left: usize) -> bool {
        let here = known.iter().rev().find(|c| c.0 == pos).map(|c| c.1);
        if left == 0 {
            return (0..m.symbols)
                .any(|s| here.is_none_or(|h| h == s) && m.trans(q, s) == Action::Halt);
        }
        for s in 0..m.symbols {
            if here.is_some_and(|h| h != s) {
                continue;
            }
            if let Action::Step { write, dir, next } = m.trans(q, s) {
                known.push((pos, write));
                let found = go(
                    m,
                    next,
                    if dir == Dir::Right { pos + 1 } else { pos - 1 },
                    known,
                    left - 1,
                );
                known.pop();
                if found {
                    return true;
                }
            }
        }
        false
    }
    (0..m.states).any(|q| go(m, q, 0, &mut Vec::new(), k))
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let flag = |name: &str| {
        args.iter()
            .position(|a| a == name)
            .and_then(|i| args.get(i + 1))
            .cloned()
    };
    if let Some(depth) = flag("--dead") {
        // The least k up to the given depth after which no run can halt.
        let depth: usize = depth.parse().expect("a depth");
        let text =
            fs::read_to_string(args.first().expect("a file of machines")).expect("read list");
        let mut count = vec![0usize; depth + 1];
        let mut lines = String::new();
        for line in text.lines() {
            let spec = line.split('\t').next().unwrap_or("").trim();
            let Ok(m) = Machine::parse_standard(spec) else {
                continue;
            };
            if let Some(k) = (1..=depth).find(|&k| !halt_after(&m, k)) {
                count[k] += 1;
                lines.push_str(&format!("{spec}\t{k}\n"));
            }
        }
        for (k, n) in count.iter().enumerate().skip(1) {
            println!("no halt after {k} instructions, and not fewer: {n}");
        }
        println!("in all: {}", count.iter().sum::<usize>());
        if let Some(out) = flag("--out") {
            fs::write(&out, lines).expect("write");
        }
        return;
    }
    if let Some(spec) = flag("--show") {
        let (l, r) = classify(&spec, true).expect("a binary machine");
        println!("{spec}\t{l:?}\t{r:?}");
        return;
    }
    let path = args.first().expect("a file of machines");
    let text = fs::read_to_string(path).expect("read list");
    let specs: Vec<&str> = text
        .lines()
        .map(|l| l.split('\t').next().unwrap_or("").trim())
        .collect();
    let threads = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(8);
    let chunk = specs.len().div_ceil(threads).max(1);
    let results: Vec<Vec<(String, Side, Side)>> = thread::scope(|scope| {
        let handles: Vec<_> = specs
            .chunks(chunk)
            .map(|part| {
                scope.spawn(move || {
                    part.iter()
                        .filter_map(|s| classify(s, false).map(|(l, r)| (s.to_string(), l, r)))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut tally: HashMap<(&str, &str), usize> = HashMap::new();
    let mut lines = String::new();
    let mut total = 0;
    for (spec, l, r) in results.iter().flatten() {
        let (a, b) = (kind(l), kind(r));
        *tally
            .entry(if a <= b { (a, b) } else { (b, a) })
            .or_default() += 1;
        lines.push_str(&format!("{spec}\t{a}\t{b}\n"));
        total += 1;
    }
    let mut rows: Vec<_> = tally.into_iter().collect();
    rows.sort_by_key(|r| std::cmp::Reverse(r.1));
    println!("{total} machines, by the two sides");
    for ((a, b), n) in rows {
        println!("{n:8}  {a} / {b}");
    }
    if let Some(out) = flag("--out") {
        fs::write(&out, lines).expect("write");
    }
}
