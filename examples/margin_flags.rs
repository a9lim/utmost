//! The raw `Margin` test of `structure.rs`, one line per machine.
//!
//! ```bash
//! cargo run --release --example margin_flags -- machines.txt
//! ```
//!
//! `structure.rs` puts a machine in the first case it satisfies. To compare
//! the Lean test of `lean/Utmost/Margin.lean` with it, the test is needed on
//! its own. This prints, for every machine in the file (first tab-separated
//! field of each line), two letters `0`/`1`: whether the set of words closes
//! on the right, and on the left. The machine is in the family when both do.
//! The functions are copies of those in `structure.rs`, and the bounds are
//! read from the same environment variables.

use std::env;
use std::fs;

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

/// How a visit to the cells beyond the input ends.
#[derive(Clone)]
#[allow(dead_code)]
enum Visit {
    /// The machine halts out there.
    Halts,
    /// It never comes back and never halts: a configuration repeats, or
    /// repeats shifted outward over cells it has not touched in between.
    Never,
    /// It comes back onto the input in this state, leaving this word.
    Returns(usize, Vec<u8>),
    /// None of these within the bounds of the search.
    Unknown,
}

/// Bounds for following visits beyond the input.
#[derive(Clone, Copy)]
struct MarginCaps {
    words: usize,
    cells: usize,
    steps: usize,
}

fn margin_caps() -> MarginCaps {
    let get = |name: &str, default: usize| {
        std::env::var(name)
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(default)
    };
    MarginCaps {
        words: get("MARGIN_WORDS", 64),
        cells: get("MARGIN_CELLS", 32),
        steps: get("MARGIN_STEPS", 4096),
    }
}

/// The instruction for each state and symbol.
fn lookup(
    k: usize,
    symbols: usize,
    st: &[(usize, usize, usize, Dir, usize)],
) -> Vec<Option<(usize, Dir, usize)>> {
    let mut tr = vec![None; k * symbols];
    for &(q, s, w, d, r) in st {
        tr[q * symbols + s] = Some((w, d, r));
    }
    tr
}

/// One visit beyond the input on the side `dir`.
///
/// `word` is what the cells beyond the input hold, nearest first, with
/// blanks after it. The head starts on the first of them in state `q` and is
/// followed until it steps back onto the input, halts, or is seen never to
/// do either. What it does until then depends on nothing else.
///
/// "Never" is one of two things. A configuration repeats. Or the head stands
/// on a cell it has not visited before, beyond everything written, in a
/// state it was in at an earlier such moment, and the cells between the
/// innermost cell visited since then and the head hold what the same stretch
/// held then: the run from the earlier moment repeats shifted outward, for
/// ever, without reaching further in.
fn margin_visit(
    symbols: usize,
    tr: &[Option<(usize, Dir, usize)>],
    dir: Dir,
    q0: usize,
    word: &[u8],
    caps: MarginCaps,
) -> Visit {
    let mut tape: Vec<u8> = word.to_vec();
    let mut p = 0usize;
    let mut q = q0;
    // Cells from `fresh` on are blank and have not been visited.
    let mut fresh = word.len();
    // Earlier moments on a fresh cell: state, position, the tape before the
    // position, and the innermost cell visited since.
    let mut records: Vec<(usize, usize, Vec<u8>, usize)> = Vec::new();
    // A saved configuration, renewed at steps 1, 2, 4, 8, …
    let mut saved: (usize, usize, Vec<u8>) = (q, p, tape.clone());
    let mut save_at = 1usize;
    let trimmed = |t: &[u8]| -> usize { t.iter().rposition(|&x| x != 0).map_or(0, |i| i + 1) };
    for step in 0..caps.steps {
        if p >= tape.len() {
            tape.push(0);
        }
        if tape.len() > caps.cells {
            return Visit::Unknown;
        }
        for r in records.iter_mut() {
            if p < r.3 {
                r.3 = p;
            }
        }
        if p >= fresh {
            for r in &records {
                if r.0 == q {
                    let d = p - r.1;
                    if r.2[r.3..r.1] == tape[r.3 + d..p] {
                        return Visit::Never;
                    }
                }
            }
            if records.len() < 48 {
                records.push((q, p, tape[..p].to_vec(), p));
            }
            fresh = p + 1;
        }
        if step > 0 && saved.0 == q && saved.1 == p {
            let (a, b) = (trimmed(&saved.2), trimmed(&tape));
            if a == b && saved.2[..a] == tape[..b] {
                return Visit::Never;
            }
        }
        if step == save_at {
            saved = (q, p, tape.clone());
            save_at *= 2;
        }
        let Some((w, d, r)) = tr[q * symbols + tape[p] as usize] else {
            return Visit::Halts;
        };
        tape[p] = w as u8;
        q = r;
        if d == dir {
            p += 1;
        } else if p == 0 {
            let n = trimmed(&tape);
            tape.truncate(n);
            return Visit::Returns(q, tape);
        } else {
            p -= 1;
        }
    }
    Visit::Unknown
}

/// The words the cells beyond the input on the side `dir` can ever hold while
/// the head is not among them, if they are finitely many.
///
/// The least set that has the empty word and, with a word, what any visit to
/// it leaves on coming back, from every state an instruction moving toward
/// `dir` leads to. `None` if the set outgrows the bounds or a visit is not
/// resolved. Otherwise the number of words, the longest, and whether any
/// visit comes back at all.
fn margin(
    k: usize,
    symbols: usize,
    st: &[(usize, usize, usize, Dir, usize)],
    dir: Dir,
    caps: MarginCaps,
) -> Option<(usize, usize, bool)> {
    let tr = lookup(k, symbols, st);
    let entries: Vec<usize> = (0..k)
        .filter(|&q| st.iter().any(|x| x.3 == dir && x.4 == q))
        .collect();
    let mut words: Vec<Vec<u8>> = vec![Vec::new()];
    let mut longest = 0;
    let mut back = false;
    let mut i = 0;
    while i < words.len() {
        for &q in &entries {
            match margin_visit(symbols, &tr, dir, q, &words[i], caps) {
                Visit::Unknown => return None,
                Visit::Returns(_, w) => {
                    back = true;
                    if !words.contains(&w) {
                        if words.len() == caps.words {
                            return None;
                        }
                        longest = longest.max(w.len());
                        words.push(w);
                    }
                }
                Visit::Halts | Visit::Never => {}
            }
        }
        i += 1;
    }
    Some((words.len(), longest, back))
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let path = args.first().expect("usage: margin_flags FILE");
    let text = fs::read_to_string(path).expect("read list");
    let caps = margin_caps();
    for line in text.lines() {
        let spec = line.split('\t').next().unwrap_or("").trim();
        let Ok(machine) = Machine::parse_standard(spec) else {
            continue;
        };
        let k = machine.states as usize;
        let symbols = machine.symbols as usize;
        let st = steps(&machine);
        let right = margin(k, symbols, &st, Dir::Right, caps).is_some();
        let left = margin(k, symbols, &st, Dir::Left, caps).is_some();
        let b = |x: bool| if x { '1' } else { '0' };
        println!("{spec}\t{}{}", b(right), b(left));
    }
}
