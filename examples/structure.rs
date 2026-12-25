//! Count the orbit representatives of a class by structure.
//!
//! ```bash
//! cargo run --release --example structure -- 4 2
//! cargo run --release --example structure -- 4 2 --core core_4x2.txt
//! cargo run --release --example structure -- 4 2 --list machines.tsv
//! ```
//!
//! Every representative with a halting transition is put in the first case of
//! the tree in `decidability/targets/4x2-structure.md` that it satisfies, and
//! the cases are counted. Each case is a syntactic property of the table; the
//! arguments that a case is decidable are in that note and in
//! `lean/Utmost/Reduce.lean`, not here. With `--core FILE` the machines no
//! case takes are written out, one per line. `--depth N` sets how many
//! instructions of history the `Sustained` case follows (default 3; 0 turns
//! the case off). `--list FILE` names the case of each machine in a file
//! (first tab-separated field of each line) instead of counting a class.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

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

/// Strongly connected components of the state graph, as a component index per
/// state, numbered so that every edge goes to an equal or larger index.
fn components(k: usize, st: &[(usize, usize, usize, Dir, usize)]) -> Vec<usize> {
    let mut reach = vec![vec![false; k]; k];
    for q in 0..k {
        reach[q][q] = true;
    }
    for &(q, _, _, _, r) in st {
        reach[q][r] = true;
    }
    for mid in 0..k {
        for a in 0..k {
            for b in 0..k {
                if reach[a][mid] && reach[mid][b] {
                    reach[a][b] = true;
                }
            }
        }
    }
    // A component is earlier the more states it reaches.
    let weight: Vec<usize> = (0..k)
        .map(|q| reach[q].iter().filter(|&&b| b).count())
        .collect();
    let mut comp = vec![usize::MAX; k];
    let mut order: Vec<usize> = (0..k).collect();
    order.sort_by_key(|&q| std::cmp::Reverse(weight[q]));
    let mut next = 0;
    for &q in &order {
        if comp[q] != usize::MAX {
            continue;
        }
        for r in 0..k {
            if reach[q][r] && reach[r][q] {
                comp[r] = next;
            }
        }
        next += 1;
    }
    comp
}

/// Whether the instructions `st`, as edges weighted `+1` for `dir` and `-1`
/// for the other direction, contain a cycle of positive weight.
fn has_cycle_toward(k: usize, st: &[(usize, usize, usize, Dir, usize)], dir: Dir) -> bool {
    const NONE: i32 = i32::MIN / 4;
    let mut best = vec![vec![NONE; k]; k];
    for &(q, _, _, d, r) in st {
        let w = if d == dir { 1 } else { -1 };
        best[q][r] = best[q][r].max(w);
    }
    // Longest walks of bounded length: a positive cycle shows on the diagonal
    // within `k` rounds.
    for _ in 0..k {
        let prev = best.clone();
        for a in 0..k {
            for b in 0..k {
                for c in 0..k {
                    if prev[a][c] != NONE && prev[c][b] != NONE {
                        best[a][b] = best[a][b].max(prev[a][c] + prev[c][b]);
                    }
                }
            }
        }
        if (0..k).any(|q| best[q][q] > 0) {
            return true;
        }
    }
    false
}


/// What a visit past the written part of the tape does, on the side `dir`,
/// if that is the same whatever the tape holds elsewhere.
///
/// When the head steps past the last non-blank cell on that side it stands on
/// blanks with blanks beyond, in a state some instruction moving toward `dir`
/// leads to. While it keeps moving toward `dir` it reads blanks, so its states
/// follow the blank instructions alone: if they repeat it never comes back,
/// whatever it writes. If it turns, it must have written only blanks so far,
/// and must write only blanks from then on; then it still reads only blanks,
/// until it halts, comes back, or has shown every state it will ever be in.
///
/// `None` if some visit can leave a non-blank symbol behind and come back.
/// Otherwise the number of arriving states from which the head comes back,
/// halts, and never comes back.
fn fence(
    k: usize,
    st: &[(usize, usize, usize, Dir, usize)],
    dir: Dir,
) -> Option<(usize, usize, usize)> {
    let mut zero: Vec<Option<(usize, Dir, usize)>> = vec![None; k];
    for &(q, s, w, d, r) in st {
        if s == 0 {
            zero[q] = Some((w, d, r));
        }
    }
    let (mut back, mut halt, mut never) = (0, 0, 0);
    for entry in 0..k {
        if !st.iter().any(|x| x.3 == dir && x.4 == entry) {
            continue;
        }
        let mut pos = 1i32;
        let mut cur = entry;
        let mut outward = true;
        let mut clean = true;
        let mut seen = vec![false; k];
        let mut end = 2;
        // After a turn the states repeat within `k` steps, and a walk that
        // drifts back does so within `k * (k + 2)`.
        for _ in 0..=k * (k + 3) {
            let Some((w, d, r)) = zero[cur] else {
                end = 1;
                break;
            };
            if outward && d == dir {
                if seen[cur] {
                    break;
                }
                seen[cur] = true;
                clean &= w == 0;
            } else {
                if !clean || w != 0 {
                    return None;
                }
                outward = false;
            }
            pos += if d == dir { 1 } else { -1 };
            cur = r;
            if pos == 0 {
                end = 0;
                break;
            }
        }
        match end {
            0 => back += 1,
            1 => halt += 1,
            _ => never += 1,
        }
    }
    Some((back, halt, never))
}

/// Whether the head can keep moving toward `dir` over cells it has visited.
///
/// A run is followed through windows of its last `depth` instructions. The
/// next instruction must start in the state the last one ends in, and the
/// symbol it reads is known in two cases. If the cell was written inside the
/// window, it holds what was written there. If not, and the head has just
/// moved toward `dir` onto a visited cell, the cell was last left by an
/// instruction moving the other way, so it holds a symbol that such an
/// instruction writes. Unvisited cells in direction `dir` are left out on
/// purpose: the question is whether visited cells can carry the head.
/// Returns true if the graph of windows has a cycle that moves toward `dir`
/// on balance.
fn sustained_cycle_toward(
    k: usize,
    st: &[(usize, usize, usize, Dir, usize)],
    dir: Dir,
    depth: usize,
) -> bool {
    let _ = k;
    let other_writes: Vec<usize> = st.iter().filter(|x| x.3 != dir).map(|x| x.2).collect();
    // May instruction `next` follow the window `win` (indices into `st`)?
    let allowed = |win: &[usize], next: usize| -> bool {
        let last = st[*win.last().unwrap()];
        let (q, s, _, _, _) = st[next];
        if last.4 != q {
            return false;
        }
        // Position of each window instruction relative to the cell read next.
        let mut pos = 0i32;
        for (back, &i) in win.iter().rev().enumerate() {
            let _ = back;
            pos += if st[i].3 == Dir::Right { -1 } else { 1 };
            if pos == 0 {
                return st[i].2 == s;
            }
        }
        if last.3 == dir {
            other_writes.contains(&s)
        } else {
            true
        }
    };
    // Windows of exactly `depth` instructions, built up from single ones.
    let mut windows: Vec<Vec<usize>> = (0..st.len()).map(|i| vec![i]).collect();
    for _ in 1..depth {
        let mut longer = Vec::new();
        for w in &windows {
            for next in 0..st.len() {
                if allowed(w, next) {
                    let mut v = w.clone();
                    v.push(next);
                    longer.push(v);
                }
            }
        }
        windows = longer;
    }
    let n = windows.len();
    if n == 0 {
        return false;
    }
    let index: std::collections::HashMap<&[usize], usize> =
        windows.iter().enumerate().map(|(i, w)| (w.as_slice(), i)).collect();
    let mut edges: Vec<(usize, usize, i32)> = Vec::new();
    for (i, w) in windows.iter().enumerate() {
        for next in 0..st.len() {
            if allowed(w, next) {
                let mut v: Vec<usize> = w[1..].to_vec();
                v.push(next);
                // A shorter history allows at least as much, so the shifted
                // window is always there.
                let j = *index.get(v.as_slice()).expect("shifted window");
                let gain = if st[next].3 == dir { 1 } else { -1 };
                edges.push((i, j, gain));
            }
        }
    }
    // Longest walks from every window at once; a positive cycle keeps
    // improving past `n` rounds.
    let mut best = vec![0i32; n];
    for round in 0..=n {
        let mut changed = false;
        for &(i, j, g) in &edges {
            if best[i] + g > best[j] {
                best[j] = best[i] + g;
                changed = true;
            }
        }
        if !changed {
            return false;
        }
        if round == n {
            return true;
        }
    }
    true
}

/// How a visit to the cells beyond the input ends.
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
        std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(default)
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

/// What one irreducible machine (a component with its exits as halts) is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Case {
    /// No halting transition and no way out: it never halts.
    NoHalt,
    /// One state.
    OneState,
    /// No cycle of the state graph moves the head left on balance, or none
    /// moves it right.
    OneSided,
    /// Every instruction that reads a blank writes a blank.
    BlankKept,
    /// A visit past either end of the written part of the tape never comes
    /// back, or writes only blanks.
    Fenced,
    /// Every instruction writes the same non-blank symbol.
    OneInk,
    /// Every instruction that moves one way writes a blank.
    Pushdown,
    /// Visited cells cannot carry the head left for ever, or not right.
    Sustained,
    /// Two symbols and a single instruction in one of the directions.
    OneTurn,
    /// The cells beyond the input, on either side, can only ever hold one of
    /// finitely many words.
    Margin,
    /// None of the above.
    Core,
}

fn classify(
    k: usize,
    symbols: usize,
    st: &[(usize, usize, usize, Dir, usize)],
    depth: usize,
) -> Case {
    if st.len() == k * symbols {
        return Case::NoHalt;
    }
    if k == 1 {
        return Case::OneState;
    }
    if !has_cycle_toward(k, st, Dir::Left) || !has_cycle_toward(k, st, Dir::Right) {
        return Case::OneSided;
    }
    if st.iter().all(|&(_, s, w, _, _)| s != 0 || w == 0) {
        return Case::BlankKept;
    }
    if fence(k, st, Dir::Left).is_some() && fence(k, st, Dir::Right).is_some() {
        return Case::Fenced;
    }
    if let Some(&(_, _, w0, _, _)) = st.first() {
        if w0 != 0 && st.iter().all(|&(_, _, w, _, _)| w == w0) {
            return Case::OneInk;
        }
    }
    if st.iter().all(|x| x.3 != Dir::Left || x.2 == 0)
        || st.iter().all(|x| x.3 != Dir::Right || x.2 == 0)
    {
        return Case::Pushdown;
    }
    if depth > 0
        && (!sustained_cycle_toward(k, st, Dir::Left, depth)
            || !sustained_cycle_toward(k, st, Dir::Right, depth))
    {
        return Case::Sustained;
    }
    let lefts = st.iter().filter(|x| x.3 == Dir::Left).count();
    if symbols == 2 && (lefts == 1 || st.len() - lefts == 1) {
        return Case::OneTurn;
    }
    let caps = margin_caps();
    if margin(k, symbols, st, Dir::Left, caps).is_some()
        && margin(k, symbols, st, Dir::Right, caps).is_some()
    {
        return Case::Margin;
    }
    Case::Core
}

#[derive(Default)]
struct Tally {
    by_shape: BTreeMap<String, u64>,
    by_worst: BTreeMap<String, u64>,
    whole: BTreeMap<String, u64>,
    fences: BTreeMap<String, u64>,
    core: Vec<String>,
    total: u64,
}

fn visit(tally: &mut Tally, t: &Table, keep_core: bool, depth: usize) {
    if t.halt_count() == 0 {
        return;
    }
    tally.total += 1;
    let m = t.to_machine();
    let k = m.states as usize;
    let st = steps(&m);
    let comp = components(k, &st);
    let ncomp = comp.iter().max().unwrap() + 1;
    let mut sizes: Vec<usize> = (0..ncomp)
        .map(|c| comp.iter().filter(|&&x| x == c).count())
        .collect();
    // The worst component decides how the machine is settled.
    let mut worst = Case::NoHalt;
    let mut worst_size = 0;
    for c in 0..ncomp {
        let states: Vec<usize> = (0..k).filter(|&q| comp[q] == c).collect();
        let index = |q: usize| states.iter().position(|&x| x == q);
        let inner: Vec<_> = st
            .iter()
            .filter_map(|&(q, s, w, d, r)| Some((index(q)?, s, w, d, index(r)?)))
            .collect();
        let case = classify(states.len(), m.symbols as usize, &inner, depth);
        if (case, states.len()) > (worst, worst_size) {
            worst = case;
            worst_size = states.len();
        }
    }
    sizes.sort_unstable_by(|a, b| b.cmp(a));
    let shape = sizes
        .iter()
        .map(|s| s.to_string())
        .collect::<Vec<_>>()
        .join("+");
    *tally.by_shape.entry(shape.clone()).or_default() += 1;
    *tally
        .by_worst
        .entry(format!("{worst:?} on {worst_size} states"))
        .or_default() += 1;
    if ncomp == 1 {
        let lefts = st.iter().filter(|x| x.3 == Dir::Left).count();
        let rights = st.len() - lefts;
        let key = format!(
            "halts {} | fewer-direction {} | {:?}",
            t.halt_count(),
            lefts.min(rights),
            worst
        );
        *tally.whole.entry(key).or_default() += 1;
        if worst == Case::Core {
            // A core machine has at most one fenced side.
            let key = match fence(k, &st, Dir::Left).or(fence(k, &st, Dir::Right)) {
                None => "no fence".to_string(),
                Some((back, halt, never)) => {
                    format!("fence | arrivals: {back} come back, {halt} halt, {never} never return")
                }
            };
            *tally.fences.entry(key).or_default() += 1;
            if keep_core {
                tally.core.push(m.format_standard());
            }
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let m: u8 = args.first().and_then(|s| s.parse().ok()).unwrap_or(4);
    let n: u8 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(2);
    let core_out = args
        .iter()
        .position(|a| a == "--core")
        .and_then(|i| args.get(i + 1))
        .cloned();
    let depth: usize = args
        .iter()
        .position(|a| a == "--depth")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(3);
    if let Some(path) = args
        .iter()
        .position(|a| a == "--list")
        .and_then(|i| args.get(i + 1))
    {
        // One machine per line (first tab-separated field): print its case.
        let text = fs::read_to_string(path).expect("read list");
        for line in text.lines() {
            let spec = line.split('\t').next().unwrap_or("").trim();
            let Ok(machine) = Machine::parse_standard(spec) else {
                continue;
            };
            let st = steps(&machine);
            let comp = components(machine.states as usize, &st);
            let whole = comp.iter().all(|&c| c == 0);
            if whole {
                let case =
                    classify(machine.states as usize, machine.symbols as usize, &st, depth);
                println!("{spec}\tconnected\t{case:?}");
            } else {
                println!("{spec}\treducible\t-");
            }
        }
        return;
    }
    let en = Enumerator::new(m, n);
    let prefixes = en.prefixes(3);
    let cursor = AtomicUsize::new(0);
    let threads = thread::available_parallelism().map(|p| p.get()).unwrap_or(1);
    let keep = core_out.is_some();
    let tallies: Vec<Tally> = thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                scope.spawn(|| {
                    let mut tally = Tally::default();
                    loop {
                        let i = cursor.fetch_add(1, Ordering::Relaxed);
                        if i >= prefixes.len() {
                            break;
                        }
                        en.for_each(&prefixes[i], &mut |t: &Table| {
                            visit(&mut tally, t, keep, depth)
                        });
                    }
                    tally
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut all = Tally::default();
    for t in tallies {
        all.total += t.total;
        for (k, v) in t.by_shape {
            *all.by_shape.entry(k).or_default() += v;
        }
        for (k, v) in t.by_worst {
            *all.by_worst.entry(k).or_default() += v;
        }
        for (k, v) in t.whole {
            *all.whole.entry(k).or_default() += v;
        }
        for (k, v) in t.fences {
            *all.fences.entry(k).or_default() += v;
        }
        all.core.extend(t.core);
    }
    println!("({m}, {n}): {} orbits with a halting transition", all.total);
    println!("\ncomponent sizes of the state graph");
    for (k, v) in &all.by_shape {
        println!("  {k:<10} {v:>12}");
    }
    println!("\nhardest component (case, size)");
    for (k, v) in &all.by_worst {
        println!("  {k:<28} {v:>12}");
    }
    println!("\nstrongly connected machines");
    for (k, v) in &all.whole {
        println!("  {k:<48} {v:>12}");
    }
    println!("\ncore machines by what the fenced end of the tape does");
    for (k, v) in &all.fences {
        println!("  {k:<64} {v:>10}");
    }
    if let Some(path) = core_out {
        all.core.sort();
        fs::write(&path, all.core.join("\n") + "\n").expect("write core list");
        println!("\n{} core machines written to {path}", all.core.len());
    }
}
