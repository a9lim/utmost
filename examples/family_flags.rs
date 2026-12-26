//! The raw family tests of `structure.rs`, one line per machine.
//!
//! ```bash
//! cargo run --release --example family_flags -- machines.txt [--depth 3]
//! ```
//!
//! `structure.rs` puts a machine in the first case it satisfies. To compare
//! the Lean tests of `lean/Utmost/{OneSided,Sustained,Fenced,Pushdown,OneInk}.lean`
//! with it, each test is needed on its own. This prints, for every machine in
//! the file (first tab-separated field of each line), five letters `0`/`1`:
//! `OneSided`, `Fenced` (which contains `BlankKept`), `OneInk`, `Pushdown`,
//! `Sustained`. The test functions are copies of those in `structure.rs`.
//!
//! ```bash
//! cargo run --release --example family_flags -- --connected 4 2 [--depth 3]
//! ```
//!
//! lists instead the orbit representatives of a class that have a halting
//! transition and a strongly connected state graph, the machines `structure.rs`
//! counts as case B, each with the same five letters and a sixth for `OneTurn`
//! (two symbols and a single instruction in one direction). The lines come in
//! no fixed order. `lake exe cores 4 2` (`lean/Cores.lean`) reads this list.

use std::env;
use std::fs;
use std::io::Write;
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
    for (q, row) in reach.iter_mut().enumerate().take(k) {
        row[q] = true;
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
    let index: std::collections::HashMap<&[usize], usize> = windows
        .iter()
        .enumerate()
        .map(|(i, w)| (w.as_slice(), i))
        .collect();
    let mut edges: Vec<(usize, usize, i32)> = Vec::new();
    for (i, w) in windows.iter().enumerate() {
        for (next, edge) in st.iter().enumerate() {
            if allowed(w, next) {
                let mut v: Vec<usize> = w[1..].to_vec();
                v.push(next);
                // A shorter history allows at least as much, so the shifted
                // window is always there.
                let j = *index.get(v.as_slice()).expect("shifted window");
                let gain = if edge.3 == dir { 1 } else { -1 };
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

/// The six letters of a machine: `OneSided`, `Fenced`, `OneInk`, `Pushdown`,
/// `Sustained`, `OneTurn`.
fn flags(machine: &Machine, depth: usize) -> String {
    let k = machine.states as usize;
    let st = steps(machine);
    let one_sided = !has_cycle_toward(k, &st, Dir::Left) || !has_cycle_toward(k, &st, Dir::Right);
    let fenced = fence(k, &st, Dir::Left).is_some() && fence(k, &st, Dir::Right).is_some();
    let one_ink = match st.first() {
        Some(&(_, _, w0, _, _)) => w0 != 0 && st.iter().all(|&(_, _, w, _, _)| w == w0),
        None => false,
    };
    let pushdown = st.iter().all(|x| x.3 != Dir::Left || x.2 == 0)
        || st.iter().all(|x| x.3 != Dir::Right || x.2 == 0);
    let sustained = depth > 0
        && (!sustained_cycle_toward(k, &st, Dir::Left, depth)
            || !sustained_cycle_toward(k, &st, Dir::Right, depth));
    let lefts = st.iter().filter(|x| x.3 == Dir::Left).count();
    let one_turn = machine.symbols == 2 && (lefts == 1 || st.len() - lefts == 1);
    [one_sided, fenced, one_ink, pushdown, sustained, one_turn]
        .iter()
        .map(|&x| if x { '1' } else { '0' })
        .collect()
}

/// Print every orbit representative of the class with a halting transition
/// and a strongly connected state graph, with its six letters.
fn connected(m: u8, n: u8, depth: usize) {
    let en = Enumerator::new(m, n);
    let prefixes = en.prefixes(3);
    let cursor = AtomicUsize::new(0);
    let threads = thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(1);
    thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| loop {
                let i = cursor.fetch_add(1, Ordering::Relaxed);
                if i >= prefixes.len() {
                    break;
                }
                let mut buf = String::new();
                en.for_each(&prefixes[i], &mut |t: &Table| {
                    if t.halt_count() == 0 {
                        return;
                    }
                    let machine = t.to_machine();
                    let st = steps(&machine);
                    let comp = components(machine.states as usize, &st);
                    if comp.iter().any(|&c| c != 0) {
                        return;
                    }
                    buf.push_str(&machine.format_standard());
                    buf.push('\t');
                    buf.push_str(&flags(&machine, depth));
                    buf.push('\n');
                });
                std::io::stdout()
                    .lock()
                    .write_all(buf.as_bytes())
                    .expect("write");
            });
        }
    });
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let depth: usize = args
        .iter()
        .position(|a| a == "--depth")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(3);
    if let Some(i) = args.iter().position(|a| a == "--connected") {
        let m: u8 = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(4);
        let n: u8 = args.get(i + 2).and_then(|s| s.parse().ok()).unwrap_or(2);
        connected(m, n, depth);
        return;
    }
    let path = args
        .first()
        .expect("usage: family_flags FILE [--depth N] | --connected M N [--depth N]");
    let text = fs::read_to_string(path).expect("read list");
    for line in text.lines() {
        let spec = line.split('\t').next().unwrap_or("").trim();
        let Ok(machine) = Machine::parse_standard(spec) else {
            continue;
        };
        println!("{spec}\t{}", &flags(&machine, depth)[..5]);
    }
}
