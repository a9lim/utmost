//! The raw `Carry` test of `structure.rs`, one line per machine.
//!
//! ```bash
//! cargo run --release --example carry_flags -- machines.txt
//! ```
//!
//! To compare the Lean test of `lean/Utmost/Carry.lean` with the tool. For
//! every machine in the file (first tab-separated field of each line) this
//! prints four fields after it:
//!
//! 1. a letter for the right side and one for the left, as `typed_flags`
//!    does: `m` if the set of words closes there, `t` if a typing is found
//!    that passes the check, `-` if neither;
//! 2. six letters, `c` or `-`: `carry` holds of the right side with blocks of
//!    one, two and three cells, then of the left side with the same;
//! 3. `1` or `0`: the test with single cells, which is that one side has a
//!    `c` for blocks of one and the other a letter;
//! 4. `1` or `0`: the same with blocks of one, two or three cells, which is
//!    what `classify` asks.
//!
//! `decidability/open4x2/CarryFlags.lean` prints the same four from Lean.
//! The functions are copies of those in `structure.rs`, and the bounds are
//! read from the same environment variables.

use std::collections::HashMap;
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

/// How a margin of some type answers a state that enters it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Answer {
    Halts,
    Never,
    /// The head comes back in this state and the margin has this type.
    Returns(usize, usize),
}

/// A typing that passed the check: the tables the argument is about.
#[allow(dead_code)]
struct Typing {
    /// A word of each type (the first one met); type 0 is the empty word.
    reps: Vec<Vec<u8>>,
    /// Type of a word from its first cell and the type of the rest.
    step: HashMap<(usize, usize), usize>,
    /// States that may enter a margin of each type, as a bit set.
    ent: Vec<u32>,
    /// How a margin of a type answers a state that may enter it.
    answers: HashMap<(usize, usize), Answer>,
}

/// One run of the first cell of a margin against the answers of the rest.
struct Comp {
    answer: Answer,
    /// The visits it makes to the rest, as (type, state).
    calls: Vec<(usize, usize)>,
    /// What the first cell holds at the end.
    cell: usize,
}

/// Looks for a typing of the margin on the side `dir`: finitely many types of
/// words such that the type of a word, and the state that enters, fix how the
/// visit ends and the type of the word it leaves.
///
/// The candidate types are found by running visits; nothing of that is
/// trusted. What is checked at the end is the table alone: `types × symbols`
/// to types (the type of a word from its first cell and the type of the
/// rest), and types × states to answers. The check and why it suffices are in
/// `decidability/targets/4x2-structure.md`, section 11.
struct Typer<'a> {
    symbols: usize,
    tr: &'a [Option<(usize, Dir, usize)>],
    dir: Dir,
    entries: Vec<usize>,
    caps: MarginCaps,
    depth: usize,
    max_types: usize,
    visits: HashMap<(usize, Vec<u8>), Visit>,
    nodes: HashMap<Vec<u32>, u32>,
    sigs: HashMap<(Vec<u8>, usize), u32>,
    type_of: HashMap<u32, usize>,
    reps: Vec<Vec<u8>>,
}

impl<'a> Typer<'a> {
    fn visit(&mut self, q: usize, w: &[u8]) -> Visit {
        let key = (q, w.to_vec());
        if let Some(v) = self.visits.get(&key) {
            return v.clone();
        }
        let v = margin_visit(self.symbols, self.tr, self.dir, q, w, self.caps);
        self.visits.insert(key, v.clone());
        v
    }

    /// What the word does under every sequence of `depth` entering states,
    /// as the number of a tree.
    fn sig(&mut self, w: &[u8], depth: usize) -> u32 {
        if depth == 0 {
            return 0;
        }
        if let Some(&id) = self.sigs.get(&(w.to_vec(), depth)) {
            return id;
        }
        let mut node: Vec<u32> = Vec::new();
        for i in 0..self.entries.len() {
            let q = self.entries[i];
            match self.visit(q, w) {
                Visit::Halts => node.extend([1, 0, 0]),
                Visit::Never => node.extend([2, 0, 0]),
                Visit::Unknown => node.extend([3, 0, 0]),
                Visit::Returns(r, w2) => {
                    let below = self.sig(&w2, depth - 1);
                    node.extend([4, r as u32, below]);
                }
            }
        }
        let next = self.nodes.len() as u32 + 1;
        let id = *self.nodes.entry(node).or_insert(next);
        self.sigs.insert((w.to_vec(), depth), id);
        id
    }

    /// The type of a word: words that do the same to depth `depth` share one.
    fn class(&mut self, w: &[u8]) -> Option<usize> {
        let s = self.sig(w, self.depth);
        if let Some(&t) = self.type_of.get(&s) {
            return Some(t);
        }
        if self.reps.len() == self.max_types {
            return None;
        }
        self.type_of.insert(s, self.reps.len());
        self.reps.push(w.to_vec());
        Some(self.reps.len() - 1)
    }

    /// The answer of type `t` to state `q`, read off its first word.
    fn answer(&mut self, t: usize, q: usize) -> Option<Answer> {
        let w = self.reps[t].clone();
        Some(match self.visit(q, &w) {
            Visit::Halts => Answer::Halts,
            Visit::Never => Answer::Never,
            Visit::Unknown => return None,
            Visit::Returns(r, w2) => Answer::Returns(r, self.class(&w2)?),
        })
    }

    /// The typing, if one is found and passes the check.
    fn run(&mut self) -> Option<Typing> {
        let all: u32 = self.entries.iter().fold(0, |m, &q| m | 1 << q);
        if self.class(&[])? != 0 {
            return None;
        }
        // Type of a word from its first cell and the type of the rest.
        let mut step: HashMap<(usize, usize), usize> = HashMap::new();
        step.insert((0, 0), 0);
        // States that may enter a margin of each type. At the top, any state
        // of `entries`; further out, what the cell before sends.
        let mut ent: Vec<u32> = vec![all];
        let mut todo = vec![0usize];
        while let Some(t) = todo.pop() {
            for i in 0..self.entries.len() {
                let q = self.entries[i];
                if let Answer::Returns(_, t2) = self.answer(t, q)? {
                    if ent.len() <= t2 {
                        ent.resize(t2 + 1, 0);
                    }
                    if ent[t2] != all {
                        ent[t2] = all;
                        todo.push(t2);
                    }
                }
            }
        }
        let mut comps: HashMap<(usize, usize, usize), Comp> = HashMap::new();
        let mut changed = true;
        let mut rounds = 0;
        while changed {
            changed = false;
            rounds += 1;
            if rounds > 400 {
                return None;
            }
            let pairs: Vec<((usize, usize), usize)> = step.iter().map(|(&a, &b)| (a, b)).collect();
            for ((x, t0), tt) in pairs {
                let allowed = ent.get(tt).copied().unwrap_or(0);
                for q in 0..32 {
                    if allowed & (1 << q) == 0 || comps.contains_key(&(x, t0, q)) {
                        continue;
                    }
                    // The first cell holds `c`, the machine is in `s`, the
                    // rest has type `t`.
                    let (mut c, mut s, mut t) = (x, q, t0);
                    let mut calls = Vec::new();
                    let mut seen: Vec<(usize, usize, usize)> = Vec::new();
                    let answer = loop {
                        if seen.contains(&(c, s, t)) {
                            break Answer::Never;
                        }
                        seen.push((c, s, t));
                        let Some((w, d, r)) = self.tr[s * self.symbols + c] else {
                            break Answer::Halts;
                        };
                        c = w;
                        if d != self.dir {
                            let t2 = match step.get(&(c, t)) {
                                Some(&t2) => t2,
                                None => {
                                    let mut word = vec![c as u8];
                                    word.extend_from_slice(&self.reps[t]);
                                    if word.iter().all(|&y| y == 0) {
                                        word.clear();
                                    }
                                    let t2 = self.class(&word)?;
                                    step.insert((c, t), t2);
                                    t2
                                }
                            };
                            break Answer::Returns(r, t2);
                        }
                        if ent.len() <= t {
                            ent.resize(t + 1, 0);
                        }
                        ent[t] |= 1 << r;
                        calls.push((t, r));
                        match self.answer(t, r)? {
                            Answer::Returns(s2, t2) => {
                                s = s2;
                                t = t2;
                            }
                            other => break other,
                        }
                    };
                    // The table must say the same of the longer word.
                    if answer != self.answer(tt, q)? {
                        return None;
                    }
                    comps.insert(
                        (x, t0, q),
                        Comp {
                            answer,
                            calls,
                            cell: c,
                        },
                    );
                    changed = true;
                }
            }
        }
        // Every type that is entered must be the type of some first cell and
        // rest, or nothing above has been checked about it.
        let mut keys: Vec<(usize, usize)> = Vec::new();
        for (t, &m) in ent.iter().enumerate() {
            for q in 0..32 {
                if m & (1 << q) != 0 {
                    keys.push((t, q));
                }
            }
        }
        for &(t, q) in &keys {
            if !comps
                .iter()
                .any(|(&(x, t0, q2), _)| q2 == q && step[&(x, t0)] == t)
            {
                return None;
            }
        }
        // `grows[(t, q)] == false`: such a visit never leaves a longer word.
        let mut grows: HashMap<(usize, usize), bool> = keys.iter().map(|&k| (k, false)).collect();
        loop {
            let mut again = false;
            for (&(x, t0, q), comp) in &comps {
                let key = (step[&(x, t0)], q);
                if grows[&key] || !matches!(comp.answer, Answer::Returns(..)) {
                    continue;
                }
                if comp.calls.iter().any(|c| grows[c]) || ((x, t0) == (0, 0) && comp.cell != 0) {
                    grows.insert(key, true);
                    again = true;
                }
            }
            if !again {
                break;
            }
        }
        // `nest[(t, q)]`: a bound on how many cells further out such a visit
        // sends the head, where the table alone gives one.
        const DEEP: usize = usize::MAX;
        let mut nest: HashMap<(usize, usize), usize> = keys.iter().map(|&k| (k, DEEP)).collect();
        loop {
            let mut again = false;
            let mut cand: HashMap<(usize, usize), usize> = HashMap::new();
            for (&(x, t0, q), comp) in &comps {
                let key = (step[&(x, t0)], q);
                let v = if comp.answer == Answer::Never || comp.calls.is_empty() {
                    0
                } else {
                    comp.calls
                        .iter()
                        .map(|c| nest[c])
                        .max()
                        .unwrap()
                        .saturating_add(1)
                };
                let e = cand.entry(key).or_insert(0);
                *e = (*e).max(v);
            }
            for (key, v) in cand {
                if v < nest[&key] {
                    nest.insert(key, v);
                    again = true;
                }
            }
            if !again {
                break;
            }
        }
        // A visit that may go all the way out must start on a word no longer
        // than the rest was when its cell was entered.
        for comp in comps.values() {
            if comp.answer == Answer::Never {
                continue;
            }
            let mut grown = false;
            for c in &comp.calls {
                if nest[c] == DEEP && grown {
                    return None;
                }
                grown |= grows[c];
            }
        }
        let mut answers = HashMap::new();
        for &(t, q) in &keys {
            answers.insert((t, q), self.answer(t, q)?);
        }
        Some(Typing {
            reps: self.reps.clone(),
            step,
            ent,
            answers,
        })
    }
}

/// A typing of the margin on the side `dir`, if the search finds one that
/// passes its check.
fn typing(
    k: usize,
    symbols: usize,
    st: &[(usize, usize, usize, Dir, usize)],
    dir: Dir,
    caps: MarginCaps,
) -> Option<Typing> {
    let tr = lookup(k, symbols, st);
    let entries: Vec<usize> = (0..k)
        .filter(|&q| st.iter().any(|x| x.3 == dir && x.4 == q))
        .collect();
    for depth in [2, 3, 4] {
        let mut typer = Typer {
            symbols,
            tr: &tr,
            dir,
            entries: entries.clone(),
            caps: MarginCaps { cells: 64, ..caps },
            depth,
            max_types: 64,
            visits: HashMap::new(),
            nodes: HashMap::new(),
            sigs: HashMap::new(),
            type_of: HashMap::new(),
            reps: Vec::new(),
        };
        if let Some(found) = typer.run() {
            return Some(found);
        }
    }
    None
}

/// Chains of ways that a request starts on the cells beyond the input stay
/// bounded in number. A copy of `carry` in `structure.rs`.
fn carry(
    k: usize,
    symbols: usize,
    st: &[(usize, usize, usize, Dir, usize)],
    dir: Dir,
    block: usize,
) -> bool {
    let tr = lookup(k, symbols, st);
    let enters: Vec<usize> = (0..k)
        .filter(|&q| st.iter().any(|x| x.3 == dir && x.4 == q))
        .collect();
    // A block's content is a number in base `symbols`, cell 0 the nearest.
    let contents = symbols.pow(block as u32);
    let digit = |b: usize, p: usize| b / symbols.pow(p as u32) % symbols;
    let put = |b: usize, p: usize, x: usize| {
        let unit = symbols.pow(p as u32);
        b - digit(b, p) * unit + x * unit
    };
    // `held[b]`: a block can hold `b` when it is entered from the inside.
    // `back[q]`: the states in which a margin entered in `q` can come back.
    // `ways[q]`: the (block left, state gone out in) pairs for `q`.
    let mut held = vec![false; contents];
    held[0] = true;
    let mut back = vec![0u32; k];
    let mut ways: Vec<Vec<(usize, usize)>> = vec![Vec::new(); k];
    loop {
        let mut grew = false;
        for &q in &enters {
            let mut todo: Vec<(usize, usize, usize)> = (0..contents)
                .filter(|&b| held[b])
                .map(|b| (0, q, b))
                .collect();
            let mut seen = vec![false; block * k * contents];
            while let Some((mut p, mut s, mut b)) = todo.pop() {
                loop {
                    let at = (p * k + s) * contents + b;
                    if std::mem::replace(&mut seen[at], true) {
                        break;
                    }
                    let Some((w, d, r)) = tr[s * symbols + digit(b, p)] else {
                        break;
                    };
                    b = put(b, p, w);
                    s = r;
                    if d != dir {
                        if p == 0 {
                            if back[q] & (1 << s) == 0 || !held[b] {
                                back[q] |= 1 << s;
                                held[b] = true;
                                grew = true;
                            }
                            break;
                        }
                        p -= 1;
                    } else if p + 1 == block {
                        if !ways[q].contains(&(b, s)) {
                            ways[q].push((b, s));
                            grew = true;
                        }
                        for a in 0..k {
                            if back[s] & (1 << a) != 0 {
                                todo.push((p, a, b));
                            }
                        }
                        break;
                    } else {
                        p += 1;
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }
    // A state is live if chains of every length start from it, and recurs if
    // some chain leads from it back to it. A chain meets a state that does not
    // recur at most once, so chains stay bounded in number exactly if every
    // state that recurs has a single way to a live state.
    let mut live = vec![true; k];
    loop {
        let mut changed = false;
        for q in 0..k {
            if live[q] && !ways[q].iter().any(|&(_, r)| live[r]) {
                live[q] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut reach = vec![vec![false; k]; k];
    for q in 0..k {
        for &(_, r) in &ways[q] {
            reach[q][r] = true;
        }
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
    (0..k).all(|q| !reach[q][q] || ways[q].iter().filter(|&&(_, r)| live[r]).count() == 1)
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let path = args.first().expect("usage: carry_flags FILE");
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
        let side = |dir: Dir| {
            if margin(k, symbols, &st, dir, caps).is_some() {
                'm'
            } else if typing(k, symbols, &st, dir, caps).is_some() {
                't'
            } else {
                '-'
            }
        };
        let (right, left) = (side(Dir::Right), side(Dir::Left));
        let flag = |b: bool| if b { 'c' } else { '-' };
        let test = |block: usize| {
            (left != '-' && carry(k, symbols, &st, Dir::Right, block))
                || (right != '-' && carry(k, symbols, &st, Dir::Left, block))
        };
        let flags: String = [Dir::Right, Dir::Left]
            .into_iter()
            .flat_map(|dir| (1..=3).map(move |block| (dir, block)))
            .map(|(dir, block)| flag(carry(k, symbols, &st, dir, block)))
            .collect();
        println!(
            "{spec}\t{right}{left}\t{flags}\t{}\t{}",
            test(1) as u8,
            (1..=3).any(test) as u8
        );
    }
}
