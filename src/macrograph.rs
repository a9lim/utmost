//! Macro graphs: a finite set of symbolic configurations (nodes) such that every instance of a
//! node halts, enters a closed set, or reaches an instance of a node.
//!
//! A node is a state and fixed cells around the head, each side ending in a free tail or the
//! blank end. Its instances are split into cases ([`crate::macrorule::prove`]: on the next cell
//! of a tail, `$ | 0 … | 1 …`) and each case is run forward until it halts, lies in the closed
//! set, or is an instance of a node, the cells past that node's pattern going into its tail. A
//! pass over any word of tokens is then a loop at one node, so a graph covers sets that no
//! finite list of segment rules does. Whether every path is finite is a separate question, the
//! measure's: [`Graph::ltg`] writes the graph as a linear transition graph over the symbol counts
//! of the tails, the form `utmost ltg` ranks.

use std::fmt::Write as _;

use crate::macrorule::{
    self, head_cell, Book, Cert, Drive, End, Exp, Prove, Rule, SCfg, Seg, Side, StarOp, Step,
};
use crate::tm::Machine;

/// A closed set and an exempt set over its classes, as `Utmost.Mitm.ofTables` and
/// `Utmost.Mitm.marksOfBits` read them.
#[derive(Clone, Debug)]
pub struct Closed {
    pub m: usize,
    pub n: usize,
    pub kl: usize,
    pub kr: usize,
    pub dl: Vec<u32>,
    pub dr: Vec<u32>,
    /// bit `((a·m + q)·n + s)·kr + b`
    pub nonhalt: Vec<bool>,
    pub marks: Vec<bool>,
}

fn hex_bits(s: &str) -> Result<Vec<bool>, String> {
    let h = s.trim().trim_start_matches("0x");
    let mut out = vec![];
    for c in h.chars().rev() {
        let d = c.to_digit(16).ok_or(format!("bad hex digit '{c}'"))?;
        for i in 0..4 {
            out.push(d >> i & 1 == 1);
        }
    }
    Ok(out)
}

fn nat_list(s: &str) -> Result<Vec<u32>, String> {
    s.split(',')
        .map(|x| x.trim())
        .filter(|x| !x.is_empty())
        .map(|x| x.parse().map_err(|_| format!("bad number '{x}'")))
        .collect()
}

impl Closed {
    /// Read the first `Mitm.ofTables m n kL kR [dL] [dR] bits` and `marksOfBits m n kR bits` in a
    /// Lean file.
    pub fn parse_lean(text: &str) -> Result<Closed, String> {
        let i = text.find("ofTables").ok_or("no Mitm.ofTables")? + "ofTables".len();
        let rest = &text[i..];
        let (head, rest) = rest.split_once('[').ok_or("ofTables: no [")?;
        let nums: Vec<usize> = head
            .split_whitespace()
            .map(|x| x.parse().map_err(|_| format!("bad '{x}'")))
            .collect::<Result<_, _>>()?;
        let [m, n, kl, kr] = nums[..] else {
            return Err("ofTables: expected m n kL kR".into());
        };
        let (dl, rest) = rest.split_once(']').ok_or("ofTables: no ]")?;
        let rest = rest.split_once('[').ok_or("ofTables: no second [")?.1;
        let (dr, rest) = rest.split_once(']').ok_or("ofTables: no second ]")?;
        let bits = rest.split_whitespace().next().ok_or("ofTables: no bits")?;
        let j = text.find("marksOfBits").ok_or("no marksOfBits")? + "marksOfBits".len();
        let mb: Vec<&str> = text[j..].split_whitespace().take(4).collect();
        Ok(Closed {
            m,
            n,
            kl,
            kr,
            dl: nat_list(dl)?,
            dr: nat_list(dr)?,
            nonhalt: hex_bits(bits)?,
            marks: hex_bits(mb.get(3).ok_or("marksOfBits: no bits")?)?,
        })
    }

    fn idx(&self, a: usize, q: usize, s: usize, b: usize) -> usize {
        ((a * self.m + q) * self.n + s) * self.kr + b
    }

    fn bit(v: &[bool], i: usize) -> bool {
        v.get(i).copied().unwrap_or(false)
    }

    fn reach(d: &[u32], k: usize, n: usize) -> Vec<bool> {
        let mut r = vec![false; k];
        r[0] = true;
        let mut stack = vec![0usize];
        while let Some(s) = stack.pop() {
            for x in 0..n {
                let t = d[s * n + x] as usize;
                if !r[t] {
                    r[t] = true;
                    stack.push(t);
                }
            }
        }
        r
    }

    /// The classes a side can have, `None` if it is not determined by its segments (a run
    /// whose word is read under a variable exponent is closed over; nothing fails).
    /// The same with the tail's class known (`start`), for a free side.
    fn side_states(&self, segs: &[Seg], free: bool, left: bool) -> Vec<bool> {
        let (d, k) = if left {
            (&self.dl, self.kl)
        } else {
            (&self.dr, self.kr)
        };
        let n = self.n;
        let mut s = if free {
            Self::reach(d, k, n)
        } else {
            let mut v = vec![false; k];
            v[0] = true;
            v
        };
        let apply = |s: &Vec<bool>, x: u8| {
            let mut t = vec![false; k];
            for (a, &on) in s.iter().enumerate() {
                if on {
                    t[d[a * n + x as usize] as usize] = true;
                }
            }
            t
        };
        for seg in segs.iter().rev() {
            match seg {
                Seg::Cell(x) => s = apply(&s, *x),
                Seg::Run(u, e) => {
                    let word = |s: &Vec<bool>| {
                        let mut t = s.clone();
                        for &x in u.iter().rev() {
                            t = apply(&t, x);
                        }
                        t
                    };
                    for _ in 0..e.c {
                        s = word(&s);
                    }
                    if !e.is_const() {
                        loop {
                            let t = word(&s);
                            let u: Vec<bool> = s.iter().zip(&t).map(|(a, b)| *a || *b).collect();
                            if u == s {
                                break;
                            }
                            s = u;
                        }
                    }
                }
                Seg::Star(ts, _) => {
                    // every class some sequence of tokens can reach (a superset)
                    loop {
                        let mut u = s.clone();
                        for w in ts {
                            let mut t = s.clone();
                            for &x in w.iter().rev() {
                                t = apply(&t, x);
                            }
                            for (a, b) in u.iter_mut().zip(&t) {
                                *a = *a || *b;
                            }
                        }
                        if u == s {
                            break;
                        }
                        s = u;
                    }
                }
            }
        }
        s
    }

    /// Every instance of `c` lies in the closed set.
    pub fn marked(&self, c: &SCfg) -> bool {
        let Some((h, rest)) = head_cell(&c.r.segs, c.r.free) else {
            return false;
        };
        let sl = self.side_states(&c.l.segs, c.l.free, true);
        let sr = self.side_states(&rest, c.r.free, false);
        for (a, &x) in sl.iter().enumerate() {
            for (b, &y) in sr.iter().enumerate() {
                if x && y && !Self::bit(&self.nonhalt, self.idx(a, c.q as usize, h as usize, b)) {
                    return false;
                }
            }
        }
        true
    }

    /// The longest word, up to `depth` cells, that every half-tape of class `a` starts with
    /// (nearest cell first).
    fn forced(&self, left: bool, a: usize, depth: usize) -> Vec<u8> {
        let (d, k) = if left {
            (&self.dl, self.kl)
        } else {
            (&self.dr, self.kr)
        };
        let n = self.n;
        let mut out = vec![];
        let mut set = vec![false; k];
        set[a] = true;
        for _ in 0..depth {
            if set[0] {
                break;
            }
            let mut sym: Option<u8> = None;
            let mut pre = vec![false; k];
            let mut ok = true;
            for s in 0..k {
                for x in 0..n {
                    if set[d[s * n + x] as usize] {
                        match sym {
                            None => sym = Some(x as u8),
                            Some(y) if y as usize == x => {}
                            _ => ok = false,
                        }
                        pre[s] = true;
                    }
                }
            }
            match (ok, sym) {
                (true, Some(x)) => {
                    out.push(x);
                    set = pre;
                }
                _ => break,
            }
        }
        out
    }

    /// One node per marked class tuple (reachable classes only), the forced cells of each side
    /// around the head, deduplicated.
    #[allow(clippy::needless_range_loop)]
    pub fn start_nodes(&self, depth: usize) -> Vec<SCfg> {
        let rl = Self::reach(&self.dl, self.kl, self.n);
        let rr = Self::reach(&self.dr, self.kr, self.n);
        let mut out: Vec<SCfg> = vec![];
        for a in 0..self.kl {
            for q in 0..self.m {
                for s in 0..self.n {
                    for b in 0..self.kr {
                        if !(rl[a] && rr[b] && Self::bit(&self.marks, self.idx(a, q, s, b))) {
                            continue;
                        }
                        let wl = self.forced(true, a, depth);
                        let mut wr = vec![s as u8];
                        wr.extend(self.forced(false, b, depth));
                        let c = SCfg {
                            q: q as u8,
                            l: Side {
                                segs: macrorule::cells(&wl),
                                free: true,
                            },
                            r: Side {
                                segs: macrorule::cells(&wr),
                                free: true,
                            },
                        };
                        if !out.iter().any(|d| subsumes(d, &c)) {
                            out.retain(|d| !subsumes(&c, d));
                            out.push(c);
                        }
                    }
                }
            }
        }
        out
    }
}

/// Every instance of `b` is one of `a` (both cell-only patterns).
fn subsumes(a: &SCfg, b: &SCfg) -> bool {
    a.q == b.q && side_sub(&a.l, &b.l) && side_sub(&a.r, &b.r)
}

fn side_sub(a: &Side, b: &Side) -> bool {
    if a.free {
        b.segs.starts_with(&a.segs)
    } else {
        !b.free && a.segs == b.segs
    }
}

/* ---------- Node patterns ---------- */

/// The variable of a node pattern's run exponent `x_i + c`, and `c`.
fn node_var(e: &Exp) -> Option<(usize, u64)> {
    let i = e.first_var()?;
    (e.a[i] == 1 && e.a.iter().filter(|&&x| x != 0).count() == 1).then_some((i, e.c))
}

/// How an end configuration is an instance of a node.
#[derive(Clone, Debug)]
pub struct Fit {
    /// The node's variables in terms of the case's.
    pub tau: Vec<Exp>,
    /// Reshaping steps that bring the configuration into the node's form.
    pub steps: Vec<Step>,
    /// The configuration after them: the node at `tau`, with `extra_l`/`extra_r` past its pattern.
    pub end: SCfg,
    pub extra_l: Vec<Seg>,
    pub extra_r: Vec<Seg>,
}

impl Fit {
    /// Cells pushed onto the node's tails, a run of variable length counting as many.
    fn extra_cells(&self) -> u64 {
        let f = |x: &[Seg]| -> u64 {
            x.iter()
                .map(|s| match s {
                    Seg::Cell(_) => 1,
                    Seg::Run(u, e) if e.is_const() => u.len() as u64 * e.c,
                    Seg::Run(..) | Seg::Star(..) => 1000,
                })
                .sum()
        };
        f(&self.extra_l) + f(&self.extra_r)
    }
}

/// Reshape `cur` at segment `i` by `op`, recording the step.
fn reshape_rec(
    cur: &mut Vec<Seg>,
    steps: &mut Vec<Step>,
    right: bool,
    op: u8,
    k: usize,
    i: usize,
) -> bool {
    match macrorule::reshape_at(op, k, i, cur) {
        Some(x) => {
            *cur = x;
            steps.push(Step::Reshape { right, op, k, i });
            true
        }
        None => false,
    }
}

/// Reshape a star at segment `i` by `op`, recording the step.
fn star_rec(cur: &mut Vec<Seg>, steps: &mut Vec<Step>, right: bool, i: usize, op: StarOp) -> bool {
    match macrorule::star_at(&op, i, cur) {
        Some(x) => {
            *cur = x;
            steps.push(Step::Star { right, i, op });
            true
        }
        None => false,
    }
}

/// Bring the tokens at `pos` (cells spelling a token, runs of a token) and a star after them
/// into one star over `ts`, leaving cells for `rem`, the pattern's cells after its star.
/// Returns the star's counts.
fn absorb_star(
    cur: &mut Vec<Seg>,
    steps: &mut Vec<Step>,
    right: bool,
    pos: usize,
    ts: &[Vec<u8>],
    rem: &[u8],
) -> Option<Vec<Exp>> {
    // tokens from `pos`, greedily, longest first: (token, is a run, position after)
    let mut items: Vec<(usize, bool, usize)> = vec![];
    let mut j = pos;
    loop {
        match cur.get(j) {
            Some(Seg::Run(u, _)) => match ts.iter().position(|w| w == u) {
                Some(t) => {
                    j += 1;
                    items.push((t, true, j));
                }
                None => break,
            },
            Some(Seg::Cell(_)) => {
                let mut best: Option<(usize, usize)> = None;
                for (t, w) in ts.iter().enumerate() {
                    if !w.is_empty()
                        && cells_at(cur, j, w.len()).as_ref() == Some(w)
                        && best.is_none_or(|b| w.len() > b.1)
                    {
                        best = Some((t, w.len()));
                    }
                }
                match best {
                    Some((t, k)) => {
                        j += k;
                        items.push((t, false, j));
                    }
                    None => break,
                }
            }
            _ => break,
        }
    }
    let own = matches!(cur.get(j), Some(Seg::Star(cts, _)) if cts.iter().all(|u| ts.contains(u)));
    if own {
        if let Some(Seg::Star(cts, _)) = cur.get(j) {
            if cts.as_slice() != ts {
                star_rec(cur, steps, right, j, StarOp::Widen(ts.to_vec()));
            }
        }
    } else {
        // as many tokens as leave the pattern's cells after the star
        while !rem.is_empty() {
            let at = items.last().map_or(pos, |x| x.2);
            if cells_at(cur, at, rem.len()).as_deref() == Some(rem) {
                break;
            }
            items.pop()?;
        }
        j = items.last().map_or(pos, |x| x.2);
        star_rec(cur, steps, right, j, StarOp::New(ts.to_vec()));
    }
    for &(t, run, _) in items.iter().rev() {
        if run {
            j -= 1;
            star_rec(cur, steps, right, j, StarOp::Run(t));
        } else {
            j -= ts[t].len();
            star_rec(cur, steps, right, j, StarOp::Cells(t));
        }
    }
    match cur.get(pos) {
        Some(Seg::Star(_, es)) => Some(es.clone()),
        _ => None,
    }
}

fn cells_at(cur: &[Seg], pos: usize, k: usize) -> Option<Vec<u8>> {
    if pos + k > cur.len() {
        return None;
    }
    cur[pos..pos + k]
        .iter()
        .map(|s| match s {
            Seg::Cell(a) => Some(*a),
            _ => None,
        })
        .collect()
}

/// Fit side `s` of a configuration to side `p` of a node pattern: the reshaped segments and the
/// segments past the pattern, binding the pattern's variables.
fn fit_side(
    p: &Side,
    s: &Side,
    right: bool,
    steps: &mut Vec<Step>,
    binds: &mut [Option<Exp>],
) -> Option<(Vec<Seg>, Vec<Seg>)> {
    let mut cur = s.segs.clone();
    let mut i = 0;
    while i < cur.len() {
        if matches!(&cur[i], Seg::Run(u, e) if u.is_empty() || e.is_zero()) {
            reshape_rec(&mut cur, steps, right, 7, 0, i);
        } else {
            i += 1;
        }
    }
    let mut pos = 0;
    for (pi, ps) in p.segs.iter().enumerate() {
        match ps {
            Seg::Star(ts, pes) => {
                let vars: Vec<usize> = pes
                    .iter()
                    .map(|e| match node_var(e) {
                        Some((v, 0)) => Some(v),
                        _ => None,
                    })
                    .collect::<Option<_>>()?;
                let rem: Vec<u8> = p.segs[pi + 1..]
                    .iter()
                    .map(|x| match x {
                        Seg::Cell(a) => Some(*a),
                        _ => None,
                    })
                    .collect::<Option<_>>()?;
                let es = absorb_star(&mut cur, steps, right, pos, ts, &rem)?;
                for (t, v) in vars.iter().enumerate() {
                    if binds[*v].as_ref().is_some_and(|x| *x != es[t]) {
                        return None;
                    }
                    binds[*v] = Some(es[t].clone());
                }
                pos += 1;
            }
            Seg::Cell(a) => {
                match cur.get(pos)? {
                    Seg::Cell(b) if b == a => {}
                    Seg::Run(u, e) if e.c > 0 && u.first() == Some(a) => {
                        reshape_rec(&mut cur, steps, right, 0, 0, pos);
                    }
                    _ => return None,
                }
                pos += 1;
            }
            Seg::Run(u, pe) => {
                let (var, c) = node_var(pe)?;
                let k = u.len();
                // copies of `u` before a run of `u` are absorbed; copies with no run are folded
                while cells_at(&cur, pos, k).as_ref() == Some(u) {
                    let op = if matches!(cur.get(pos + k), Some(Seg::Run(v, _)) if v == u) {
                        2
                    } else {
                        4
                    };
                    reshape_rec(&mut cur, steps, right, op, k, pos);
                }
                match cur.get(pos) {
                    Some(Seg::Run(v, _)) if v == u => {}
                    _ => return None,
                }
                loop {
                    if cells_at(&cur, pos + 1, k).as_ref() == Some(u) {
                        reshape_rec(&mut cur, steps, right, 3, k, pos);
                    } else if matches!(cur.get(pos + 1), Some(Seg::Run(v, _)) if v == u) {
                        reshape_rec(&mut cur, steps, right, 5, 0, pos);
                    } else {
                        break;
                    }
                }
                let Seg::Run(_, e) = &cur[pos] else {
                    unreachable!()
                };
                if e.c < c {
                    return None;
                }
                let b = Exp {
                    c: e.c - c,
                    a: e.a.clone(),
                };
                if binds[var].as_ref().is_some_and(|x| *x != b) {
                    return None;
                }
                binds[var] = Some(b);
                pos += 1;
            }
        }
    }
    let extras = cur[pos..].to_vec();
    if !p.free && (s.free || !extras.is_empty()) {
        return None;
    }
    Some((cur, extras))
}

/// `d` as an instance of the node pattern `p`.
pub fn fit(p: &SCfg, d: &SCfg) -> Option<Fit> {
    if p.q != d.q {
        return None;
    }
    let k = p.nvars();
    let mut binds: Vec<Option<Exp>> = vec![None; k];
    let mut steps = vec![];
    let (sl, xl) = fit_side(&p.l, &d.l, false, &mut steps, &mut binds)?;
    let (sr, xr) = fit_side(&p.r, &d.r, true, &mut steps, &mut binds)?;
    let tau: Vec<Exp> = binds.into_iter().map(|b| b.unwrap_or_default()).collect();
    let end = SCfg {
        q: d.q,
        l: Side {
            segs: sl,
            free: d.l.free,
        },
        r: Side {
            segs: sr,
            free: d.r.free,
        },
    };
    Some(Fit {
        tau,
        steps,
        end,
        extra_l: xl,
        extra_r: xr,
    })
}

/// Fold repeated words of up to `kmax` cells (at least `min` copies, a run counting as two)
/// into runs.
fn fold(segs: &[Seg], kmax: usize, min: usize) -> Vec<Seg> {
    let mut out: Vec<Seg> = vec![];
    let mut i = 0;
    while i < segs.len() {
        let mut best: Option<(Vec<u8>, usize, Exp)> = None;
        for k in 1..=kmax {
            let Some(u) = cells_at(segs, i, k) else {
                break;
            };
            let mut j = i;
            let mut e = Exp::konst(0);
            let mut copies = 0;
            loop {
                if cells_at(segs, j, k).as_ref() == Some(&u) {
                    e = e.plus(1);
                    j += k;
                    copies += 1;
                } else if let Some(Seg::Run(v, f)) = segs.get(j) {
                    if *v == u {
                        e = e.add(f);
                        j += 1;
                        copies += 2;
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
            if copies >= min && best.as_ref().is_none_or(|b| j > b.1) {
                best = Some((u, j, e));
            }
        }
        match best {
            Some((u, j, e)) => {
                out.push(Seg::Run(u, e));
                i = j;
            }
            None => {
                out.push(segs[i].clone());
                i += 1;
            }
        }
    }
    out
}

/// Runs with their adjacent copies absorbed and neighbouring runs of one word merged, as
/// [`fit_side`] reshapes a configuration's side against a pattern's run.
fn normalize(segs: &[Seg]) -> Vec<Seg> {
    let mut cur: Vec<Seg> = segs
        .iter()
        .filter(|x| !matches!(x, Seg::Run(u, e) if u.is_empty() || e.is_zero()))
        .cloned()
        .collect();
    let mut steps = vec![];
    let mut pos = 0;
    while pos < cur.len() {
        if let Seg::Run(u, _) = cur[pos].clone() {
            let k = u.len();
            // absorb copies before the run
            while pos >= k && cells_at(&cur, pos - k, k).as_ref() == Some(&u) {
                reshape_rec(&mut cur, &mut steps, true, 2, k, pos - k);
                pos -= k;
            }
            loop {
                if cells_at(&cur, pos + 1, k).as_ref() == Some(&u) {
                    reshape_rec(&mut cur, &mut steps, true, 3, k, pos);
                } else if matches!(cur.get(pos + 1), Some(Seg::Run(v, _)) if *v == u) {
                    reshape_rec(&mut cur, &mut steps, true, 5, 0, pos);
                } else {
                    break;
                }
            }
        }
        pos += 1;
    }
    cur
}

/// A node pattern from a configuration: on each side the first `window` segments after
/// folding, every run's exponent a fresh variable plus (at most) 1.
fn generalize(d: &SCfg, opt: &Build, min: usize) -> SCfg {
    let mut next = 0;
    let mut side = |s: &Side| -> Side {
        let segs: Vec<Seg> = s
            .segs
            .iter()
            .filter(|x| !matches!(x, Seg::Run(u, e) if u.is_empty() || e.is_zero()))
            .cloned()
            .collect();
        let segs = if opt.fold > 0 {
            normalize(&fold(&normalize(&segs), opt.fold, min))
        } else {
            normalize(&segs)
        };
        // the window, stretched to keep every star
        let w = segs
            .iter()
            .rposition(|x| matches!(x, Seg::Star(..)))
            .map_or(opt.window, |k| opt.window.max(k + 1));
        let free = s.free || segs.len() > w;
        let segs = segs
            .into_iter()
            .take(w)
            .map(|x| match x {
                Seg::Run(u, e) => {
                    let v = Exp::var(next).plus(e.c.min(1));
                    next += 1;
                    Seg::Run(u, v)
                }
                Seg::Star(ts, _) => {
                    let es = (0..ts.len())
                        .map(|_| {
                            next += 1;
                            Exp::var(next - 1)
                        })
                        .collect();
                    Seg::Star(ts, es)
                }
                c => c,
            })
            .collect();
        Side { segs, free }
    };
    let r = side(&d.r);
    let l = side(&d.l);
    SCfg { q: d.q, l, r }
}

/// The pattern with every run's exponent replaced by its constant: equal shapes differ only in
/// how many copies each run must have.
fn shape(p: &SCfg) -> SCfg {
    let f = |s: &Side| Side {
        segs: s
            .segs
            .iter()
            .map(|x| match x {
                Seg::Run(u, _) => Seg::Run(u.clone(), Exp::konst(0)),
                Seg::Star(..) => Seg::Star(vec![], vec![]),
                c => c.clone(),
            })
            .collect(),
        free: s.free,
    };
    SCfg {
        q: p.q,
        l: f(&p.l),
        r: f(&p.r),
    }
}

/// `a` with each run's constant lowered to `b`'s where `b`'s is smaller, and each star over
/// the tokens of both (new tokens on fresh variables).
fn widen(a: &SCfg, b: &SCfg) -> SCfg {
    let mut next = a.nvars();
    let mut f = |x: &Side, y: &Side| Side {
        segs: x
            .segs
            .iter()
            .zip(&y.segs)
            .map(|(s, t)| match (s, t) {
                (Seg::Run(u, e), Seg::Run(_, f)) => Seg::Run(
                    u.clone(),
                    Exp {
                        c: e.c.min(f.c),
                        a: e.a.clone(),
                    },
                ),
                (Seg::Star(ta, ea), Seg::Star(tb, _)) => {
                    let (mut ts, mut es) = (ta.clone(), ea.clone());
                    for w in tb {
                        if !ts.contains(w) {
                            ts.push(w.clone());
                            es.push(Exp::var(next));
                            next += 1;
                        }
                    }
                    Seg::Star(ts, es)
                }
                (c, _) => c.clone(),
            })
            .collect(),
        free: x.free,
    };
    let l = f(&a.l, &b.l);
    let r = f(&a.r, &b.r);
    SCfg { q: a.q, l, r }
}

/// Whether `w` is a concatenation of the tokens.
fn parses(w: &[u8], ts: &[Vec<u8>]) -> bool {
    let mut ok = vec![false; w.len() + 1];
    ok[0] = true;
    for i in 0..w.len() {
        if ok[i] {
            for t in ts {
                if !t.is_empty() && w[i..].starts_with(t) {
                    ok[i + t.len()] = true;
                }
            }
        }
    }
    ok[w.len()]
}

/// Node `p` with a star where its own case's end `c` has a word `p` lacks: a node's
/// self-loop writes one token a round, and the star keeps them apart from its tails. On a side
/// that has a star, a word before the end's star that is not a token becomes one.
fn star_node(p: &SCfg, c: &SCfg, kmax: usize) -> Option<SCfg> {
    if p.q != c.q {
        return None;
    }
    let cells = |x: &[Seg]| -> Option<Vec<u8>> {
        x.iter()
            .map(|s| match s {
                Seg::Cell(a) => Some(*a),
                _ => None,
            })
            .collect()
    };
    for right in [true, false] {
        let (ps, cs) = if right { (&p.r, &c.r) } else { (&p.l, &c.l) };
        let cseg: Vec<Seg> = cs
            .segs
            .iter()
            .filter(|x| !matches!(x, Seg::Run(u, e) if u.is_empty() || e.is_zero()))
            .cloned()
            .collect();
        let pseg = &ps.segs;
        let a = pseg.iter().zip(&cseg).take_while(|(x, y)| x == y).count();
        let mut q = p.clone();
        let side = if right { &mut q.r } else { &mut q.l };
        if let Some(k) = pseg.iter().position(|x| matches!(x, Seg::Star(..))) {
            // a word before the end's own star, not a token yet
            let Some(jc) = cseg.iter().position(|x| matches!(x, Seg::Star(..))) else {
                continue;
            };
            if a < k || jc <= k {
                continue;
            }
            let Some(w) = cells(&cseg[k..jc]) else {
                continue;
            };
            let Seg::Star(ts, es) = &mut side.segs[k] else {
                unreachable!()
            };
            if w.len() > kmax || parses(&w, ts) {
                continue;
            }
            ts.push(w);
            es.push(Exp::var(p.nvars()));
        } else {
            let tail = pseg.len() - a;
            if cseg.len() <= pseg.len() || (ps.free && tail > 0) {
                continue;
            }
            let end = if ps.free {
                cseg.len()
            } else {
                cseg.len() - tail
            };
            if cseg[end..] != pseg[a..] {
                continue;
            }
            let Some(w) = cells(&cseg[a..end]) else {
                continue;
            };
            if w.is_empty() || w.len() > kmax {
                continue;
            }
            side.segs
                .insert(a, Seg::Star(vec![w], vec![Exp::var(p.nvars())]));
        }
        if fit(&q, c).is_some() {
            return Some(q);
        }
    }
    None
}

/* ---------- Graphs ---------- */

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exit {
    Halt,
    Marked,
    /// An instance of node `j` at `tau`, with these segments put in front of its tails.
    Node {
        j: usize,
        tau: Vec<Exp>,
        extra_l: Vec<Seg>,
        extra_r: Vec<Seg>,
    },
}

#[derive(Clone, Debug)]
pub struct Edge {
    pub from: usize,
    /// The case of node `from`: its pattern with exponent splits applied and cells split off
    /// the tails, or a tail closed.
    pub case: SCfg,
    /// Node `from`'s variables in terms of the case's.
    pub sigma: Vec<Exp>,
    /// The rule `case ⟹ end` in the book.
    pub rule: usize,
    pub exit: Exit,
}

#[derive(Clone, Debug)]
pub struct Graph {
    pub nodes: Vec<SCfg>,
    /// Each node's split tree, its leaves indices into `edges` (`None` if a case is open).
    pub trees: Vec<Option<macrorule::Tree>>,
    pub starts: usize,
    pub edges: Vec<Edge>,
    pub book: Book,
    /// Cases left without an exit: node, case, why.
    pub open: Vec<(usize, SCfg, String)>,
    /// Builds restarted after widening a node.
    pub restarts: usize,
}

/// Options of [`build`].
#[derive(Clone, Debug)]
pub struct Build {
    /// Segments kept on each side when a configuration becomes a node.
    pub window: usize,
    /// Tail and exponent splits along one case at most.
    pub depth: usize,
    pub max_nodes: usize,
    pub fuel: u64,
    /// Fold repeated words of up to this many cells into runs in new nodes (0: cells only).
    pub fold: usize,
    /// A configuration whose side is the blank end with at least this many cells past a node's
    /// pattern becomes a node of its own rather than spilling them into a tail (0: never).
    pub keep_closed: usize,
    /// The same for free sides: at most this many cells spill into a tail at an exit, else a new
    /// node (`u64::MAX`: no limit).
    pub max_extra: u64,
    pub max_restarts: usize,
    /// Seed nodes from concrete runs: this many random instances of each start node, run this
    /// many steps, each instance of a start node met on the way folded into runs (words of up
    /// to `fold` cells, at least three copies) and generalized.
    pub samples: usize,
    pub sample_steps: u64,
    /// Star segments from self-loops, over tokens of up to this many cells (0: none).
    pub stars: usize,
}

impl Default for Build {
    fn default() -> Self {
        Build {
            window: 3,
            depth: 6,
            max_nodes: 2000,
            fuel: 10_000,
            fold: 0,
            keep_closed: 0,
            max_extra: u64::MAX,
            max_restarts: 50,
            samples: 0,
            sample_steps: 2000,
            stars: 0,
        }
    }
}

impl Build {
    /// The fit leaves the configuration's information in the node, up to the limits.
    fn accepts(&self, f: &Fit, d: &SCfg, p: &SCfg) -> bool {
        let cells = |x: &[Seg]| -> u64 {
            x.iter()
                .map(|s| match s {
                    Seg::Cell(_) => 1,
                    Seg::Run(u, e) if e.is_const() => u.len() as u64 * e.c,
                    Seg::Run(..) | Seg::Star(..) => 1000,
                })
                .sum()
        };
        for (cs, ps, x) in [(&d.l, &p.l, &f.extra_l), (&d.r, &p.r, &f.extra_r)] {
            if self.stars > 0 && x.iter().any(|s| matches!(s, Seg::Star(..))) {
                // a star keeps a pass's output apart from the tail; spilling it undoes that
                return false;
            }
            let k = cells(x);
            if !cs.free && ps.free && self.keep_closed > 0 && k >= self.keep_closed as u64 {
                return false;
            }
            if cs.free && k > self.max_extra {
                return false;
            }
        }
        true
    }
}

/// The best fit of `c` among `nodes`: fewest cells spilled, then the longest pattern.
fn best_fit(nodes: &[SCfg], c: &SCfg) -> Option<(usize, Fit)> {
    let mut best: Option<(usize, Fit, (u64, usize))> = None;
    for (j, p) in nodes.iter().enumerate() {
        let Some(f) = fit(p, c) else { continue };
        let key = (
            f.extra_cells(),
            usize::MAX - p.l.segs.len() - p.r.segs.len(),
        );
        if best.as_ref().is_none_or(|b| key < b.2) {
            best = Some((j, f, key));
        }
    }
    best.map(|(j, f, _)| (j, f))
}

enum Built {
    Done(Graph),
    /// The nodes so far, node `j` widened: build again.
    Widen(usize, Vec<SCfg>),
}

/// Concrete instances of a cell-only start node (left nearest first, right from the head).
fn on_start(p: &SCfg, q: u8, l: &[u8], r: &[u8]) -> bool {
    let cells = |s: &Side| -> Option<Vec<u8>> {
        s.segs
            .iter()
            .map(|x| match x {
                Seg::Cell(a) => Some(*a),
                _ => None,
            })
            .collect()
    };
    let (Some(pl), Some(pr)) = (cells(&p.l), cells(&p.r)) else {
        return false;
    };
    let side = |pat: &[u8], free: bool, t: &[u8]| {
        let mut t = t.to_vec();
        while t.len() < pat.len() {
            t.push(0);
        }
        t.starts_with(pat) && (free || t[pat.len()..].iter().all(|&x| x == 0))
    };
    p.q == q && side(&pl, p.l.free, l) && side(&pr, p.r.free, r)
}

/// Seed patterns from concrete runs (see [`Build::samples`]), deduplicated by shape.
fn seed_nodes(m: &Machine, starts: &[SCfg], opt: &Build) -> Vec<SCfg> {
    let mut st = 0x9e3779b97f4a7c15u64;
    let mut rnd = |k: u64| {
        st ^= st << 13;
        st ^= st >> 7;
        st ^= st << 17;
        st % k
    };
    let n = m.symbols as u64;
    let mut out: Vec<SCfg> = vec![];
    let trim = |v: &mut Vec<u8>| {
        while v.last() == Some(&0) {
            v.pop();
        }
    };
    for p in starts {
        for _ in 0..opt.samples {
            let mut tail = |free: bool| -> Vec<u8> {
                if !free {
                    return vec![];
                }
                let len = rnd(13);
                (0..len).map(|_| rnd(n) as u8).collect()
            };
            let tl = tail(p.l.free);
            let tr = tail(p.r.free);
            let (mut q, mut l, mut r) = macrorule::instance(p, &[], &tl, &tr);
            for t in 0..opt.sample_steps {
                if t > 0 && starts.iter().any(|s| on_start(s, q, &l, &r)) {
                    let (mut l2, mut r2) = (l.clone(), r.clone());
                    trim(&mut l2);
                    trim(&mut r2);
                    if r2.is_empty() {
                        r2.push(0);
                    }
                    let c = SCfg {
                        q,
                        l: Side {
                            segs: macrorule::cells(&l2),
                            free: false,
                        },
                        r: Side {
                            segs: macrorule::cells(&r2),
                            free: false,
                        },
                    };
                    let g = generalize(&c, opt, 3);
                    if g.nvars() > 0 {
                        let sh = shape(&g);
                        match out.iter().position(|d| shape(d) == sh) {
                            Some(k) => out[k] = widen(&out[k], &g),
                            None => out.push(g),
                        }
                    }
                }
                let a = r.first().copied().unwrap_or(0);
                match m.trans(q, a) {
                    crate::tm::Action::Halt => break,
                    crate::tm::Action::Step { write, dir, next } => {
                        if r.is_empty() {
                            r.push(0);
                        }
                        r[0] = write;
                        match dir {
                            crate::tm::Dir::Right => {
                                let w = r.remove(0);
                                l.insert(0, w);
                            }
                            crate::tm::Dir::Left => {
                                let b = if l.is_empty() { 0 } else { l.remove(0) };
                                r.insert(0, b);
                            }
                        }
                        q = next;
                    }
                }
            }
        }
    }
    out
}

/// Build the graph from `starts`, adding a node wherever a case runs `depth` splits without
/// reaching one, or reaches one only by spilling more than the options allow; a new node of the
/// shape of an old one widens the old one, and the build starts again.
pub fn build(m: &Machine, closed: Option<&Closed>, starts: Vec<SCfg>, opt: &Build) -> Graph {
    let nstarts = starts.len();
    let seeds = if opt.samples > 0 {
        seed_nodes(m, &starts, opt)
    } else {
        vec![]
    };
    let mut nodes = starts;
    nodes.extend(seeds);
    let nstarts_keep = nodes.len();
    let mut restarts = 0;
    loop {
        match build_once(m, closed, nodes.clone(), nstarts, opt) {
            Built::Done(mut g) => {
                g.restarts = restarts;
                return g;
            }
            Built::Widen(j, mut ns) => {
                // keep the nodes up to the widened one; later ones may have come from its edges
                ns.truncate(nstarts_keep.max(j + 1));
                nodes = ns;
                restarts += 1;
                if restarts > opt.max_restarts {
                    let mut g = match build_once(m, closed, nodes.clone(), nstarts, opt) {
                        Built::Done(g) => g,
                        Built::Widen(..) => Graph {
                            nodes: nodes.clone(),
                            trees: vec![],
                            starts: nstarts,
                            edges: vec![],
                            book: Book::default(),
                            open: vec![(0, nodes[0].clone(), "restart limit".into())],
                            restarts,
                        },
                    };
                    g.restarts = restarts;
                    return g;
                }
            }
        }
    }
}

fn build_once(
    m: &Machine,
    closed: Option<&Closed>,
    starts: Vec<SCfg>,
    nstarts: usize,
    opt: &Build,
) -> Built {
    let mut g = Graph {
        starts: nstarts,
        trees: vec![],
        nodes: starts,
        edges: vec![],
        book: Book::default(),
        open: vec![],
        restarts: 0,
    };
    let popt = Prove {
        drive: Drive {
            fuel: opt.fuel,
            ctx: 0,
        },
        depth: opt.depth,
        split_tails: true,
    };
    let mut i = 0;
    while i < g.nodes.len() {
        let node = g.nodes[i].clone();
        let nodes_now = g.nodes.clone();
        let stop = |c: &SCfg| {
            nodes_now.iter().any(|p| fit(p, c).is_some()) || closed.is_some_and(|a| a.marked(c))
        };
        let (cases, tree) = macrorule::prove_tree(m, &mut g.book, &node, &stop, &popt);
        let mut at: Vec<usize> = vec![];
        for case in cases {
            at.push(g.edges.len());
            let (c, steps) = match (&case.end, case.rule) {
                (End::Halted, Some(j)) => {
                    g.edges.push(Edge {
                        from: i,
                        case: case.lhs,
                        sigma: case.sigma,
                        rule: j,
                        exit: Exit::Halt,
                    });
                    continue;
                }
                (End::At(c), Some(j)) => {
                    if closed.is_some_and(|a| a.marked(c)) {
                        g.edges.push(Edge {
                            from: i,
                            case: case.lhs,
                            sigma: case.sigma,
                            rule: j,
                            exit: Exit::Marked,
                        });
                        continue;
                    }
                    (c.clone(), case.steps.clone())
                }
                (End::Stuck(why, c), None) => {
                    if matches!(why, macrorule::Why::Run(..)) || case.steps.is_empty() {
                        g.open.push((i, case.lhs, format!("{why:?}")));
                        continue;
                    }
                    (c.clone(), case.steps.clone())
                }
                (end, _) => {
                    g.open.push((i, case.lhs, format!("{end:?}")));
                    continue;
                }
            };
            if opt.stars > 0 {
                if let Some(q) = star_node(&g.nodes[i], &c, opt.stars) {
                    g.nodes[i] = q;
                    return Built::Widen(i, g.nodes);
                }
            }
            // An accepted fit to a node, else a new node (or a widened old one).
            let mut hit = best_fit(&g.nodes, &c).filter(|(k, f)| opt.accepts(f, &c, &g.nodes[*k]));
            if hit.is_none() {
                let fresh = generalize(&c, opt, 2);
                let sh = shape(&fresh);
                if let Some(k) = g.nodes.iter().position(|d| shape(d) == sh) {
                    let w = widen(&g.nodes[k], &fresh);
                    if w != g.nodes[k] {
                        g.nodes[k] = w;
                        return Built::Widen(k, g.nodes);
                    }
                    hit = fit(&g.nodes[k], &c).map(|f| (k, f));
                } else if g.nodes.len() < opt.max_nodes {
                    g.nodes.push(fresh);
                    let k = g.nodes.len() - 1;
                    hit = fit(&g.nodes[k], &c).map(|f| (k, f));
                } else {
                    // over the node limit: take any fit at all
                    hit = best_fit(&g.nodes, &c);
                }
            }
            let Some((k, f)) = hit else {
                g.open.push((i, case.lhs, "no node".into()));
                continue;
            };
            let mut cert = steps;
            cert.extend(f.steps.iter().cloned());
            let rule = Rule {
                lhs: case.lhs.clone(),
                rhs: Some(f.end.clone()),
            };
            let cert = Cert::Direct(cert);
            if !macrorule::check_rule(m, &g.book.plain(), &rule, &cert) {
                g.open.push((i, case.lhs, "certificate failed".into()));
                continue;
            }
            let j = g.book.add(rule, cert);
            g.edges.push(Edge {
                from: i,
                case: case.lhs,
                sigma: case.sigma,
                rule: j,
                exit: Exit::Node {
                    j: k,
                    tau: f.tau,
                    extra_l: f.extra_l,
                    extra_r: f.extra_r,
                },
            });
        }
        at.push(g.edges.len());
        let edge_of: Vec<Option<usize>> = (0..at.len() - 1)
            .map(|k| (at[k + 1] > at[k]).then_some(at[k]))
            .collect();
        g.trees.push(relabel(&tree, &edge_of));
        i += 1;
    }
    Built::Done(g)
}

/// The tree with case indices replaced by edge indices, `None` if a case has no edge.
fn relabel(t: &macrorule::Tree, edge_of: &[Option<usize>]) -> Option<macrorule::Tree> {
    use macrorule::Tree;
    Some(match t {
        Tree::Leaf(k) => Tree::Leaf(edge_of[*k]?),
        Tree::Var(v, z, s) => Tree::Var(
            *v,
            Box::new(relabel(z, edge_of)?),
            Box::new(relabel(s, edge_of)?),
        ),
        Tree::Tail(r, b, ks) => Tree::Tail(
            *r,
            Box::new(relabel(b, edge_of)?),
            ks.iter()
                .map(|k| relabel(k, edge_of))
                .collect::<Option<Vec<_>>>()?,
        ),
        Tree::Star(r, b, ks) => Tree::Star(
            *r,
            match b {
                Some(b) => Some(Box::new(relabel(b, edge_of)?)),
                None => None,
            },
            ks.iter()
                .map(|k| relabel(k, edge_of))
                .collect::<Option<Vec<_>>>()?,
        ),
    })
}

/// `a - b`, if every coefficient and the constant of `b` are at most `a`'s.
fn exp_sub(a: &Exp, b: &Exp) -> Option<Exp> {
    let k = a.a.len().max(b.a.len());
    let at = |v: &[u64], i: usize| v.get(i).copied().unwrap_or(0);
    let mut c = Exp::konst(a.c.checked_sub(b.c)?);
    c.a = (0..k)
        .map(|i| at(&a.a, i).checked_sub(at(&b.a, i)))
        .collect::<Option<Vec<_>>>()?;
    while c.a.last() == Some(&0) {
        c.a.pop();
    }
    Some(c)
}

/// The symbol counts of segments, affine in the variables: per symbol `(constant, coefficients)`.
fn seg_counts(segs: &[Seg], n: usize) -> Vec<Exp> {
    let mut c = vec![Exp::konst(0); n];
    for s in segs {
        match s {
            Seg::Cell(a) => c[*a as usize] = c[*a as usize].plus(1),
            Seg::Run(u, e) => {
                for &a in u {
                    c[a as usize] = c[a as usize].add(e);
                }
            }
            Seg::Star(ts, es) => {
                for (u, e) in ts.iter().zip(es) {
                    for &a in u {
                        c[a as usize] = c[a as usize].add(e);
                    }
                }
            }
        }
    }
    c
}

/// `e` over named variables, plus the variable `var` if given.
fn aff_text(e: &Exp, names: &[String], var: Option<&str>) -> String {
    let mut parts = vec![];
    for (i, &x) in e.a.iter().enumerate() {
        if x == 0 {
            continue;
        }
        let v = &names[i];
        parts.push(if x == 1 { v.clone() } else { format!("{x}{v}") });
    }
    if let Some(v) = var {
        parts.push(v.to_string());
    }
    if e.c != 0 || parts.is_empty() {
        parts.push(e.c.to_string());
    }
    parts.join("+")
}

impl Graph {
    pub fn node_name(&self, i: usize) -> String {
        format!("N{i}")
    }

    /// The quantities of node `i`: its variables, then for each free side one per symbol, the
    /// number of that symbol in the tail.
    pub fn quantities(&self, i: usize, n: usize) -> Vec<String> {
        let d = &self.nodes[i];
        let mut q: Vec<String> = (0..d.nvars()).map(|k| format!("x{k}")).collect();
        for (free, p) in [(d.l.free, 'l'), (d.r.free, 'r')] {
            if free {
                q.extend((0..n).map(|a| format!("{p}{a}")));
            }
        }
        q
    }

    /// The graph as a linear transition graph over [`Graph::quantities`]. An edge's variables
    /// are its case's variables (`y0 …`, those of the source node after its splits) and the
    /// symbol counts of its case's tails (`a0 …` left, `b0 …` right).
    pub fn ltg(&self, n: usize) -> String {
        let mut out = String::new();
        for (i, d) in self.nodes.iter().enumerate() {
            let _ = writeln!(
                out,
                "node {} {}   # {}",
                self.node_name(i),
                self.quantities(i, n).join(" "),
                d.text(&[])
            );
        }
        for (e_i, e) in self.edges.iter().enumerate() {
            let Exit::Node {
                j,
                tau,
                extra_l,
                extra_r,
            } = &e.exit
            else {
                continue;
            };
            let src = &self.nodes[e.from];
            let dst = &self.nodes[*j];
            let k = src.nvars();
            let names: Vec<String> = (0..k.max(e.case.nvars()))
                .map(|i| format!("y{i}"))
                .collect();
            let mut sargs: Vec<String> =
                e.sigma.iter().map(|s| aff_text(s, &names, None)).collect();
            let mut dargs: Vec<String> = tau.iter().map(|t| aff_text(t, &names, None)).collect();
            for (sp, dp, cs, extra, v) in [
                (&src.l, &dst.l, &e.case.l, extra_l, 'a'),
                (&src.r, &dst.r, &e.case.r, extra_r, 'b'),
            ] {
                // the cells the case took from the source's tail: its counts less the source's
                let whole = seg_counts(&cs.segs, n);
                let own = seg_counts(&sp.subst_pub(&e.sigma).segs, n);
                let pre: Vec<Exp> = whole
                    .iter()
                    .zip(&own)
                    .map(|(w, o)| exp_sub(w, o).expect("a case extends its node"))
                    .collect();
                let ex = seg_counts(extra, n);
                for a in 0..n {
                    let var = format!("{v}{a}");
                    let var = cs.free.then_some(var.as_str());
                    if sp.free {
                        sargs.push(aff_text(&pre[a], &names, var));
                    }
                    if dp.free {
                        dargs.push(aff_text(&ex[a], &names, var));
                    }
                }
            }
            let _ = writeln!(
                out,
                "e{e_i}: {}({}) -> {}({})",
                self.node_name(e.from),
                sargs.join(", "),
                self.node_name(*j),
                dargs.join(", ")
            );
        }
        out
    }

    pub fn summary(&self) -> String {
        let (mut h, mut mk, mut nd) = (0, 0, 0);
        for e in &self.edges {
            match e.exit {
                Exit::Halt => h += 1,
                Exit::Marked => mk += 1,
                Exit::Node { .. } => nd += 1,
            }
        }
        format!(
            "{} nodes ({} start), {} edges ({h} halt, {mk} closed set, {nd} to nodes), {} open, {} rules, {} restarts",
            self.nodes.len(),
            self.starts,
            self.edges.len(),
            self.open.len(),
            self.book.rules.len(),
            self.restarts
        )
    }
}

/* ---------- Concrete validation ---------- */

impl Closed {
    fn class(&self, cells: &[u8], left: bool) -> usize {
        let (d, n) = (if left { &self.dl } else { &self.dr }, self.n);
        let mut a = 0usize;
        for &x in cells.iter().rev() {
            a = d[a * n + x as usize] as usize;
        }
        a
    }
    /// The concrete configuration (left nearest first, right from the head) is in the closed set.
    pub fn contains(&self, q: u8, l: &[u8], r: &[u8]) -> bool {
        let h = r.first().copied().unwrap_or(0);
        let rr = if r.is_empty() { &[][..] } else { &r[1..] };
        Self::bit(
            &self.nonhalt,
            self.idx(
                self.class(l, true),
                q as usize,
                h as usize,
                self.class(rr, false),
            ),
        )
    }
}

/// The case's variables at node values `nu`, if the case's substitution takes them.
fn invert_sigma(sigma: &[Exp], nu: &[u64]) -> Option<Vec<u64>> {
    let mut y = vec![0u64; sigma.len()];
    for (i, s) in sigma.iter().enumerate() {
        match node_var(s) {
            Some((v, c)) if v == i => {
                if nu[i] < c {
                    return None;
                }
                y[i] = nu[i] - c;
            }
            None if s.is_const() => {
                if nu[i] != s.c {
                    return None;
                }
            }
            _ => return None,
        }
    }
    Some(y)
}

/// The tail of a case side at the case's variables `y`, given the whole concrete side of the
/// node's instance (its pattern's cells, then its tail): the case's cells must start it.
fn case_rest(case: &Side, y: &[u64], whole: &[u8]) -> Option<Vec<u8>> {
    let pre = case.cells(y);
    let rest = whole.strip_prefix(pre.as_slice())?;
    if case.free {
        Some(rest.to_vec())
    } else if rest.is_empty() {
        Some(vec![])
    } else {
        None
    }
}

impl Graph {
    /// Check `samples` random instances of every node concretely: exactly one case matches,
    /// and the machine does what the case's exit says. Returns the failures. An instance no
    /// case matches, at a node with open cases, is skipped.
    pub fn validate(
        &self,
        m: &Machine,
        closed: Option<&Closed>,
        samples: usize,
        seed: u64,
    ) -> Vec<String> {
        let mut st = seed | 1;
        let mut rnd = |k: u64| {
            st ^= st << 13;
            st ^= st >> 7;
            st ^= st << 17;
            st % k
        };
        let n = m.symbols as u64;
        let mut bad = vec![];
        for (i, node) in self.nodes.iter().enumerate() {
            let edges: Vec<&Edge> = self.edges.iter().filter(|e| e.from == i).collect();
            for _ in 0..samples {
                let nu: Vec<u64> = (0..node.nvars()).map(|_| rnd(6)).collect();
                let gen = |free: bool, rnd: &mut dyn FnMut(u64) -> u64| -> Vec<u8> {
                    if !free {
                        return vec![];
                    }
                    let len = rnd(10);
                    (0..len).map(|_| rnd(n) as u8).collect()
                };
                let tl = gen(node.l.free, &mut rnd);
                let tr = gen(node.r.free, &mut rnd);
                let mut wl = node.l.cells(&nu);
                wl.extend(&tl);
                let mut wr = node.r.cells(&nu);
                wr.extend(&tr);
                let hits: Vec<Hit> = edges
                    .iter()
                    .filter_map(|e| {
                        let y = invert_sigma(&e.sigma, &nu)?;
                        let cl = case_rest(&e.case.l, &y, &wl)?;
                        let cr = case_rest(&e.case.r, &y, &wr)?;
                        Some((*e, y, cl, cr))
                    })
                    .collect();
                if hits.is_empty() && self.open.iter().any(|o| o.0 == i) {
                    // most likely an instance of one of this node's open cases
                    continue;
                }
                let starred = node
                    .l
                    .segs
                    .iter()
                    .chain(&node.r.segs)
                    .any(|x| matches!(x, Seg::Star(..)));
                if hits.is_empty() || hits.len() > 1 && !starred {
                    bad.push(format!(
                        "N{i} at {nu:?} tails {tl:?} {tr:?}: {} cases match",
                        hits.len()
                    ));
                    continue;
                }
                // with stars, tokens can spell one tape in two ways: every case it matches holds
                for (e, y, cl, cr) in &hits {
                    let rule = &self.book.rules[e.rule].0;
                    // the case is the node's instance
                    if macrorule::instance(&e.case, y, cl, cr)
                        != macrorule::instance(node, &nu, &tl, &tr)
                    {
                        bad.push(format!(
                            "N{i} at {nu:?}: case {} is not the instance",
                            e.case.text(&[])
                        ));
                        continue;
                    }
                    let ok = match &e.exit {
                        Exit::Halt => macrorule::concrete_holds(m, rule, y, cl, cr, 1_000_000),
                        Exit::Marked => {
                            let d = rule.rhs.as_ref().unwrap();
                            let (q, l, r) = macrorule::instance(d, y, cl, cr);
                            macrorule::concrete_holds(m, rule, y, cl, cr, 1_000_000)
                                && closed.is_some_and(|a| a.contains(q, &l, &r))
                        }
                        Exit::Node {
                            j,
                            tau,
                            extra_l,
                            extra_r,
                        } => {
                            let dst = &self.nodes[*j];
                            let d = rule.rhs.as_ref().unwrap();
                            let ex = |x: &[Seg]| {
                                Side {
                                    segs: x.to_vec(),
                                    free: false,
                                }
                                .cells(y)
                            };
                            let mut nl = ex(extra_l);
                            if d.l.free {
                                nl.extend(cl);
                            }
                            let mut nr = ex(extra_r);
                            if d.r.free {
                                nr.extend(cr);
                            }
                            let tv: Vec<u64> = tau.iter().map(|t| t.eval(y)).collect();
                            let target = macrorule::instance(dst, &tv, &nl, &nr);
                            let got = macrorule::instance(d, y, cl, cr);
                            let shape_ok =
                                (dst.l.free || nl.is_empty()) && (dst.r.free || nr.is_empty());
                            shape_ok
                                && target == got
                                && macrorule::concrete_holds(m, rule, y, cl, cr, 1_000_000)
                        }
                    };
                    if !ok {
                        bad.push(format!(
                            "N{i} at {nu:?} tails {tl:?} {tr:?}: exit {:?} fails",
                            e.exit
                        ));
                    }
                }
            }
        }
        bad
    }
}

/// An edge whose case matches a sampled instance: the edge, the case's variables, its tails.
type Hit<'a> = (&'a Edge, Vec<u64>, Vec<u8>, Vec<u8>);

/* ---------- Lean ---------- */

fn hex_of(bits: &[bool]) -> String {
    let mut k = bits.len();
    while k > 0 && !bits[k - 1] {
        k -= 1;
    }
    if k == 0 {
        return "0".into();
    }
    let mut out = String::from("0x");
    let digits = k.div_ceil(4);
    for d in (0..digits).rev() {
        let mut v = 0u32;
        for b in 0..4 {
            if bits.get(d * 4 + b).copied().unwrap_or(false) {
                v |= 1 << b;
            }
        }
        out.push(std::char::from_digit(v, 16).unwrap());
    }
    out
}

fn nat_list_lean(v: &[u32]) -> String {
    format!(
        "[{}]",
        v.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn lean_tree(t: &macrorule::Tree) -> Result<String, String> {
    use macrorule::Tree;
    Ok(match t {
        Tree::Leaf(e) => format!(".leaf {e}"),
        Tree::Var(..) => return Err("exponent splits are not in Utmost.MacroGraph".into()),
        Tree::Star(..) => return Err("star splits are not in Utmost.MacroGraph".into()),
        Tree::Tail(r, b, ks) => {
            let mut chain = ".done".to_string();
            for k in ks.iter().rev() {
                chain = format!("(.cell ({}) {chain})", lean_tree(k)?);
            }
            format!(".tail {r} ({}) {chain}", lean_tree(b)?)
        }
    })
}

impl Graph {
    /// A Lean module checking the graph: the machine, the closed set and exempt marks, the
    /// graph, and `graph_check : graph.check machine closed exempt = true`.
    pub fn emit_lean(&self, m: &Machine, a: &Closed, ns: &str) -> Result<String, String> {
        let starred = |c: &SCfg| {
            c.l.segs
                .iter()
                .chain(&c.r.segs)
                .any(|x| matches!(x, Seg::Star(..)))
        };
        if self.nodes.iter().any(starred) {
            return Err("star segments are not in Utmost.Macro yet".into());
        }
        let (mm, n) = (m.states, m.symbols);
        let mut out = format!("import Utmost.MacroGraph\n\nnamespace {ns}\n\n");
        out.push_str(&crate::emit::emit_lean(m, "machine"));
        let _ = writeln!(
            out,
            "\ndef closed : Utmost.Mitm :=\n  Utmost.Mitm.ofTables {} {} {} {} {} {} {}\n",
            a.m,
            a.n,
            a.kl,
            a.kr,
            nat_list_lean(&a.dl),
            nat_list_lean(&a.dr),
            hex_of(&a.nonhalt)
        );
        let _ = writeln!(
            out,
            "def exempt : Nat → Nat → Nat → Nat → Bool :=\n  Utmost.Mitm.marksOfBits {} {} {} {}\n",
            a.m,
            a.n,
            a.kr,
            hex_of(&a.marks)
        );
        let reach = |d: &[u32], k: usize| -> Vec<u32> {
            let r = Closed::reach(d, k, a.n);
            (0..k as u32).filter(|&i| r[i as usize]).collect()
        };
        let _ = writeln!(out, "def graph : Utmost.MacroGraph.Graph {mm} {n} where");
        let nodes: Vec<String> = self.nodes.iter().map(macrorule::lean_cfg).collect();
        let _ = writeln!(out, "  nodes := [\n    {}]", nodes.join(",\n    "));
        let _ = writeln!(out, "  starts := {}", self.starts);
        let mut rules = vec![];
        for (r, c) in &self.book.rules {
            let rhs = match &r.rhs {
                Some(d) => format!("some {}", macrorule::lean_cfg(d)),
                None => "none".into(),
            };
            let cert = match c {
                Cert::Direct(ss) => format!(".direct {}", macrorule::lean_steps(ss)),
                Cert::Induct(k, b, st) => format!(
                    ".induct {k} {} {}",
                    macrorule::lean_steps(b),
                    macrorule::lean_steps(st)
                ),
            };
            rules.push(format!(
                "(⟨{}, {rhs}⟩, {cert})",
                macrorule::lean_cfg(&r.lhs)
            ));
        }
        let _ = writeln!(out, "  rules := [\n    {}]", rules.join(",\n    "));
        let edges: Vec<String> = self
            .edges
            .iter()
            .map(|e| {
                let x = match &e.exit {
                    Exit::Halt => ".halt".to_string(),
                    Exit::Marked => ".marked".to_string(),
                    Exit::Node { j, .. } => format!("(.node {j})"),
                };
                format!("⟨{}, {}, {x}⟩", e.from, e.rule)
            })
            .collect();
        let _ = writeln!(out, "  edges := [\n    {}]", edges.join(",\n    "));
        let mut splits = vec![];
        for (i, t) in self.trees.iter().enumerate() {
            let t = t.as_ref().ok_or(format!("node N{i} has an open case"))?;
            splits.push(lean_tree(t)?);
        }
        let _ = writeln!(out, "  splits := [\n    {}]", splits.join(",\n    "));
        let _ = writeln!(out, "  SL := {}", nat_list_lean(&reach(&a.dl, a.kl)));
        let _ = writeln!(out, "  SR := {}\n", nat_list_lean(&reach(&a.dr, a.kr)));
        let _ = writeln!(
            out,
            "theorem graph_check : graph.check machine closed exempt = true := by decide +kernel\n"
        );
        let _ = writeln!(
            out,
            "/-- `hE` for `closed` and `exempt`, given that `graph.ltg` has no infinite path. -/\n\
             theorem hE (hwf : WellFounded (fun t s => Utmost.Ltg.Step graph.ltg s t)) :\n    \
             ∀ q t, (closed.mark exempt).inN q t = true →\n      \
             Utmost.Rank.Reaches machine (Utmost.Rank.settled closed) (.running q t) :=\n  \
             graph.hE graph_check hwf\n\nend {ns}"
        );
        Ok(out)
    }
}

const USAGE: &str = "usage: utmost macro-graph <SPEC> [--closed <LEAN FILE>] [--from <CFG>]...
                     [--window <W>] [--depth <D>] [--max-nodes <N>] [--forced <K>]
                     [--fold <K>] [--keep-closed <K>] [--max-extra <K>]
                     [--sample <K>] [--sample-steps <T>] [--stars <K>]
                     [--max-restarts <K>]
                     [--ltg <FILE>] [--lean <FILE>] [--verbose] [--validate <K>]
Builds a macro graph from the start nodes: --from configurations, else one node per exempt
class of the closed set in the Lean file (Mitm.ofTables and marksOfBits), its forced cells
up to K (default 4) on each side.
Run-length nodes: --fold K folds repeated words of up to K cells into runs `(u)^(x+1)` in new
nodes (the window then counts segments); --keep-closed K makes a new node of a configuration
rather than spill K or more cells of a blank-ended side into a tail; --max-extra K the same for
more than K cells onto a free tail.
Star segments (experimental, no Lean form yet): --stars K puts a star `{w1|w2|...}^(counts)`
where a node's own case writes a word of up to K cells, so what a pass writes stays apart from
its tails up to token order; --sample K seeds nodes from concrete runs.";

pub fn run_cli(args: &[String]) -> Result<(), String> {
    let spec = args.first().ok_or(USAGE)?;
    let m = Machine::parse_standard(spec).map_err(|e| e.to_string())?;
    let mut closed: Option<Closed> = None;
    let mut froms: Vec<String> = vec![];
    let mut opt = Build::default();
    let mut forced = 4;
    let mut ltg: Option<String> = None;
    let mut verbose = false;
    let mut validate = 0usize;
    let mut lean_out: Option<String> = None;
    let mut i = 1;
    let val = |i: usize| -> Result<&String, String> {
        args.get(i)
            .ok_or_else(|| format!("{} needs a value", args[i - 1]))
    };
    while i < args.len() {
        match args[i].as_str() {
            "--closed" => {
                let text = std::fs::read_to_string(val(i + 1)?).map_err(|e| e.to_string())?;
                closed = Some(Closed::parse_lean(&text)?);
                i += 1;
            }
            "--from" => {
                froms.push(val(i + 1)?.clone());
                i += 1;
            }
            "--window" => {
                opt.window = val(i + 1)?.parse().map_err(|_| "bad --window")?;
                i += 1;
            }
            "--depth" => {
                opt.depth = val(i + 1)?.parse().map_err(|_| "bad --depth")?;
                i += 1;
            }
            "--max-nodes" => {
                opt.max_nodes = val(i + 1)?.parse().map_err(|_| "bad --max-nodes")?;
                i += 1;
            }
            "--fold" => {
                opt.fold = val(i + 1)?.parse().map_err(|_| "bad --fold")?;
                i += 1;
            }
            "--keep-closed" => {
                opt.keep_closed = val(i + 1)?.parse().map_err(|_| "bad --keep-closed")?;
                i += 1;
            }
            "--max-restarts" => {
                opt.max_restarts = val(i + 1)?.parse().map_err(|_| "bad --max-restarts")?;
                i += 1;
            }
            "--stars" => {
                opt.stars = val(i + 1)?.parse().map_err(|_| "bad --stars")?;
                i += 1;
            }
            "--sample" => {
                opt.samples = val(i + 1)?.parse().map_err(|_| "bad --sample")?;
                i += 1;
            }
            "--sample-steps" => {
                opt.sample_steps = val(i + 1)?.parse().map_err(|_| "bad --sample-steps")?;
                i += 1;
            }
            "--max-extra" => {
                opt.max_extra = val(i + 1)?.parse().map_err(|_| "bad --max-extra")?;
                i += 1;
            }
            "--forced" => {
                forced = val(i + 1)?.parse().map_err(|_| "bad --forced")?;
                i += 1;
            }
            "--ltg" => {
                ltg = Some(val(i + 1)?.clone());
                i += 1;
            }
            "--verbose" => verbose = true,
            "--lean" => {
                lean_out = Some(val(i + 1)?.clone());
                i += 1;
            }
            "--validate" => {
                validate = val(i + 1)?.parse().map_err(|_| "bad --validate")?;
                i += 1;
            }
            f => return Err(format!("unknown flag '{f}'\n{USAGE}")),
        }
        i += 1;
    }
    let mut starts = vec![];
    for f in &froms {
        let mut names = vec![];
        starts.push(macrorule::parse_cfg(f, m.symbols, &mut names)?);
    }
    if starts.is_empty() {
        let c = closed.as_ref().ok_or("give --from or --closed")?;
        starts = c.start_nodes(forced);
    }
    for s in &starts {
        println!("start {}", s.text(&[]));
    }
    let g = build(&m, closed.as_ref(), starts, &opt);
    println!("{}", g.summary());
    if verbose {
        for (i, d) in g.nodes.iter().enumerate() {
            println!("N{i}: {}", d.text(&[]));
        }
        for e in &g.edges {
            let to = match &e.exit {
                Exit::Halt => "halt".to_string(),
                Exit::Marked => "closed set".to_string(),
                Exit::Node { j, .. } => format!("N{j}"),
            };
            println!("  N{} case {}  -> {to}", e.from, e.case.text(&[]));
        }
    }
    for (i, c, why) in g.open.iter().take(20) {
        println!("open N{i} case {}: {why}", c.text(&[]));
    }
    if validate > 0 {
        let bad = g.validate(&m, closed.as_ref(), validate, 0x5eed);
        println!(
            "validate: {} nodes x {validate} random instances, {} failures",
            g.nodes.len(),
            bad.len()
        );
        for b in bad.iter().take(10) {
            println!("  {b}");
        }
    }
    if let Some(path) = lean_out {
        let c = closed.as_ref().ok_or("--lean needs --closed")?;
        let stem = std::path::Path::new(&path)
            .file_stem()
            .and_then(|x| x.to_str())
            .unwrap_or("Graph")
            .to_string();
        let ns = format!("MacroGraphTest.{stem}");
        std::fs::write(&path, g.emit_lean(&m, c, &ns)?).map_err(|e| e.to_string())?;
        println!("wrote {path}");
    }
    if let Some(path) = ltg {
        std::fs::write(&path, g.ltg(m.symbols as usize)).map_err(|e| e.to_string())?;
        println!("wrote {path}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn t26_graph_closes_and_validates() {
        let m = Machine::parse_standard("1LB---_1RC0RB_1LD1LC_1RB0LA").unwrap();
        let start = macrorule::parse_cfg("… C 0 1 …", m.symbols, &mut vec![]).unwrap();
        let g = build(&m, None, vec![start], &Build::default());
        assert!(g.open.is_empty(), "{:?}", g.open);
        assert!(g.trees.iter().all(|t| t.is_some()));
        assert!(macrorule::check_rules(&m, &g.book.rules));
        assert!(g.validate(&m, None, 200, 7).is_empty());
        // every node-to-node edge appears in the transition graph
        let nodes_edges = g
            .edges
            .iter()
            .filter(|e| matches!(e.exit, Exit::Node { .. }))
            .count();
        assert_eq!(
            g.ltg(2).lines().filter(|l| l.contains("->")).count(),
            nodes_edges
        );
    }

    #[test]
    fn t26_run_length_graph_validates() {
        let m = Machine::parse_standard("1LB---_1RC0RB_1LD1LC_1RB0LA").unwrap();
        let start = macrorule::parse_cfg("… C 0 1 …", m.symbols, &mut vec![]).unwrap();
        let opt = Build {
            fold: 4,
            keep_closed: 2,
            ..Build::default()
        };
        let g = build(&m, None, vec![start], &opt);
        assert!(g.open.is_empty(), "{:?}", g.open);
        assert!(g.nodes.iter().any(|d| d.nvars() > 0), "no run-length node");
        assert!(macrorule::check_rules(&m, &g.book.rules));
        assert!(g.validate(&m, None, 100, 11).is_empty());
        let nodes_edges = g
            .edges
            .iter()
            .filter(|e| matches!(e.exit, Exit::Node { .. }))
            .count();
        assert_eq!(
            g.ltg(2).lines().filter(|l| l.contains("->")).count(),
            nodes_edges
        );
    }

    #[test]
    fn t26_star_graph_validates() {
        let m = Machine::parse_standard("1LB---_1RC0RB_1LD1LC_1RB0LA").unwrap();
        let start = macrorule::parse_cfg("… C 0 1 …", m.symbols, &mut vec![]).unwrap();
        let opt = Build {
            stars: 8,
            depth: 2,
            max_nodes: 40,
            ..Build::default()
        };
        let g = build(&m, None, vec![start], &opt);
        let star = |s: &Side| s.segs.iter().any(|x| matches!(x, Seg::Star(..)));
        assert!(g.nodes.iter().any(|d| star(&d.l) && star(&d.r)), "no stars");
        assert!(macrorule::check_rules(&m, &g.book.rules));
        assert!(g.validate(&m, None, 60, 5).is_empty());
    }

    #[test]
    fn hex_round_trip() {
        let bits = hex_bits("0x8000002000000000000000002000040000").unwrap();
        assert_eq!(hex_of(&bits), "0x8000002000000000000000002000040000");
    }
}
