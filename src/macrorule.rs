//! Macro rules: symbolic configurations, the executor `lean/Utmost/Macro.lean` checks, and a
//! prover that finds its certificates.
//!
//! A symbolic configuration ([`SCfg`]) is a state and two half-tapes, each a list of segments
//! ([`Seg`]: a cell, or a run `u^e` of a word repeated `e` times, `e` an affine [`Exp`] in
//! natural-number variables) ending in a tail that is arbitrary (`free`) or blank. The head is on
//! the first cell of the right side, and the left side is stored nearest cell first, as in Lean.
//! A [`Rule`] says that every instance of its left-hand side reaches the same instance of its
//! right-hand side, with the same tails, or halts.
//!
//! The executor here ([`exec`], [`check_rules`]) is the one of `Macro.lean`, step for step, so a
//! list of rules that passes here passes `Utmost.Macro.checkRules` in the kernel. [`drive`] runs
//! a symbolic configuration forward and writes the certificate as it goes, building and proving
//! the crossing rules it needs to pass a run at the head; [`prove`] adds case splits on
//! exponents and tails where the run depends on them. The text form ([`parse_cfg`],
//! [`SCfg::text`]) and what the rules are for are in `decidability/targets/4x2-macro.md`.

use std::collections::HashMap;
use std::fmt::Write as _;

use crate::tm::{Action, Dir, Machine};

/// `c + a[0]·x₀ + a[1]·x₁ + …`, kept with no trailing zero coefficients.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Exp {
    pub c: u64,
    pub a: Vec<u64>,
}

impl Exp {
    fn norm(mut self) -> Self {
        while self.a.last() == Some(&0) {
            self.a.pop();
        }
        self
    }

    pub fn konst(c: u64) -> Self {
        Exp { c, a: vec![] }
    }

    pub fn var(i: usize) -> Self {
        let mut a = vec![0; i + 1];
        a[i] = 1;
        Exp { c: 0, a }
    }

    pub fn is_const(&self) -> bool {
        self.a.is_empty()
    }

    pub fn eval(&self, nu: &[u64]) -> u64 {
        self.c
            + self
                .a
                .iter()
                .enumerate()
                .map(|(i, &x)| x * nu.get(i).copied().unwrap_or(0))
                .sum::<u64>()
    }

    pub fn add(&self, f: &Exp) -> Exp {
        let n = self.a.len().max(f.a.len());
        let a = (0..n)
            .map(|i| self.a.get(i).copied().unwrap_or(0) + f.a.get(i).copied().unwrap_or(0))
            .collect();
        Exp { c: self.c + f.c, a }.norm()
    }

    pub fn scale(&self, k: u64) -> Exp {
        Exp {
            c: k * self.c,
            a: self.a.iter().map(|x| k * x).collect(),
        }
        .norm()
    }

    pub fn pred(&self) -> Exp {
        Exp {
            c: self.c.saturating_sub(1),
            a: self.a.clone(),
        }
    }

    pub fn succ(&self) -> Exp {
        Exp {
            c: self.c + 1,
            a: self.a.clone(),
        }
    }

    pub fn plus(&self, k: u64) -> Exp {
        Exp {
            c: self.c + k,
            a: self.a.clone(),
        }
    }

    /// Identically zero.
    pub fn is_zero(&self) -> bool {
        self.c == 0 && self.a.is_empty()
    }

    pub fn subst(&self, sigma: &[Exp]) -> Exp {
        let mut out = Exp::konst(self.c);
        for (i, &x) in self.a.iter().enumerate() {
            if x != 0 {
                out = out.add(&look(sigma, i).scale(x));
            }
        }
        out
    }

    /// The first variable with a nonzero coefficient.
    pub fn first_var(&self) -> Option<usize> {
        self.a.iter().position(|&x| x != 0)
    }

    pub fn text(&self, names: &[String]) -> String {
        let mut parts = vec![];
        for (i, &x) in self.a.iter().enumerate() {
            if x == 0 {
                continue;
            }
            let v = names.get(i).cloned().unwrap_or_else(|| format!("x{i}"));
            parts.push(if x == 1 { v } else { format!("{x}{v}") });
        }
        if self.c != 0 || parts.is_empty() {
            parts.push(self.c.to_string());
        }
        parts.join("+")
    }

    pub fn lean(&self) -> String {
        let a: Vec<String> = self.a.iter().map(|x| x.to_string()).collect();
        format!("⟨{}, [{}]⟩", self.c, a.join(", "))
    }
}

/// Entry `i` of a substitution, and the variable itself past its end, as `Exp.look`.
pub fn look(sigma: &[Exp], i: usize) -> Exp {
    sigma.get(i).cloned().unwrap_or_else(|| Exp::var(i))
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Seg {
    Cell(u8),
    Run(Vec<u8>, Exp),
    /// A star: any concatenation of the tokens, token `i` occurring `counts[i]` times. No step
    /// reads into it; a proof splits it on its first token. Instances spell it in token order.
    Star(Vec<Vec<u8>>, Vec<Exp>),
}

impl Seg {
    fn subst(&self, sigma: &[Exp]) -> Seg {
        match self {
            Seg::Cell(a) => Seg::Cell(*a),
            Seg::Run(u, e) => Seg::Run(u.clone(), e.subst(sigma)),
            Seg::Star(ts, es) => Seg::Star(ts.clone(), es.iter().map(|e| e.subst(sigma)).collect()),
        }
    }
    fn is_empty_run(&self) -> bool {
        match self {
            Seg::Run(u, e) => u.is_empty() || e.is_zero(),
            Seg::Star(_, es) => es.iter().all(|e| e.is_zero()),
            Seg::Cell(_) => false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Side {
    pub segs: Vec<Seg>,
    pub free: bool,
}

impl Side {
    /// The side with `sigma` substituted for its variables.
    pub fn subst_pub(&self, sigma: &[Exp]) -> Side {
        self.subst(sigma)
    }
    fn subst(&self, sigma: &[Exp]) -> Side {
        Side {
            segs: self.segs.iter().map(|s| s.subst(sigma)).collect(),
            free: self.free,
        }
    }
    fn norm(&self) -> Side {
        Side {
            segs: self
                .segs
                .iter()
                .filter(|s| !s.is_empty_run())
                .cloned()
                .collect(),
            free: self.free,
        }
    }
    /// The cells of the side at variables `nu`, nearest first, and the tail after them.
    pub fn cells(&self, nu: &[u64]) -> Vec<u8> {
        let mut out = vec![];
        for s in &self.segs {
            match s {
                Seg::Cell(a) => out.push(*a),
                Seg::Run(u, e) => {
                    for _ in 0..e.eval(nu) {
                        out.extend_from_slice(u);
                    }
                }
                Seg::Star(ts, es) => {
                    for (u, e) in ts.iter().zip(es) {
                        for _ in 0..e.eval(nu) {
                            out.extend_from_slice(u);
                        }
                    }
                }
            }
        }
        out
    }
    fn vars(&self, out: &mut usize) {
        for s in &self.segs {
            match s {
                Seg::Run(_, e) => *out = (*out).max(e.a.len()),
                Seg::Star(_, es) => {
                    for e in es {
                        *out = (*out).max(e.a.len());
                    }
                }
                Seg::Cell(_) => {}
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SCfg {
    pub q: u8,
    pub l: Side,
    pub r: Side,
}

impl SCfg {
    pub fn subst(&self, sigma: &[Exp]) -> SCfg {
        SCfg {
            q: self.q,
            l: self.l.subst(sigma),
            r: self.r.subst(sigma),
        }
    }
    fn norm(&self) -> SCfg {
        SCfg {
            q: self.q,
            l: self.l.norm(),
            r: self.r.norm(),
        }
    }
    /// The number of variables the configuration mentions (one past the highest index).
    pub fn nvars(&self) -> usize {
        let mut k = 0;
        self.l.vars(&mut k);
        self.r.vars(&mut k);
        k
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rule {
    pub lhs: SCfg,
    pub rhs: Option<SCfg>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Micro(u64),
    /// At segment `i` of a side: 0 `(u)^(e+1) → u (u)^e`, 1 `(u)^(e+1) → (u)^e u`,
    /// 2 `u (u)^e → (u)^(e+1)` and 3 `(u)^e u → (u)^(e+1)` (`k = |u|` where the cells come first),
    /// 4 `u → (u)^1` (`k` cells), 5 `(u)^e (u)^f → (u)^(e+f)`, 6 `x (w x)^e → (x w)^e x`
    /// (`k = |x|`), 7 drop a run that is empty at every value.
    Reshape {
        right: bool,
        op: u8,
        k: usize,
        i: usize,
    },
    Apply(usize, Vec<Exp>),
    IterR(usize),
    IterL(usize),
    SelfApp(Vec<Exp>),
    /// A star reshape at segment `i` of a side.
    Star {
        right: bool,
        i: usize,
        op: StarOp,
    },
}

/// Reshapes of a star `{w_0 … w_k}` at segment `i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StarOp {
    /// Insert an empty star over these tokens.
    New(Vec<Vec<u8>>),
    /// `w_t` (as cells) then the star: one more `w_t`.
    Cells(usize),
    /// `(w_t)^f` then the star: `f` more `w_t`.
    Run(usize),
    /// The star over a superset of its tokens (new tokens count 0).
    Widen(Vec<Vec<u8>>),
}

/// Apply a star reshape to the segments of one side.
pub fn star_at(op: &StarOp, i: usize, ss: &[Seg]) -> Option<Vec<Seg>> {
    let mut out = ss[..i.min(ss.len())].to_vec();
    match op {
        StarOp::New(ts) => {
            if i > ss.len() {
                return None;
            }
            out.push(Seg::Star(ts.clone(), vec![Exp::konst(0); ts.len()]));
            out.extend_from_slice(&ss[i..]);
        }
        StarOp::Cells(t) => {
            let rest = &ss[i..];
            let (ts, es) = rest.iter().find_map(|x| match x {
                Seg::Star(ts, es) => Some((ts, es)),
                _ => None,
            })?;
            let w = ts.get(*t)?;
            let (x, after) = take_cells(w.len(), rest)?;
            if x != *w {
                return None;
            }
            let Some(Seg::Star(ts2, _)) = after.first() else {
                return None;
            };
            if ts2 != ts {
                return None;
            }
            let mut es = es.clone();
            es[*t] = es[*t].plus(1);
            out.push(Seg::Star(ts.clone(), es));
            out.extend_from_slice(&after[1..]);
        }
        StarOp::Run(t) => match (ss.get(i), ss.get(i + 1)) {
            (Some(Seg::Run(u, f)), Some(Seg::Star(ts, es))) if ts.get(*t) == Some(u) => {
                let mut es = es.clone();
                es[*t] = es[*t].add(f);
                out.push(Seg::Star(ts.clone(), es));
                out.extend_from_slice(&ss[i + 2..]);
            }
            _ => return None,
        },
        StarOp::Widen(ts2) => match ss.get(i) {
            Some(Seg::Star(ts, es)) => {
                let mut es2 = vec![Exp::konst(0); ts2.len()];
                for (u, e) in ts.iter().zip(es) {
                    let j = ts2.iter().position(|v| v == u)?;
                    es2[j] = e.clone();
                }
                out.push(Seg::Star(ts2.clone(), es2));
                out.extend_from_slice(&ss[i + 1..]);
            }
            _ => return None,
        },
    }
    Some(out)
}

fn star_step(right: bool, i: usize, op: &StarOp, c: &SCfg) -> Res {
    let s = if right { &c.r } else { &c.l };
    let Some(segs) = star_at(op, i, &s.segs) else {
        return Res::Stuck;
    };
    let side = Side { segs, free: s.free };
    let mut d = c.clone();
    if right {
        d.r = side;
    } else {
        d.l = side;
    }
    Res::Run(d)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cert {
    Direct(Vec<Step>),
    Induct(usize, Vec<Step>, Vec<Step>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Res {
    Run(SCfg),
    Halted,
    Stuck,
}

/* ---------- The executor, as in Macro.lean ---------- */

pub fn head_cell(segs: &[Seg], free: bool) -> Option<(u8, Vec<Seg>)> {
    match segs.first() {
        None => {
            if free {
                None
            } else {
                Some((0, vec![]))
            }
        }
        Some(Seg::Cell(a)) => Some((*a, segs[1..].to_vec())),
        Some(Seg::Run(u, e)) => {
            if u.is_empty() {
                return head_cell(&segs[1..], free);
            }
            if e.c > 0 {
                let mut out: Vec<Seg> = u[1..].iter().map(|&x| Seg::Cell(x)).collect();
                out.push(Seg::Run(u.clone(), e.pred()));
                out.extend_from_slice(&segs[1..]);
                Some((u[0], out))
            } else if e.a.is_empty() {
                head_cell(&segs[1..], free)
            } else {
                None
            }
        }
        Some(Seg::Star(_, es)) => {
            if es.iter().all(|e| e.is_zero()) {
                head_cell(&segs[1..], free)
            } else {
                None
            }
        }
    }
}

pub fn micro(m: &Machine, c: &SCfg) -> Res {
    let Some((a, r2)) = head_cell(&c.r.segs, c.r.free) else {
        return Res::Stuck;
    };
    match m.trans(c.q, a) {
        Action::Halt => Res::Halted,
        Action::Step {
            write,
            dir: Dir::Right,
            next,
        } => {
            let mut l = vec![Seg::Cell(write)];
            l.extend_from_slice(&c.l.segs);
            Res::Run(SCfg {
                q: next,
                l: Side {
                    segs: l,
                    free: c.l.free,
                },
                r: Side {
                    segs: r2,
                    free: c.r.free,
                },
            })
        }
        Action::Step {
            write,
            dir: Dir::Left,
            next,
        } => {
            let Some((b, l2)) = head_cell(&c.l.segs, c.l.free) else {
                return Res::Stuck;
            };
            let mut r = vec![Seg::Cell(b), Seg::Cell(write)];
            r.extend(r2);
            Res::Run(SCfg {
                q: next,
                l: Side {
                    segs: l2,
                    free: c.l.free,
                },
                r: Side {
                    segs: r,
                    free: c.r.free,
                },
            })
        }
    }
}

fn micro_n(m: &Machine, k: u64, c: &SCfg) -> Res {
    let mut cur = c.clone();
    for _ in 0..k {
        match micro(m, &cur) {
            Res::Run(c2) => cur = c2,
            r => return r,
        }
    }
    Res::Run(cur)
}

fn take_cells(k: usize, ss: &[Seg]) -> Option<(Vec<u8>, &[Seg])> {
    let mut u = vec![];
    for s in ss.iter().take(k) {
        match s {
            Seg::Cell(a) => u.push(*a),
            _ => return None,
        }
    }
    if u.len() < k {
        return None;
    }
    Some((u, &ss[k..]))
}

fn reshape_here(op: u8, k: usize, ss: &[Seg]) -> Option<Vec<Seg>> {
    match (op, ss.first()) {
        (0, Some(Seg::Run(u, e))) if e.c > 0 => {
            let mut out: Vec<Seg> = u.iter().map(|&x| Seg::Cell(x)).collect();
            out.push(Seg::Run(u.clone(), e.pred()));
            out.extend_from_slice(&ss[1..]);
            Some(out)
        }
        (1, Some(Seg::Run(u, e))) if e.c > 0 => {
            let mut out = vec![Seg::Run(u.clone(), e.pred())];
            out.extend(u.iter().map(|&x| Seg::Cell(x)));
            out.extend_from_slice(&ss[1..]);
            Some(out)
        }
        (2, _) => {
            let (u, rest) = take_cells(k, ss)?;
            match rest.first() {
                Some(Seg::Run(v, e)) if *v == u => {
                    let mut out = vec![Seg::Run(v.clone(), e.succ())];
                    out.extend_from_slice(&rest[1..]);
                    Some(out)
                }
                _ => None,
            }
        }
        (3, Some(Seg::Run(u, e))) => {
            let (v, rest) = take_cells(u.len(), &ss[1..])?;
            if v == *u {
                let mut out = vec![Seg::Run(u.clone(), e.succ())];
                out.extend_from_slice(rest);
                Some(out)
            } else {
                None
            }
        }
        (4, _) => {
            let (u, rest) = take_cells(k, ss)?;
            let mut out = vec![Seg::Run(u, Exp::konst(1))];
            out.extend_from_slice(rest);
            Some(out)
        }
        (5, Some(Seg::Run(u, e))) => match ss.get(1) {
            Some(Seg::Run(v, f)) if v == u => {
                let mut out = vec![Seg::Run(u.clone(), e.add(f))];
                out.extend_from_slice(&ss[2..]);
                Some(out)
            }
            _ => None,
        },
        (6, _) => {
            let (x, rest) = take_cells(k, ss)?;
            match rest.first() {
                Some(Seg::Run(v, e)) if v.len() >= k && v.ends_with(&x) => {
                    let mut w = x.clone();
                    w.extend_from_slice(&v[..v.len() - k]);
                    let mut out = vec![Seg::Run(w, e.clone())];
                    out.extend(x.iter().map(|&a| Seg::Cell(a)));
                    out.extend_from_slice(&rest[1..]);
                    Some(out)
                }
                _ => None,
            }
        }
        (7, Some(Seg::Run(u, e))) if u.is_empty() || e.is_zero() => Some(ss[1..].to_vec()),
        _ => None,
    }
}

pub fn reshape_at(op: u8, k: usize, i: usize, ss: &[Seg]) -> Option<Vec<Seg>> {
    if i > ss.len() {
        return None;
    }
    let tail = reshape_here(op, k, &ss[i..])?;
    let mut out = ss[..i].to_vec();
    out.extend(tail);
    Some(out)
}

fn reshape(right: bool, op: u8, k: usize, i: usize, c: &SCfg) -> Res {
    let mut c2 = c.clone();
    let side = if right { &mut c2.r } else { &mut c2.l };
    match reshape_at(op, k, i, &side.segs) {
        Some(ss) => {
            side.segs = ss;
            Res::Run(c2)
        }
        None => Res::Stuck,
    }
}

fn match_pre(ps: &[Seg], cs: &[Seg]) -> Option<Vec<Seg>> {
    if ps.len() > cs.len() || ps.iter().zip(cs).any(|(p, c)| p != c) {
        return None;
    }
    Some(cs[ps.len()..].to_vec())
}

fn match_side(pat: &Side, cur: &Side) -> Option<Vec<Seg>> {
    let xs = match_pre(&pat.segs, &cur.segs)?;
    if pat.free {
        Some(xs)
    } else if xs.is_empty() && !cur.free {
        Some(vec![])
    } else {
        None
    }
}

fn build_side(pat: &Side, rhs: &Side, cur: &Side, xs: Vec<Seg>) -> Side {
    if pat.free && rhs.free {
        let mut segs = rhs.segs.clone();
        segs.extend(xs);
        Side {
            segs,
            free: cur.free,
        }
    } else {
        Side {
            segs: rhs.segs.clone(),
            free: false,
        }
    }
}

fn apply_inst(l: &SCfg, rhs: Option<&SCfg>, c: &SCfg) -> Res {
    if l.q != c.q {
        return Res::Stuck;
    }
    let (Some(xl), Some(xr)) = (match_side(&l.l, &c.l), match_side(&l.r, &c.r)) else {
        return Res::Stuck;
    };
    match rhs {
        None => Res::Halted,
        Some(d) => Res::Run(SCfg {
            q: d.q,
            l: build_side(&l.l, &d.l, &c.l, xl),
            r: build_side(&l.r, &d.r, &c.r, xr),
        }),
    }
}

pub fn apply_rule(r: &Rule, sigma: &[Exp], c: &SCfg) -> Res {
    let l = r.lhs.subst(sigma);
    let d = r.rhs.as_ref().map(|d| d.subst(sigma));
    apply_inst(&l, d.as_ref(), c)
}

fn cells_of(ss: &[Seg]) -> Option<Vec<u8>> {
    ss.iter()
        .map(|s| match s {
            Seg::Cell(a) => Some(*a),
            _ => None,
        })
        .collect()
}

type Cross = (Vec<u8>, Vec<u8>, Vec<u8>);

/// `(ctx, u, x)` of a rightward crossing `ctx … q u …` to `ctx x … q …`.
pub fn cross_r(r: &Rule) -> Option<Cross> {
    let d = r.rhs.as_ref()?;
    if !(r.lhs.l.free
        && r.lhs.r.free
        && d.l.free
        && d.r.free
        && r.lhs.q == d.q
        && d.r.segs.is_empty())
    {
        return None;
    }
    let ctx = cells_of(&r.lhs.l.segs)?;
    let u = cells_of(&r.lhs.r.segs)?;
    let cx = cells_of(&d.l.segs)?;
    let x = cx.strip_prefix(ctx.as_slice())?.to_vec();
    Some((ctx, u, x))
}

/// `(ctx, u, x)` of a leftward crossing `… u q ctx …` to `… q ctx x …`.
pub fn cross_l(r: &Rule) -> Option<Cross> {
    let d = r.rhs.as_ref()?;
    if !(r.lhs.l.free
        && r.lhs.r.free
        && d.l.free
        && d.r.free
        && r.lhs.q == d.q
        && d.l.segs.is_empty())
    {
        return None;
    }
    let ctx = cells_of(&r.lhs.r.segs)?;
    let u = cells_of(&r.lhs.l.segs)?;
    let cx = cells_of(&d.r.segs)?;
    let x = cx.strip_prefix(ctx.as_slice())?.to_vec();
    Some((ctx, u, x))
}

pub fn cells(u: &[u8]) -> Vec<Seg> {
    u.iter().map(|&a| Seg::Cell(a)).collect()
}

fn iter_r(r: &Rule, c: &SCfg) -> Res {
    let Some((ctx, u, x)) = cross_r(r) else {
        return Res::Stuck;
    };
    if r.lhs.q != c.q {
        return Res::Stuck;
    }
    let Some(Seg::Run(v, e)) = c.r.segs.first() else {
        return Res::Stuck;
    };
    if *v != u {
        return Res::Stuck;
    }
    let Some(lrest) = match_pre(&cells(&ctx), &c.l.segs) else {
        return Res::Stuck;
    };
    let mut l = cells(&ctx);
    l.push(Seg::Run(x, e.clone()));
    l.extend(lrest);
    Res::Run(SCfg {
        q: c.q,
        l: Side {
            segs: l,
            free: c.l.free,
        },
        r: Side {
            segs: c.r.segs[1..].to_vec(),
            free: c.r.free,
        },
    })
}

fn iter_l(r: &Rule, c: &SCfg) -> Res {
    let Some((ctx, u, x)) = cross_l(r) else {
        return Res::Stuck;
    };
    if r.lhs.q != c.q {
        return Res::Stuck;
    }
    let Some(Seg::Run(v, e)) = c.l.segs.first() else {
        return Res::Stuck;
    };
    if *v != u {
        return Res::Stuck;
    }
    let Some(rrest) = match_pre(&cells(&ctx), &c.r.segs) else {
        return Res::Stuck;
    };
    let mut rr = cells(&ctx);
    rr.push(Seg::Run(x, e.clone()));
    rr.extend(rrest);
    Res::Run(SCfg {
        q: c.q,
        l: Side {
            segs: c.l.segs[1..].to_vec(),
            free: c.l.free,
        },
        r: Side {
            segs: rr,
            free: c.r.free,
        },
    })
}

pub fn step1(m: &Machine, rs: &[Rule], selfr: Option<(&Rule, usize)>, c: &SCfg, s: &Step) -> Res {
    match s {
        Step::Micro(k) => micro_n(m, *k, c),
        Step::Reshape { right, op, k, i } => reshape(*right, *op, *k, *i, c),
        Step::Apply(j, sigma) => match rs.get(*j) {
            Some(r) => apply_rule(r, sigma, c),
            None => Res::Stuck,
        },
        Step::IterR(j) => match rs.get(*j) {
            Some(r) => iter_r(r, c),
            None => Res::Stuck,
        },
        Step::IterL(j) => match rs.get(*j) {
            Some(r) => iter_l(r, c),
            None => Res::Stuck,
        },
        Step::SelfApp(sigma) => match selfr {
            Some((r, k)) if look(sigma, k) == Exp::var(k) => apply_rule(r, sigma, c),
            _ => Res::Stuck,
        },
        Step::Star { right, i, op } => star_step(*right, *i, op, c),
    }
}

pub fn exec(m: &Machine, rs: &[Rule], selfr: Option<(&Rule, usize)>, c: &SCfg, ss: &[Step]) -> Res {
    let mut cur = c.clone();
    for s in ss {
        match step1(m, rs, selfr, &cur, s) {
            Res::Run(c2) => cur = c2,
            r => return r,
        }
    }
    Res::Run(cur)
}

fn finish_ok(rhs: Option<&SCfg>, r: &Res) -> bool {
    match (rhs, r) {
        (Some(d), Res::Run(c)) => c.norm() == d.norm(),
        (None, Res::Halted) => true,
        _ => false,
    }
}

/// The substitution `x_k ↦ e`, as `at_` in Lean.
pub fn at_sub(k: usize, e: Exp) -> Vec<Exp> {
    let mut s: Vec<Exp> = (0..k).map(Exp::var).collect();
    s.push(e);
    s
}

pub fn check_rule(m: &Machine, rs: &[Rule], r: &Rule, cert: &Cert) -> bool {
    match cert {
        Cert::Direct(steps) => finish_ok(r.rhs.as_ref(), &exec(m, rs, None, &r.lhs, steps)),
        Cert::Induct(k, base, step) => {
            let s0 = at_sub(*k, Exp::konst(0));
            let s1 = at_sub(*k, Exp::var(*k).succ());
            finish_ok(
                r.rhs.as_ref().map(|d| d.subst(&s0)).as_ref(),
                &exec(m, rs, None, &r.lhs.subst(&s0), base),
            ) && finish_ok(
                r.rhs.as_ref().map(|d| d.subst(&s1)).as_ref(),
                &exec(m, rs, Some((r, *k)), &r.lhs.subst(&s1), step),
            )
        }
    }
}

pub fn check_rules(m: &Machine, rules: &[(Rule, Cert)]) -> bool {
    let mut done: Vec<Rule> = vec![];
    for (r, c) in rules {
        if !check_rule(m, &done, r, c) {
            return false;
        }
        done.push(r.clone());
    }
    true
}

/* ---------- The prover ---------- */

/// Proved rules in order; certificates refer to earlier ones by index.
#[derive(Clone, Debug, Default)]
pub struct Book {
    pub rules: Vec<(Rule, Cert)>,
    index: HashMap<Rule, usize>,
}

impl Book {
    pub fn add(&mut self, r: Rule, cert: Cert) -> usize {
        if let Some(&j) = self.index.get(&r) {
            return j;
        }
        let j = self.rules.len();
        self.index.insert(r.clone(), j);
        self.rules.push((r, cert));
        j
    }
    pub fn plain(&self) -> Vec<Rule> {
        self.rules.iter().map(|(r, _)| r.clone()).collect()
    }
}

/// Why a symbolic run stopped short.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Why {
    /// It needs a cell of the left (`false`) or right (`true`) tail.
    Tail(bool),
    /// It needs a cell of a run on that side whose exponent may be 0.
    Run(bool, Exp),
    /// It needs a cell of this star on that side.
    Star(bool, Seg),
    /// The step bound.
    Fuel,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Halted,
    At(SCfg),
    Stuck(Why, SCfg),
}

fn push_micro(steps: &mut Vec<Step>) {
    if let Some(Step::Micro(k)) = steps.last_mut() {
        *k += 1;
    } else {
        steps.push(Step::Micro(1));
    }
}

/// Why `head_cell` fails on a side.
fn head_why(segs: &[Seg], free: bool, right: bool) -> Why {
    for s in segs {
        match s {
            Seg::Cell(_) => unreachable!(),
            Seg::Run(u, e) => {
                if u.is_empty() || e.is_zero() {
                    continue;
                }
                return Why::Run(right, e.clone());
            }
            Seg::Star(ts, es) => {
                if es.iter().all(|e| e.is_zero()) {
                    continue;
                }
                return Why::Star(right, Seg::Star(ts.clone(), es.clone()));
            }
        }
    }
    let _ = free;
    Why::Tail(right)
}

/// Try to cross the run at the head of the right (`right`) or left side by a crossing rule
/// with a context of up to `kmax` cells, proving the rule and adding it to the book.
fn try_cross(m: &Machine, book: &mut Book, c: &SCfg, right: bool, kmax: usize) -> Option<usize> {
    let (run_side, ctx_side) = if right { (&c.r, &c.l) } else { (&c.l, &c.r) };
    let Some(Seg::Run(u, _)) = run_side.segs.first() else {
        return None;
    };
    let lead = ctx_side
        .segs
        .iter()
        .take_while(|s| matches!(s, Seg::Cell(_)))
        .count();
    let kmin = usize::from(!right);
    for k in kmin..=kmax.min(lead) {
        let ctx = cells_of(&ctx_side.segs[..k]).unwrap();
        let lhs = if right {
            SCfg {
                q: c.q,
                l: Side {
                    segs: cells(&ctx),
                    free: true,
                },
                r: Side {
                    segs: cells(u),
                    free: true,
                },
            }
        } else {
            SCfg {
                q: c.q,
                l: Side {
                    segs: cells(u),
                    free: true,
                },
                r: Side {
                    segs: cells(&ctx),
                    free: true,
                },
            }
        };
        let mut cur = lhs.clone();
        let mut steps = 0u64;
        let limit = 64 * (u.len() as u64 + k as u64 + 2);
        let found = loop {
            if steps > 0 {
                let done = if right {
                    cur.r.segs.is_empty()
                } else {
                    cur.l.segs.is_empty()
                };
                if done {
                    break Some(cur.clone());
                }
            }
            if steps >= limit {
                break None;
            }
            match micro(m, &cur) {
                Res::Run(c2) => {
                    cur = c2;
                    steps += 1;
                }
                _ => break None,
            }
        };
        let Some(end) = found else { continue };
        if end.q != c.q {
            continue;
        }
        let rule = Rule {
            lhs,
            rhs: Some(end),
        };
        let ok = if right {
            cross_r(&rule).is_some()
        } else {
            cross_l(&rule).is_some()
        };
        if !ok {
            continue;
        }
        let cert = Cert::Direct(vec![Step::Micro(steps)]);
        if !check_rule(m, &book.plain(), &rule, &cert) {
            continue;
        }
        let j = book.add(rule, cert);
        let rs = book.plain();
        let res = if right {
            iter_r(&rs[j], c)
        } else {
            iter_l(&rs[j], c)
        };
        if matches!(res, Res::Run(_)) {
            return Some(j);
        }
    }
    None
}

/// Options of a symbolic run.
#[derive(Clone, Debug)]
pub struct Drive {
    /// Machine steps at most (a crossing counts as one).
    pub fuel: u64,
    /// Longest context a crossing rule may carry.
    pub ctx: usize,
}

impl Default for Drive {
    fn default() -> Self {
        Drive {
            fuel: 100_000,
            ctx: 4,
        }
    }
}

/// Run `start` forward symbolically, recording the certificate, until it halts, gets stuck, or
/// reaches a configuration (after at least one step) on which `stop` holds.
pub fn drive(
    m: &Machine,
    book: &mut Book,
    start: &SCfg,
    stop: &dyn Fn(&SCfg) -> bool,
    opt: &Drive,
) -> (End, Vec<Step>) {
    let mut steps: Vec<Step> = vec![];
    let mut cur = start.clone();
    let mut n = 0u64;
    loop {
        if n > 0 && stop(&cur) {
            return (End::At(cur), steps);
        }
        if n >= opt.fuel {
            return (End::Stuck(Why::Fuel, cur), steps);
        }
        n += 1;
        match micro(m, &cur) {
            Res::Run(c2) => {
                push_micro(&mut steps);
                cur = c2;
                continue;
            }
            Res::Halted => {
                push_micro(&mut steps);
                return (End::Halted, steps);
            }
            Res::Stuck => {}
        }
        // Stuck: on the head's cell, or on the left side for a move to the left.
        let right_ok = head_cell(&cur.r.segs, cur.r.free).is_some();
        let right = !right_ok;
        let why = if right {
            head_why(&cur.r.segs, cur.r.free, true)
        } else {
            head_why(&cur.l.segs, cur.l.free, false)
        };
        if let Why::Run(..) = why {
            // a run that is not first on its side cannot be crossed; only skippable runs
            // come before it, which `head_why` passed over.
            if let Some(j) = try_cross(m, book, &cur, right, opt.ctx) {
                let rs = book.plain();
                let res = if right {
                    iter_r(&rs[j], &cur)
                } else {
                    iter_l(&rs[j], &cur)
                };
                if let Res::Run(c2) = res {
                    steps.push(if right {
                        Step::IterR(j)
                    } else {
                        Step::IterL(j)
                    });
                    cur = c2;
                    continue;
                }
            }
        }
        return (End::Stuck(why, cur), steps);
    }
}

/// What a case of [`prove`] came to.
#[derive(Clone, Debug)]
pub struct Case {
    /// The case: the start with its substitution and tail splits applied.
    pub lhs: SCfg,
    pub end: End,
    /// The certificate from `lhs` to the end (to the stuck configuration for a stuck case).
    pub steps: Vec<Step>,
    /// The rule proved for the case, if it ended in a halt or a stop.
    pub rule: Option<usize>,
    /// The start's variables in terms of the case's: the exponent splits along the way.
    pub sigma: Vec<Exp>,
}

/// Options of [`prove`].
#[derive(Clone, Debug)]
pub struct Prove {
    pub drive: Drive,
    /// Case splits along one branch at most.
    pub depth: usize,
    /// Split a tail into `$`, `0 …`, `1 …` when the run needs a cell of it.
    pub split_tails: bool,
}

impl Default for Prove {
    fn default() -> Self {
        Prove {
            drive: Drive::default(),
            depth: 6,
            split_tails: false,
        }
    }
}

/// Run every case of `start` to a stop, splitting exponents (`x ↦ 0 | x+1`) and, if asked,
/// tails where the run depends on them. Each case that halts or stops becomes a rule in the
/// book; the cases together cover every instance of `start`.
pub fn prove(
    m: &Machine,
    book: &mut Book,
    start: &SCfg,
    stop: &dyn Fn(&SCfg) -> bool,
    opt: &Prove,
) -> Vec<Case> {
    let mut out = vec![];
    let sigma = (0..start.nvars()).map(Exp::var).collect();
    let _ = prove_rec(m, book, start.clone(), sigma, stop, opt, 0, &mut out);
    out
}

#[allow(clippy::too_many_arguments)]
fn prove_rec(
    m: &Machine,
    book: &mut Book,
    lhs: SCfg,
    sigma: Vec<Exp>,
    stop: &dyn Fn(&SCfg) -> bool,
    opt: &Prove,
    depth: usize,
    out: &mut Vec<Case>,
) -> Tree {
    let (end, steps) = drive(m, book, &lhs, stop, &opt.drive);
    let leaf = |out: &mut Vec<Case>, case: Case| {
        out.push(case);
        Tree::Leaf(out.len() - 1)
    };
    match &end {
        End::Halted | End::At(_) => {
            let rhs = match &end {
                End::At(c) => Some(c.clone()),
                _ => None,
            };
            let rule = Rule {
                lhs: lhs.clone(),
                rhs,
            };
            let cert = Cert::Direct(steps.clone());
            let j = if check_rule(m, &book.plain(), &rule, &cert) {
                Some(book.add(rule, cert))
            } else {
                None
            };
            leaf(
                out,
                Case {
                    lhs,
                    end,
                    steps,
                    rule: j,
                    sigma,
                },
            )
        }
        End::Stuck(why, _) => {
            let stuck = |out: &mut Vec<Case>, lhs: SCfg, end: End, steps: Vec<Step>| {
                leaf(
                    out,
                    Case {
                        lhs,
                        end,
                        steps,
                        rule: None,
                        sigma: sigma.clone(),
                    },
                )
            };
            if depth >= opt.depth {
                return stuck(out, lhs, end.clone(), steps);
            }
            match why {
                Why::Run(_, e) => {
                    let Some(v) = e.first_var() else {
                        return stuck(out, lhs, end.clone(), steps);
                    };
                    let s0 = at_sub(v, Exp::konst(0));
                    let s1 = at_sub(v, Exp::var(v).succ());
                    let sub = |t: &[Exp]| sigma.iter().map(|e| e.subst(t)).collect::<Vec<_>>();
                    let z = prove_rec(m, book, lhs.subst(&s0), sub(&s0), stop, opt, depth + 1, out);
                    let s = prove_rec(m, book, lhs.subst(&s1), sub(&s1), stop, opt, depth + 1, out);
                    Tree::Var(v, Box::new(z), Box::new(s))
                }
                Why::Star(right, star) => {
                    let right = *right;
                    let Seg::Star(ts, es) = star else {
                        unreachable!()
                    };
                    let side = if right { &lhs.r } else { &lhs.l };
                    let Some(at) = side.segs.iter().position(|x| x == star) else {
                        return stuck(out, lhs, end.clone(), steps);
                    };
                    let put = |c: &SCfg, segs: Vec<Seg>| {
                        let mut c = c.clone();
                        if right {
                            c.r.segs = segs;
                        } else {
                            c.l.segs = segs;
                        }
                        c
                    };
                    let sub = |t: &[Exp]| sigma.iter().map(|e| e.subst(t)).collect::<Vec<_>>();
                    let nv = lhs.nvars();
                    let ident: Vec<Exp> = (0..nv).map(Exp::var).collect();
                    // empty: every count 0
                    let empty = if es.iter().all(|e| e.c == 0) {
                        let mut s0 = ident.clone();
                        for e in es {
                            for (v, &a) in e.a.iter().enumerate() {
                                if a > 0 {
                                    s0[v] = Exp::konst(0);
                                }
                            }
                        }
                        let c0 = lhs.subst(&s0);
                        let mut segs = if right {
                            c0.r.segs.clone()
                        } else {
                            c0.l.segs.clone()
                        };
                        segs.remove(at);
                        Some(Box::new(prove_rec(
                            m,
                            book,
                            put(&c0, segs),
                            sub(&s0),
                            stop,
                            opt,
                            depth + 1,
                            out,
                        )))
                    } else {
                        None
                    };
                    let mut kids = vec![];
                    for (t, w) in ts.iter().enumerate() {
                        let e = &es[t];
                        let s1 = if e.c > 0 {
                            ident.clone()
                        } else {
                            match e.first_var() {
                                Some(v) if e.a.iter().filter(|&&x| x != 0).count() == 1 => {
                                    at_sub(v, Exp::var(v).succ())
                                }
                                _ => return stuck(out, lhs, end.clone(), steps),
                            }
                        };
                        let c1 = lhs.subst(&s1);
                        let mut segs = if right {
                            c1.r.segs.clone()
                        } else {
                            c1.l.segs.clone()
                        };
                        let Seg::Star(ts1, mut es1) = segs[at].clone() else {
                            unreachable!()
                        };
                        es1[t] = es1[t].pred();
                        let mut new: Vec<Seg> = w.iter().map(|&a| Seg::Cell(a)).collect();
                        new.push(Seg::Star(ts1, es1));
                        segs.splice(at..at + 1, new);
                        kids.push(prove_rec(
                            m,
                            book,
                            put(&c1, segs),
                            sub(&s1),
                            stop,
                            opt,
                            depth + 1,
                            out,
                        ));
                    }
                    Tree::Star(right, empty, kids)
                }
                Why::Tail(right) if opt.split_tails => {
                    let right = *right;
                    let put = |c: &SCfg, s: Side| {
                        let mut c = c.clone();
                        if right {
                            c.r = s;
                        } else {
                            c.l = s;
                        }
                        c
                    };
                    let s0 = if right { lhs.r.clone() } else { lhs.l.clone() };
                    let blank = Side {
                        segs: s0.segs.clone(),
                        free: false,
                    };
                    let b = prove_rec(
                        m,
                        book,
                        put(&lhs, blank),
                        sigma.clone(),
                        stop,
                        opt,
                        depth + 1,
                        out,
                    );
                    let mut kids = vec![];
                    for a in 0..m.symbols {
                        let mut segs = s0.segs.clone();
                        segs.push(Seg::Cell(a));
                        let s1 = Side { segs, free: true };
                        kids.push(prove_rec(
                            m,
                            book,
                            put(&lhs, s1),
                            sigma.clone(),
                            stop,
                            opt,
                            depth + 1,
                            out,
                        ));
                    }
                    Tree::Tail(right, Box::new(b), kids)
                }
                _ => stuck(out, lhs, end.clone(), steps),
            }
        }
    }
}

/// How [`prove_tree`] split a start: leaves are indices into its cases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    Leaf(usize),
    /// `x_k ↦ 0`, then `x_k ↦ x_k + 1`.
    Var(usize, Box<Tree>, Box<Tree>),
    /// The blank end, then one more cell of each symbol in turn.
    Tail(bool, Box<Tree>, Vec<Tree>),
    /// A star on that side: empty (if it can be), then starting with each token in turn.
    Star(bool, Option<Box<Tree>>, Vec<Tree>),
}

/// [`prove`] and the split tree of its cases.
pub fn prove_tree(
    m: &Machine,
    book: &mut Book,
    start: &SCfg,
    stop: &dyn Fn(&SCfg) -> bool,
    opt: &Prove,
) -> (Vec<Case>, Tree) {
    let mut out = vec![];
    let sigma = (0..start.nvars()).map(Exp::var).collect();
    let t = prove_rec(m, book, start.clone(), sigma, stop, opt, 0, &mut out);
    (out, t)
}

/* ---------- Concrete instances, for tests and probes ---------- */

/// The concrete configuration of `c` at variables `nu` and tails `tl`, `tr` (nearest first):
/// state, left cells nearest first, right cells from the head.
pub fn instance(c: &SCfg, nu: &[u64], tl: &[u8], tr: &[u8]) -> (u8, Vec<u8>, Vec<u8>) {
    let mut l = c.l.cells(nu);
    if c.l.free {
        l.extend_from_slice(tl);
    }
    let mut r = c.r.cells(nu);
    if c.r.free {
        r.extend_from_slice(tr);
    }
    (c.q, l, r)
}

fn trim(v: &[u8]) -> &[u8] {
    let mut k = v.len();
    while k > 0 && v[k - 1] == 0 {
        k -= 1;
    }
    &v[..k]
}

/// Whether the machine, run from the instance of `r.lhs`, reaches the instance of `r.rhs`
/// (tapes equal up to trailing blanks) or halts as `r` says, within `max` steps.
/// Whether the concrete side `cells` (nearest first, blank beyond) is an instance of the
/// segments at `nu` with some word for each star, then `tail` if `free`.
fn side_is(segs: &[Seg], nu: &[u64], free: bool, tail: &[u8], cells: &[u8], i: usize) -> bool {
    let at = |j: usize| cells.get(j).copied().unwrap_or(0);
    let word_at = |u: &[u8], j: usize| u.iter().enumerate().all(|(k, &a)| at(j + k) == a);
    match segs.split_first() {
        None => {
            let rest = cells.get(i..).unwrap_or(&[]);
            if free {
                trim(rest) == trim(tail)
            } else {
                rest.iter().all(|&a| a == 0)
            }
        }
        Some((Seg::Cell(a), more)) => at(i) == *a && side_is(more, nu, free, tail, cells, i + 1),
        Some((Seg::Run(u, e), more)) => {
            let k = e.eval(nu) as usize;
            (0..k).all(|c| word_at(u, i + c * u.len()))
                && side_is(more, nu, free, tail, cells, i + k * u.len())
        }
        Some((Seg::Star(ts, es), more)) => {
            #[allow(clippy::too_many_arguments)]
            fn go(
                ts: &[Vec<u8>],
                left: &mut Vec<u64>,
                more: &[Seg],
                nu: &[u64],
                free: bool,
                tail: &[u8],
                cells: &[u8],
                i: usize,
            ) -> bool {
                if left.iter().all(|&c| c == 0) {
                    return side_is(more, nu, free, tail, cells, i);
                }
                for t in 0..ts.len() {
                    let w = &ts[t];
                    if left[t] > 0
                        && w.iter()
                            .enumerate()
                            .all(|(k, &a)| cells.get(i + k).copied().unwrap_or(0) == a)
                    {
                        left[t] -= 1;
                        let ok = go(ts, left, more, nu, free, tail, cells, i + w.len());
                        left[t] += 1;
                        if ok {
                            return true;
                        }
                    }
                }
                false
            }
            let mut left: Vec<u64> = es.iter().map(|e| e.eval(nu)).collect();
            go(ts, &mut left, more, nu, free, tail, cells, i)
        }
    }
}

fn has_star(c: &SCfg) -> bool {
    c.l.segs
        .iter()
        .chain(&c.r.segs)
        .any(|s| matches!(s, Seg::Star(..)))
}

pub fn concrete_holds(m: &Machine, r: &Rule, nu: &[u64], tl: &[u8], tr: &[u8], max: u64) -> bool {
    let (mut q, mut l, mut rr) = instance(&r.lhs, nu, tl, tr);
    let target = r
        .rhs
        .as_ref()
        .map(|d| instance(d, nu, tl, tr))
        .map(|(q, l, r)| (q, trim(&l).to_vec(), trim(&r).to_vec()));
    let starred = r.rhs.as_ref().filter(|d| has_star(d));
    for _ in 0..=max {
        if let Some(d) = starred {
            if q == d.q
                && side_is(&d.l.segs, nu, d.l.free, tl, &l, 0)
                && side_is(&d.r.segs, nu, d.r.free, tr, &rr, 0)
            {
                return true;
            }
        } else if let Some((tq, tl2, tr2)) = &target {
            if q == *tq && trim(&l) == tl2.as_slice() && trim(&rr) == tr2.as_slice() {
                return true;
            }
        }
        let a = rr.first().copied().unwrap_or(0);
        match m.trans(q, a) {
            Action::Halt => return target.is_none(),
            Action::Step { write, dir, next } => {
                if rr.is_empty() {
                    rr.push(0);
                }
                rr[0] = write;
                match dir {
                    Dir::Right => {
                        let w = rr.remove(0);
                        l.insert(0, w);
                    }
                    Dir::Left => {
                        let b = if l.is_empty() { 0 } else { l.remove(0) };
                        rr.insert(0, b);
                    }
                }
                q = next;
            }
        }
    }
    false
}

/* ---------- Text form ---------- */

fn state_char(q: u8) -> char {
    (b'A' + q) as char
}

fn word_text(u: &[u8]) -> String {
    u.iter()
        .map(|a| a.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

fn segs_text(segs: &[Seg], names: &[String]) -> Vec<String> {
    let mut out = vec![];
    let mut run: Vec<u8> = vec![];
    let flush = |run: &mut Vec<u8>, out: &mut Vec<String>| {
        if !run.is_empty() {
            out.push(word_text(run));
            run.clear();
        }
    };
    for s in segs {
        match s {
            Seg::Cell(a) => run.push(*a),
            Seg::Run(u, e) => {
                flush(&mut run, &mut out);
                let base = if u.len() == 1 {
                    u[0].to_string()
                } else {
                    format!("({})", word_text(u))
                };
                let ex = e.text(names);
                out.push(
                    if ex.contains('+')
                        || ex.len() > 1 && !ex.chars().all(|c| c.is_ascii_alphanumeric())
                    {
                        format!("{base}^({ex})")
                    } else {
                        format!("{base}^{ex}")
                    },
                );
            }
            Seg::Star(ts, es) => {
                flush(&mut run, &mut out);
                let toks: Vec<String> = ts.iter().map(|u| word_text(u).replace(' ', "")).collect();
                let cs: Vec<String> = es.iter().map(|e| e.text(names)).collect();
                out.push(format!("{{{}}}^({})", toks.join("|"), cs.join(",")));
            }
        }
    }
    flush(&mut run, &mut out);
    out
}

impl SCfg {
    /// The text form, in tape order: `LEFT q RIGHT`.
    pub fn text(&self, names: &[String]) -> String {
        let mut left: Vec<Seg> = self.l.segs.clone();
        left.reverse();
        let left: Vec<Seg> = left
            .into_iter()
            .map(|s| match s {
                Seg::Run(mut u, e) => {
                    u.reverse();
                    Seg::Run(u, e)
                }
                c => c,
            })
            .collect();
        let mut parts = vec![if self.l.free { "…" } else { "$" }.to_string()];
        parts.extend(segs_text(&left, names));
        parts.push(state_char(self.q).to_string());
        parts.extend(segs_text(&self.r.segs, names));
        parts.push(if self.r.free { "…" } else { "$" }.to_string());
        parts.join(" ")
    }
}

impl Rule {
    pub fn text(&self, names: &[String]) -> String {
        match &self.rhs {
            Some(d) => format!("{}  ⟹  {}", self.lhs.text(names), d.text(names)),
            None => format!("{}  ⟹  halt", self.lhs.text(names)),
        }
    }
}

/// Default variable names: `x y z w v u t s …`.
pub fn default_names(k: usize) -> Vec<String> {
    let base = ["x", "y", "z", "w", "v", "u", "t", "s", "r", "p"];
    (0..k)
        .map(|i| {
            base.get(i)
                .map(|s| s.to_string())
                .unwrap_or_else(|| format!("x{i}"))
        })
        .collect()
}

fn parse_exp(s: &str, names: &mut Vec<String>) -> Result<Exp, String> {
    let mut e = Exp::konst(0);
    for term in s.split('+') {
        let t = term.trim();
        if t.is_empty() {
            return Err(format!("empty term in exponent '{s}'"));
        }
        let digits: String = t.chars().take_while(|c| c.is_ascii_digit()).collect();
        let rest = &t[digits.len()..];
        if rest.is_empty() {
            e = e.add(&Exp::konst(
                digits.parse().map_err(|_| format!("bad number '{t}'"))?,
            ));
        } else {
            if !rest
                .chars()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
            {
                return Err(format!("bad variable '{rest}'"));
            }
            let k: u64 = if digits.is_empty() {
                1
            } else {
                digits.parse().unwrap()
            };
            let i = match names.iter().position(|n| n == rest) {
                Some(i) => i,
                None => {
                    names.push(rest.to_string());
                    names.len() - 1
                }
            };
            e = e.add(&Exp::var(i).scale(k));
        }
    }
    Ok(e)
}

/// Read a symbolic configuration in the text form, `LEFT q RIGHT`, adding new variable names to
/// `names`.
pub fn parse_cfg(text: &str, symbols: u8, names: &mut Vec<String>) -> Result<SCfg, String> {
    // tokens: '…' / '...' / '$', state letter, words of digits, runs `w^e` / `(w)^e`
    let t = text.replace("...", "…");
    let mut toks: Vec<String> = vec![];
    let chars: Vec<char> = t.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let ch = chars[i];
        if ch.is_whitespace() {
            i += 1;
        } else if ch == '(' {
            let j = chars[i..]
                .iter()
                .position(|&c| c == ')')
                .ok_or("unclosed '('")?
                + i;
            let mut tok: String = chars[i..=j].iter().collect();
            i = j + 1;
            if i < chars.len() && chars[i] == '^' {
                let (ex, ni) = read_exp(&chars, i + 1)?;
                tok.push('^');
                tok.push_str(&ex);
                i = ni;
            }
            toks.push(tok);
        } else if ch.is_ascii_digit() {
            let mut tok = String::new();
            while i < chars.len() && chars[i].is_ascii_digit() {
                tok.push(chars[i]);
                i += 1;
            }
            if i < chars.len() && chars[i] == '^' {
                // only the last digit is repeated
                let last = tok.pop().unwrap();
                if !tok.is_empty() {
                    toks.push(tok.clone());
                }
                let (ex, ni) = read_exp(&chars, i + 1)?;
                toks.push(format!("({last})^{ex}"));
                i = ni;
            } else {
                toks.push(tok);
            }
        } else {
            toks.push(ch.to_string());
            i += 1;
        }
    }
    let qpos = toks
        .iter()
        .position(|s| s.len() == 1 && s.chars().next().unwrap().is_ascii_uppercase())
        .ok_or("no state letter")?;
    let q = toks[qpos].as_bytes()[0] - b'A';
    let mut left_toks = toks[..qpos].to_vec();
    let mut right_toks = toks[qpos + 1..].to_vec();
    let lfree = match left_toks.first().map(|s| s.as_str()) {
        Some("…") => true,
        Some("$") => false,
        _ => return Err("the left side starts with '…' or '$'".into()),
    };
    left_toks.remove(0);
    let rfree = match right_toks.last().map(|s| s.as_str()) {
        Some("…") => true,
        Some("$") => false,
        _ => return Err("the right side ends with '…' or '$'".into()),
    };
    right_toks.pop();
    let mut seg_of = |tok: &str| -> Result<Vec<Seg>, String> {
        if let Some(rest) = tok.strip_prefix('(') {
            let close = rest.find(')').ok_or("unclosed '('")?;
            let word: Vec<u8> = rest[..close]
                .chars()
                .filter(|c| !c.is_whitespace())
                .map(|c| {
                    c.to_digit(10)
                        .map(|d| d as u8)
                        .ok_or(format!("bad cell '{c}'"))
                })
                .collect::<Result<_, _>>()?;
            if word.iter().any(|&a| a >= symbols) {
                return Err(format!("symbol out of range in '{tok}'"));
            }
            let after = &rest[close + 1..];
            if let Some(ex) = after.strip_prefix('^') {
                let ex = ex.trim_start_matches('(').trim_end_matches(')');
                Ok(vec![Seg::Run(word, parse_exp(ex, names)?)])
            } else {
                Ok(word.into_iter().map(Seg::Cell).collect())
            }
        } else {
            tok.chars()
                .map(|c| {
                    let d = c.to_digit(10).ok_or(format!("bad token '{tok}'"))? as u8;
                    if d >= symbols {
                        return Err(format!("symbol {d} out of range"));
                    }
                    Ok(Seg::Cell(d))
                })
                .collect()
        }
    };
    let mut lsegs = vec![];
    for tok in &left_toks {
        lsegs.extend(seg_of(tok)?);
    }
    let mut rsegs = vec![];
    for tok in &right_toks {
        rsegs.extend(seg_of(tok)?);
    }
    // left side to nearest-first
    lsegs.reverse();
    let lsegs = lsegs
        .into_iter()
        .map(|s| match s {
            Seg::Run(mut u, e) => {
                u.reverse();
                Seg::Run(u, e)
            }
            c => c,
        })
        .collect();
    Ok(SCfg {
        q,
        l: Side {
            segs: lsegs,
            free: lfree,
        },
        r: Side {
            segs: rsegs,
            free: rfree,
        },
    })
}

fn read_exp(chars: &[char], mut i: usize) -> Result<(String, usize), String> {
    let mut ex = String::new();
    if i < chars.len() && chars[i] == '(' {
        let j = chars[i..]
            .iter()
            .position(|&c| c == ')')
            .ok_or("unclosed '(' in exponent")?
            + i;
        ex = chars[i + 1..j].iter().collect();
        i = j + 1;
    } else {
        while i < chars.len() && (chars[i].is_ascii_alphanumeric()) {
            ex.push(chars[i]);
            i += 1;
        }
    }
    if ex.is_empty() {
        return Err("empty exponent".into());
    }
    Ok((ex, i))
}

/// A stopping configuration given by fixed cells around the head: `Q:LEFT[HEAD]RIGHT`, with
/// `LEFT` and `RIGHT` digit words in tape order, `$` at the outer end for a blank end, and
/// several state letters for any of them.
#[derive(Clone, Debug)]
pub struct Anchor {
    pub states: Vec<u8>,
    /// nearest first, the head's cell not included
    pub left: Vec<u8>,
    pub left_end: bool,
    /// the head's cell first
    pub right: Vec<u8>,
    pub right_end: bool,
}

impl Anchor {
    pub fn parse(s: &str) -> Result<Anchor, String> {
        let (qs, rest) = s.split_once(':').ok_or("anchor is Q:LEFT[HEAD]RIGHT")?;
        let states: Vec<u8> = qs.bytes().map(|b| b - b'A').collect();
        let (l, rest) = rest.split_once('[').ok_or("anchor needs [HEAD]")?;
        let (h, r) = rest.split_once(']').ok_or("anchor needs [HEAD]")?;
        let left_end = l.starts_with('$');
        let right_end = r.ends_with('$');
        let digits = |w: &str| -> Vec<u8> {
            w.chars()
                .filter_map(|c| c.to_digit(10).map(|d| d as u8))
                .collect()
        };
        let mut left = digits(l);
        left.reverse();
        let mut right = digits(h);
        right.extend(digits(r));
        Ok(Anchor {
            states,
            left,
            left_end,
            right,
            right_end,
        })
    }

    /// The cells are explicit and match.
    pub fn hits(&self, c: &SCfg) -> bool {
        if !self.states.contains(&c.q) {
            return false;
        }
        side_matches(&c.l, &self.left, self.left_end)
            && side_matches(&c.r, &self.right, self.right_end)
    }
}

fn side_matches(s: &Side, w: &[u8], end: bool) -> bool {
    let mut k = 0;
    for seg in &s.segs {
        if k == w.len() {
            break;
        }
        match seg {
            Seg::Cell(a) => {
                if *a != w[k] {
                    return false;
                }
                k += 1;
            }
            _ => return false,
        }
    }
    if k < w.len() {
        // the rest must be blank end, read as blanks
        if s.free || s.segs.len() > k {
            return false;
        }
        if w[k..].iter().any(|&a| a != 0) {
            return false;
        }
        return true;
    }
    if end {
        // exactly these cells, then blanks (allowing trailing blank cells)
        if s.free {
            return false;
        }
        return s.segs[k..].iter().all(|seg| matches!(seg, Seg::Cell(0)));
    }
    true
}

/* ---------- Lean ---------- */

fn lean_word(u: &[u8]) -> String {
    format!(
        "[{}]",
        u.iter()
            .map(|a| a.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn lean_segs(segs: &[Seg]) -> String {
    let parts: Vec<String> = segs
        .iter()
        .map(|s| match s {
            Seg::Cell(a) => format!(".cell {a}"),
            Seg::Run(u, e) => format!(".run {} {}", lean_word(u), e.lean()),
            Seg::Star(..) => "sorry /- star segments have no Lean form yet -/".into(),
        })
        .collect();
    format!("[{}]", parts.join(", "))
}

fn lean_side(s: &Side) -> String {
    format!("⟨{}, {}⟩", lean_segs(&s.segs), s.free)
}

pub fn lean_cfg(c: &SCfg) -> String {
    format!("⟨{}, {}, {}⟩", c.q, lean_side(&c.l), lean_side(&c.r))
}

fn lean_subst(s: &[Exp]) -> String {
    format!(
        "[{}]",
        s.iter().map(|e| e.lean()).collect::<Vec<_>>().join(", ")
    )
}

fn lean_step(s: &Step) -> String {
    match s {
        Step::Micro(k) => format!(".micro {k}"),
        Step::Reshape { right, op, k, i } => format!(".reshape {right} {op} {k} {i}"),
        Step::Apply(j, s) => format!(".apply {j} {}", lean_subst(s)),
        Step::IterR(j) => format!(".iterR {j}"),
        Step::IterL(j) => format!(".iterL {j}"),
        Step::SelfApp(s) => format!(".self {}", lean_subst(s)),
        Step::Star { .. } => "sorry /- star steps have no Lean form yet -/".into(),
    }
}

pub fn lean_steps(ss: &[Step]) -> String {
    format!(
        "[{}]",
        ss.iter().map(lean_step).collect::<Vec<_>>().join(", ")
    )
}

/// A Lean list of rules with certificates, `def <name> : List (Rule m n × Cert)`, and the
/// theorem that it checks, against the machine definition `machine`.
pub fn emit_lean(m: &Machine, name: &str, machine: &str, rules: &[(Rule, Cert)]) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "def {name} : List (Utmost.Macro.Rule {} {} × Utmost.Macro.Cert) := [",
        m.states, m.symbols
    );
    let names = default_names(8);
    for (i, (r, c)) in rules.iter().enumerate() {
        let rhs = match &r.rhs {
            Some(d) => format!("some {}", lean_cfg(d)),
            None => "none".to_string(),
        };
        let cert = match c {
            Cert::Direct(ss) => format!(".direct {}", lean_steps(ss)),
            Cert::Induct(k, b, s) => format!(".induct {k} {} {}", lean_steps(b), lean_steps(s)),
        };
        let sep = if i + 1 < rules.len() { "," } else { "" };
        let _ = writeln!(out, "  -- {i}: {}", r.text(&names));
        let _ = writeln!(out, "  (⟨{}, {rhs}⟩, {cert}){sep}", lean_cfg(&r.lhs));
    }
    let _ = writeln!(out, "]\n");
    let _ = writeln!(
        out,
        "theorem {name}_check : Utmost.Macro.checkRules {machine} {name} = true := by decide +kernel"
    );
    out
}

/* ---------- Command line ---------- */

const USAGE: &str = "usage: utmost macro <SPEC> --from <CFG> [--from <CFG>]... [--stop <ANCHOR>]...
                     [--split-tails] [--depth <D>] [--ctx <K>] [--fuel <F>]
                     [--lean <NAME>] [--check <N>]
  CFG     a symbolic configuration in the text form, e.g. '… 0 0 B (0 1)^x …'
  ANCHOR  Q:LEFT[HEAD]RIGHT, fixed cells around the head, '$' for a blank end
Runs each CFG forward symbolically to the first configuration an anchor hits (or a halt),
splitting exponents x -> 0 | x+1 (and with --split-tails the tails) where the run depends on
them, and prints one rule per case. --lean prints a Lean module checking them all;
--check N re-runs each rule concretely at N random instances.";

pub fn run_cli(args: &[String]) -> Result<(), String> {
    let spec = args.first().ok_or(USAGE)?;
    let m = Machine::parse_standard(spec).map_err(|e| e.to_string())?;
    let mut froms: Vec<String> = vec![];
    let mut stops: Vec<Anchor> = vec![];
    let mut opt = Prove::default();
    let mut lean: Option<String> = None;
    let mut check = 0usize;
    let mut i = 1;
    let val = |i: usize| -> Result<&String, String> {
        args.get(i)
            .ok_or_else(|| format!("{} needs a value", args[i - 1]))
    };
    while i < args.len() {
        match args[i].as_str() {
            "--from" => {
                froms.push(val(i + 1)?.clone());
                i += 1;
            }
            "--stop" => {
                stops.push(Anchor::parse(val(i + 1)?)?);
                i += 1;
            }
            "--split-tails" => opt.split_tails = true,
            "--depth" => {
                opt.depth = val(i + 1)?.parse().map_err(|_| "bad --depth")?;
                i += 1;
            }
            "--ctx" => {
                opt.drive.ctx = val(i + 1)?.parse().map_err(|_| "bad --ctx")?;
                i += 1;
            }
            "--fuel" => {
                opt.drive.fuel = val(i + 1)?.parse().map_err(|_| "bad --fuel")?;
                i += 1;
            }
            "--lean" => {
                lean = Some(val(i + 1)?.clone());
                i += 1;
            }
            "--check" => {
                check = val(i + 1)?.parse().map_err(|_| "bad --check")?;
                i += 1;
            }
            f => return Err(format!("unknown flag '{f}'\n{USAGE}")),
        }
        i += 1;
    }
    if froms.is_empty() {
        return Err(USAGE.into());
    }
    let stop = |c: &SCfg| stops.iter().any(|a| a.hits(c));
    let mut book = Book::default();
    let mut open = 0;
    for f in &froms {
        let mut names = vec![];
        let start = parse_cfg(f, m.symbols, &mut names)?;
        let names = if names.is_empty() {
            default_names(8)
        } else {
            names
        };
        println!("# from {}", start.text(&names));
        for case in prove(&m, &mut book, &start, &stop, &opt) {
            match (&case.end, case.rule) {
                (_, Some(j)) => println!("rule {j}: {}", book.rules[j].0.text(&names)),
                (End::Stuck(why, at), None) => {
                    open += 1;
                    println!(
                        "open: {}  stuck {:?} at  {}",
                        case.lhs.text(&names),
                        why,
                        at.text(&names)
                    );
                }
                (_, None) => {
                    open += 1;
                    println!("open: {}  (certificate failed)", case.lhs.text(&names));
                }
            }
        }
    }
    println!(
        "# {} rules ({} crossings and cases), {open} open",
        book.rules.len(),
        book.rules.len()
    );
    if check > 0 {
        let mut seed = 0x9e3779b97f4a7c15u64;
        let mut rnd = |k: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % k
        };
        let mut bad = 0;
        for (r, _) in &book.rules {
            let k = r.lhs.nvars().max(r.rhs.as_ref().map_or(0, |d| d.nvars()));
            for _ in 0..check {
                let nu: Vec<u64> = (0..k).map(|_| rnd(6)).collect();
                let tl: Vec<u8> = (0..rnd(6)).map(|_| rnd(m.symbols as u64) as u8).collect();
                let tr: Vec<u8> = (0..rnd(6)).map(|_| rnd(m.symbols as u64) as u8).collect();
                if !concrete_holds(&m, r, &nu, &tl, &tr, 1_000_000) {
                    bad += 1;
                    println!("CONCRETE FAILURE: {} at {nu:?}", r.text(&default_names(k)));
                    break;
                }
            }
        }
        println!(
            "# concrete check: {} rules x {check} instances, {bad} failures",
            book.rules.len()
        );
    }
    if let Some(name) = lean {
        println!("\n/- Lean -/\nimport Utmost.Macro\n");
        println!("{}", crate::emit::emit_lean(&m, "machine"));
        println!("{}", emit_lean(&m, &name, "machine", &book.rules));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn t26() -> Machine {
        Machine::parse_standard("1LB---_1RC0RB_1LD1LC_1RB0LA").unwrap()
    }

    fn rule(m: &Machine, lhs: &str, rhs: Option<&str>) -> Rule {
        let mut names = vec![];
        let l = parse_cfg(lhs, m.symbols, &mut names).unwrap();
        let r = rhs.map(|s| parse_cfg(s, m.symbols, &mut names).unwrap());
        Rule { lhs: l, rhs: r }
    }

    #[test]
    fn text_round_trip() {
        let m = t26();
        for s in [
            "… 0 0 B (0 1)^x …",
            "$ 1 0 C 1^(x+1) 0 1 …",
            "… (1 1 0)^(2x+y+3) A 0 $",
        ] {
            let mut names = vec![];
            let c = parse_cfg(s, m.symbols, &mut names).unwrap();
            let back = c.text(&names);
            let mut names2 = vec![];
            let c2 = parse_cfg(&back, m.symbols, &mut names2).unwrap();
            assert_eq!(c, c2, "{s} -> {back}");
        }
    }

    #[test]
    fn t26_right_pass_by_drive() {
        let m = t26();
        let mut book = Book::default();
        let mut names = vec![];
        let start = parse_cfg("… 0 0 B (0 1)^x 1^y 0 0 …", m.symbols, &mut names).unwrap();
        // stop at the first configuration where B has crossed both runs
        let stop = |c: &SCfg| c.q == 1 && c.r.segs.len() == 2;
        let (end, steps) = drive(&m, &mut book, &start, &stop, &Drive::default());
        let End::At(d) = end else { panic!("{end:?}") };
        let r = Rule {
            lhs: start,
            rhs: Some(d),
        };
        let cert = Cert::Direct(steps);
        assert!(check_rule(&m, &book.plain(), &r, &cert));
        book.add(r.clone(), cert);
        assert!(check_rules(&m, &book.rules));
        for x in 0..4 {
            for y in 0..4 {
                assert!(concrete_holds(&m, &r, &[x, y], &[1, 0, 1], &[1, 1], 1000));
            }
        }
    }

    #[test]
    fn hand_rules_check() {
        let m = t26();
        let r0 = rule(&m, "… 0 0 B 1 …", Some("… 0 0 0 B …"));
        let r1 = rule(&m, "… 0 0 B 0 1 …", Some("… 1 0 0 0 B …"));
        let r2 = rule(&m, "… 0 0 B 1^x …", Some("… 0^x 0 0 B …"));
        let r3 = rule(&m, "… A 1 …", None);
        let rules = vec![
            (r0, Cert::Direct(vec![Step::Micro(1)])),
            (r1, Cert::Direct(vec![Step::Micro(8)])),
            (r2.clone(), Cert::Direct(vec![Step::IterR(0)])),
            (
                r2,
                Cert::Induct(
                    0,
                    vec![],
                    vec![
                        Step::Micro(1),
                        Step::SelfApp(vec![Exp::var(0)]),
                        Step::Reshape {
                            right: false,
                            op: 3,
                            k: 0,
                            i: 2,
                        },
                    ],
                ),
            ),
            (r3, Cert::Direct(vec![Step::Micro(1)])),
        ];
        assert!(check_rules(&m, &rules));
        // a wrong right-hand side fails
        let bad = rule(&m, "… 0 0 B 1 …", Some("… 0 0 1 B …"));
        assert!(!check_rules(
            &m,
            &[(bad, Cert::Direct(vec![Step::Micro(1)]))]
        ));
    }

    #[test]
    fn prove_splits_cover() {
        // T26's left pass from C next to a 1, over 1^x 0 …: splits on x and the tail
        let m = t26();
        let mut book = Book::default();
        let mut names = vec![];
        let start = parse_cfg("… 0 1^x C 1 …", m.symbols, &mut names).unwrap();
        let stop = |c: &SCfg| c.q == 1;
        let opt = Prove {
            split_tails: true,
            ..Prove::default()
        };
        let cases = prove(&m, &mut book, &start, &stop, &opt);
        assert!(!cases.is_empty());
        assert!(check_rules(&m, &book.rules));
        for case in &cases {
            if let Some(j) = case.rule {
                let r = &book.rules[j].0;
                for x in 0..3 {
                    assert!(concrete_holds(
                        &m,
                        r,
                        &[x, 0, 0],
                        &[1, 1, 0, 1],
                        &[0, 1],
                        2000
                    ));
                }
            }
        }
    }
}
