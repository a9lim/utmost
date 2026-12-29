//! Termination of string rewriting systems by matrix interpretations.
//!
//! A rule `l -> r` rewrites a word `u l v` to `u r v` anywhere. A matrix
//! interpretation gives each symbol a `d × d` matrix over the naturals whose
//! top-left and bottom-right entries are at least 1, and a word the product of
//! its symbols' matrices; the value of a word is the top-right entry of its
//! matrix. If `[l] ≥ [r]` entrywise then every rewrite with that rule leaves
//! the value where it was or lowers it, and if also `[l]` beats `[r]` in the
//! top-right entry, every rewrite lowers it (Hofbauer and Waldmann, 2006).
//!
//! A certificate is a list of stages, each an interpretation with a set of
//! rules it lowers strictly while it lowers none of the rules left over from
//! earlier stages the other way. The values of the stages, compared
//! lexicographically, then fall at every rewrite, so no word can be rewritten
//! for ever. Certificates are checked exactly here; there is no Lean checker
//! for them yet (the graph certificates of [`crate::ltg`] have one).
//!
//! The search is a SAT problem over the matrix entries in binary
//! ([`crate::sat::Solver`]), with every intermediate product bounded in width
//! so that it cannot overflow; a model is read back and re-checked here in
//! exact arithmetic before it is reported, so the solver is not trusted.

use crate::sat::{Lit, Outcome, Solver};
use std::collections::HashMap;
use std::fmt::Write as _;

/// A rewriting system over symbols `0 .. names.len()`.
#[derive(Clone, Debug)]
pub struct Srs {
    pub names: Vec<String>,
    pub rules: Vec<Rule>,
}

/// One rule, `lhs -> rhs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub lhs: Vec<usize>,
    pub rhs: Vec<usize>,
}

impl Srs {
    /// Read rules, one a line, `a b c -> d e` with whitespace-separated symbol
    /// names; `#` starts a comment, and an empty right side is allowed.
    pub fn parse(text: &str) -> Result<Srs, String> {
        let mut names: Vec<String> = Vec::new();
        let mut index: HashMap<String, usize> = HashMap::new();
        let mut rules = Vec::new();
        for (no, raw) in text.lines().enumerate() {
            let line = raw.split('#').next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            let (l, r) = line
                .split_once("->")
                .ok_or_else(|| format!("line {}: no `->`", no + 1))?;
            let mut side = |s: &str| -> Vec<usize> {
                s.split_whitespace()
                    .map(|tok| {
                        *index.entry(tok.to_string()).or_insert_with(|| {
                            names.push(tok.to_string());
                            names.len() - 1
                        })
                    })
                    .collect()
            };
            let lhs = side(l);
            let rhs = side(r);
            if lhs.is_empty() {
                return Err(format!("line {}: empty left side", no + 1));
            }
            rules.push(Rule { lhs, rhs });
        }
        Ok(Srs { names, rules })
    }

    /// A rule written back in the input format.
    pub fn show_rule(&self, r: &Rule) -> String {
        let side = |w: &[usize]| {
            w.iter()
                .map(|&s| self.names[s].as_str())
                .collect::<Vec<_>>()
                .join(" ")
        };
        format!("{} -> {}", side(&r.lhs), side(&r.rhs))
    }
}

/// A square matrix of naturals, row-major.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mat {
    pub d: usize,
    pub e: Vec<u128>,
}

impl Mat {
    pub fn identity(d: usize) -> Mat {
        let mut e = vec![0; d * d];
        for i in 0..d {
            e[i * d + i] = 1;
        }
        Mat { d, e }
    }

    #[inline]
    pub fn at(&self, i: usize, j: usize) -> u128 {
        self.e[i * self.d + j]
    }

    /// The product, or `None` if an entry overflows.
    pub fn mul(&self, o: &Mat) -> Option<Mat> {
        let d = self.d;
        let mut e = vec![0u128; d * d];
        for i in 0..d {
            for k in 0..d {
                let a = self.at(i, k);
                if a == 0 {
                    continue;
                }
                for j in 0..d {
                    let p = a.checked_mul(o.at(k, j))?;
                    e[i * d + j] = e[i * d + j].checked_add(p)?;
                }
            }
        }
        Some(Mat { d, e })
    }
}

/// One stage of a certificate: an interpretation and the rules it lowers
/// strictly.
#[derive(Clone, Debug)]
pub struct Stage {
    pub mats: Vec<Mat>,
    pub strict: Vec<usize>,
}

/// The interpretation of a word, or `None` on overflow.
pub fn interpret(mats: &[Mat], w: &[usize]) -> Option<Mat> {
    let d = mats[0].d;
    let mut m = Mat::identity(d);
    for &s in w {
        m = m.mul(&mats[s])?;
    }
    Some(m)
}

/// How one rule fares under one interpretation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fares {
    Strict,
    Weak,
    No,
}

pub fn fares(mats: &[Mat], r: &Rule) -> Fares {
    let (Some(p), Some(q)) = (interpret(mats, &r.lhs), interpret(mats, &r.rhs)) else {
        return Fares::No;
    };
    let d = p.d;
    if p.e.iter().zip(&q.e).any(|(a, b)| a < b) {
        return Fares::No;
    }
    if p.at(0, d - 1) > q.at(0, d - 1) {
        Fares::Strict
    } else {
        Fares::Weak
    }
}

/// Whether every matrix may be used: top-left and bottom-right entries at
/// least 1.
pub fn monotone(mats: &[Mat]) -> bool {
    mats.iter()
        .all(|m| m.at(0, 0) >= 1 && m.at(m.d - 1, m.d - 1) >= 1)
}

/// Check a whole certificate exactly: every stage monotone, every rule not yet
/// removed weakly lowered, the listed rules strictly lowered, and every rule
/// removed by the end. Returns the first problem found.
pub fn check(srs: &Srs, stages: &[Stage]) -> Result<(), String> {
    let mut left: Vec<bool> = vec![true; srs.rules.len()];
    for (k, st) in stages.iter().enumerate() {
        if st.mats.len() != srs.names.len() {
            return Err(format!(
                "stage {}: {} matrices for {} symbols",
                k,
                st.mats.len(),
                srs.names.len()
            ));
        }
        if !monotone(&st.mats) {
            return Err(format!("stage {}: a matrix with a zero corner", k));
        }
        for (i, r) in srs.rules.iter().enumerate() {
            if !left[i] {
                continue;
            }
            let f = fares(&st.mats, r);
            let want_strict = st.strict.contains(&i);
            match (f, want_strict) {
                (Fares::No, _) => {
                    return Err(format!(
                        "stage {}: rule {} rises: {}",
                        k,
                        i,
                        srs.show_rule(r)
                    ))
                }
                (Fares::Weak, true) => return Err(format!("stage {}: rule {} not strict", k, i)),
                _ => {}
            }
        }
        for &i in &st.strict {
            left[i] = false;
        }
    }
    if let Some(i) = left.iter().position(|&b| b) {
        return Err(format!(
            "rule {} never removed: {}",
            i,
            srs.show_rule(&srs.rules[i])
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Binary arithmetic in the solver.

#[derive(Clone, Copy, Debug)]
enum B {
    C(bool),
    L(Lit),
}

/// A natural number in binary, lowest bit first.
#[derive(Clone, Debug)]
struct Bv(Vec<B>);

struct Enc<'a> {
    s: &'a mut Solver,
    /// Bits past this are forced to 0.
    width: usize,
}

impl Enc<'_> {
    fn var(&mut self) -> Lit {
        self.s.new_var()
    }

    fn assert(&mut self, b: B) {
        match b {
            B::C(true) => {}
            B::C(false) => {
                let t = self.s.truth();
                self.s.add_clause(&[!t]);
            }
            B::L(l) => {
                self.s.add_clause(&[l]);
            }
        }
    }

    fn not(b: B) -> B {
        match b {
            B::C(v) => B::C(!v),
            B::L(l) => B::L(!l),
        }
    }

    fn and(&mut self, a: B, b: B) -> B {
        match (a, b) {
            (B::C(false), _) | (_, B::C(false)) => B::C(false),
            (B::C(true), x) | (x, B::C(true)) => x,
            (B::L(x), B::L(y)) => {
                if x == y {
                    return B::L(x);
                }
                if x == !y {
                    return B::C(false);
                }
                let c = self.var();
                self.s.add_clause(&[!c, x]);
                self.s.add_clause(&[!c, y]);
                self.s.add_clause(&[c, !x, !y]);
                B::L(c)
            }
        }
    }

    fn or(&mut self, a: B, b: B) -> B {
        let n = self.and(Self::not(a), Self::not(b));
        Self::not(n)
    }

    fn xor(&mut self, a: B, b: B) -> B {
        match (a, b) {
            (B::C(v), x) | (x, B::C(v)) => {
                if v {
                    Self::not(x)
                } else {
                    x
                }
            }
            (B::L(x), B::L(y)) => {
                if x == y {
                    return B::C(false);
                }
                if x == !y {
                    return B::C(true);
                }
                let c = self.var();
                self.s.add_clause(&[!c, x, y]);
                self.s.add_clause(&[!c, !x, !y]);
                self.s.add_clause(&[c, !x, y]);
                self.s.add_clause(&[c, x, !y]);
                B::L(c)
            }
        }
    }

    /// Sum and carry of three bits.
    fn full(&mut self, a: B, b: B, c: B) -> (B, B) {
        let ab = self.xor(a, b);
        let sum = self.xor(ab, c);
        let x = self.and(a, b);
        let y = self.and(ab, c);
        let carry = self.or(x, y);
        (sum, carry)
    }

    fn trim(&mut self, mut v: Vec<B>) -> Bv {
        while v.len() > self.width {
            let b = v.pop().unwrap();
            self.assert(Self::not(b));
        }
        while let Some(B::C(false)) = v.last() {
            v.pop();
        }
        Bv(v)
    }

    fn add(&mut self, x: &Bv, y: &Bv) -> Bv {
        let n = x.0.len().max(y.0.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = B::C(false);
        for i in 0..n {
            let a = *x.0.get(i).unwrap_or(&B::C(false));
            let b = *y.0.get(i).unwrap_or(&B::C(false));
            let (s, c) = self.full(a, b, carry);
            out.push(s);
            carry = c;
        }
        out.push(carry);
        self.trim(out)
    }

    fn mul(&mut self, x: &Bv, y: &Bv) -> Bv {
        let mut acc = Bv(Vec::new());
        for (i, &yb) in y.0.iter().enumerate() {
            if let B::C(false) = yb {
                continue;
            }
            let mut row: Vec<B> = vec![B::C(false); i];
            for &xb in &x.0 {
                let b = self.and(xb, yb);
                row.push(b);
            }
            let row = self.trim(row);
            acc = self.add(&acc, &row);
        }
        acc
    }

    /// A bit that is true exactly when `x ≥ y` (strict: `x > y`).
    fn cmp(&mut self, x: &Bv, y: &Bv, strict: bool) -> B {
        let n = x.0.len().max(y.0.len());
        // r: the comparison over the bits below i.
        let mut r = B::C(!strict);
        for i in 0..n {
            let a = *x.0.get(i).unwrap_or(&B::C(false));
            let b = *y.0.get(i).unwrap_or(&B::C(false));
            let gt = self.and(a, Self::not(b));
            let eq = Self::not(self.xor(a, b));
            let keep = self.and(eq, r);
            r = self.or(gt, keep);
        }
        r
    }

    fn value(&self, x: &Bv) -> u128 {
        let mut v = 0u128;
        for (i, b) in x.0.iter().enumerate() {
            let bit = match b {
                B::C(c) => *c,
                B::L(l) => self.s.value(*l),
            };
            if bit {
                v |= 1 << i;
            }
        }
        v
    }
}

type BMat = Vec<Bv>;

fn bmul(enc: &mut Enc, d: usize, p: &BMat, q: &BMat) -> BMat {
    let mut out = Vec::with_capacity(d * d);
    for i in 0..d {
        for j in 0..d {
            let mut acc = Bv(Vec::new());
            for k in 0..d {
                let t = enc.mul(&p[i * d + k], &q[k * d + j]);
                acc = enc.add(&acc, &t);
            }
            out.push(acc);
        }
    }
    out
}

/// Options for one interpretation search.
#[derive(Clone, Copy, Debug)]
pub struct Shape {
    /// Dimension.
    pub d: usize,
    /// Bits of each matrix entry.
    pub bits: usize,
    /// Bits of every product.
    pub width: usize,
    /// Upper triangular matrices only.
    pub triangular: bool,
}

/// Find an interpretation that lowers every rule in `rules` weakly and at
/// least one strictly, as many strictly as the budget allows. Returns the
/// matrices, re-checked, and the rules it lowers strictly.
pub fn search_stage(
    srs: &Srs,
    rules: &[usize],
    shape: Shape,
    conflicts: u64,
) -> Option<(Vec<Mat>, Vec<usize>)> {
    let d = shape.d;
    let mut s = Solver::new();
    let mut enc = Enc {
        s: &mut s,
        width: shape.width,
    };
    // Symbol matrices.
    let mut sym: Vec<BMat> = Vec::new();
    for _ in 0..srs.names.len() {
        let mut m = Vec::with_capacity(d * d);
        for i in 0..d {
            for j in 0..d {
                if shape.triangular && j < i {
                    m.push(Bv(Vec::new()));
                    continue;
                }
                let bits: Vec<B> = (0..shape.bits).map(|_| B::L(enc.var())).collect();
                m.push(Bv(bits));
            }
        }
        // Corners at least 1.
        for &c in &[0, d * d - 1] {
            let any = m[c].0.iter().fold(B::C(false), |acc, &b| enc.or(acc, b));
            enc.assert(any);
        }
        sym.push(m);
    }
    // Products of words, memoised by prefix.
    let mut memo: HashMap<Vec<usize>, BMat> = HashMap::new();
    let mut prod = |enc: &mut Enc, w: &[usize]| -> BMat {
        if w.is_empty() {
            let mut m = Vec::new();
            for i in 0..d {
                for j in 0..d {
                    m.push(Bv(if i == j { vec![B::C(true)] } else { Vec::new() }));
                }
            }
            return m;
        }
        let mut k = w.len();
        while k > 1 && !memo.contains_key(&w[..k]) {
            k -= 1;
        }
        let mut cur = if k == 1 && !memo.contains_key(&w[..1]) {
            sym[w[0]].clone()
        } else {
            memo[&w[..k]].clone()
        };
        for i in k..w.len() {
            cur = bmul(enc, d, &cur, &sym[w[i]]);
            memo.insert(w[..=i].to_vec(), cur.clone());
        }
        cur
    };
    let mut strict_lits: Vec<(usize, Lit)> = Vec::new();
    for &ri in rules {
        let r = &srs.rules[ri];
        let p = prod(&mut enc, &r.lhs);
        let q = prod(&mut enc, &r.rhs);
        for k in 0..d * d {
            let ge = enc.cmp(&p[k], &q[k], false);
            enc.assert(ge);
        }
        let gt = enc.cmp(&p[d - 1], &q[d - 1], true);
        let l = match gt {
            B::C(true) => enc.s.truth(),
            B::C(false) => !enc.s.truth(),
            B::L(l) => l,
        };
        strict_lits.push((ri, l));
    }
    // At least one strict.
    let any: Vec<Lit> = strict_lits.iter().map(|&(_, l)| l).collect();
    s.add_clause(&any);
    let mut best: Option<(Vec<Mat>, Vec<usize>)> = None;
    let mut forced: Vec<Lit> = Vec::new();
    loop {
        match s.solve(&forced, conflicts) {
            Outcome::Sat => {}
            o => {
                if best.is_none() && std::env::var_os("UTMOST_SRS_TRACE").is_some() {
                    eprintln!("    first call: {:?}", o);
                }
                break;
            }
        }
        let enc = Enc {
            s: &mut s,
            width: shape.width,
        };
        let mats: Vec<Mat> = sym
            .iter()
            .map(|m| Mat {
                d,
                e: m.iter().map(|b| enc.value(b)).collect(),
            })
            .collect();
        let mut strict = Vec::new();
        for &ri in rules {
            match fares(&mats, &srs.rules[ri]) {
                Fares::Strict => strict.push(ri),
                Fares::Weak => {}
                Fares::No => panic!("srs: a model that fails its own check"),
            }
        }
        assert!(!strict.is_empty() && monotone(&mats));
        // Ask for one more strict rule next time.
        forced = strict_lits
            .iter()
            .filter(|(ri, _)| strict.contains(ri))
            .map(|&(_, l)| l)
            .collect();
        let rest: Vec<Lit> = strict_lits
            .iter()
            .filter(|(ri, _)| !strict.contains(ri))
            .map(|&(_, l)| l)
            .collect();
        let done = rest.is_empty();
        best = Some((mats, strict));
        if done {
            break;
        }
        // A fresh selector so the clause can be retracted with the forcing.
        let sel = s.new_var();
        let mut c = rest.clone();
        c.push(!sel);
        s.add_clause(&c);
        forced.push(sel);
    }
    best
}

/// Search a whole certificate with the shapes in order, smallest first.
pub fn search(srs: &Srs, shapes: &[Shape], conflicts: u64, log: &mut String) -> Option<Vec<Stage>> {
    let (stages, left) = search_partial(srs, shapes, conflicts, log);
    left.is_empty().then_some(stages)
}

/// As [`search`], but keep the stages found when a stage can't be: returns
/// them with the rules no stage removed. Those rules are a relative
/// termination core: every infinite derivation eventually uses only them.
pub fn search_partial(
    srs: &Srs,
    shapes: &[Shape],
    conflicts: u64,
    log: &mut String,
) -> (Vec<Stage>, Vec<usize>) {
    let mut left: Vec<usize> = (0..srs.rules.len()).collect();
    let mut stages = Vec::new();
    while !left.is_empty() {
        let mut found = None;
        for &sh in shapes {
            let t = std::time::Instant::now();
            let got = search_stage(srs, &left, sh, conflicts);
            if std::env::var_os("UTMOST_SRS_TRACE").is_some() {
                eprintln!(
                    "  try d {} bits {} width {}: {} ({:.2} s)",
                    sh.d,
                    sh.bits,
                    sh.width,
                    if got.is_some() { "found" } else { "none" },
                    t.elapsed().as_secs_f64()
                );
            }
            if let Some(x) = got {
                found = Some((sh, x));
                break;
            }
        }
        let Some((sh, (mats, strict))) = found else {
            break;
        };
        let _ = writeln!(
            log,
            "stage {}: d {} bits {}{}: {} strict, {} left",
            stages.len(),
            sh.d,
            sh.bits,
            if sh.triangular { " tri" } else { "" },
            strict.len(),
            left.len() - strict.len()
        );
        left.retain(|r| !strict.contains(r));
        stages.push(Stage { mats, strict });
    }
    (stages, left)
}

/// Check a partial certificate exactly: as [`check`], except that the rules
/// in `left` may stay unremoved (they must still be weakly lowered by every
/// stage), and every other rule must be removed by some stage.
pub fn check_partial(srs: &Srs, stages: &[Stage], left: &[usize]) -> Result<(), String> {
    // The removed rules are checked as a system of their own, then the core
    // rules weak at every stage.
    let mut sub = srs.clone();
    let keep: Vec<usize> = (0..srs.rules.len()).filter(|i| !left.contains(i)).collect();
    let index: HashMap<usize, usize> = keep.iter().enumerate().map(|(k, &i)| (i, k)).collect();
    sub.rules = keep.iter().map(|&i| srs.rules[i].clone()).collect();
    let mapped: Vec<Stage> = stages
        .iter()
        .map(|st| Stage {
            mats: st.mats.clone(),
            strict: st
                .strict
                .iter()
                .filter_map(|i| index.get(i).copied())
                .collect(),
        })
        .collect();
    if mapped.iter().map(|s| s.strict.len()).sum::<usize>()
        != stages.iter().map(|s| s.strict.len()).sum::<usize>()
    {
        return Err("a rule in the core is listed as strict".into());
    }
    check(&sub, &mapped)?;
    for (k, st) in stages.iter().enumerate() {
        for &i in left {
            if fares(&st.mats, &srs.rules[i]) == Fares::No {
                return Err(format!(
                    "stage {}: core rule {} rises: {}",
                    k,
                    i,
                    srs.show_rule(&srs.rules[i])
                ));
            }
        }
    }
    Ok(())
}

/// The certificate in a readable form.
pub fn show(srs: &Srs, stages: &[Stage]) -> String {
    let mut out = String::new();
    for (k, st) in stages.iter().enumerate() {
        let d = st.mats[0].d;
        let _ = writeln!(out, "stage {} (d = {}):", k, d);
        for (s, m) in st.mats.iter().enumerate() {
            let rows: Vec<String> = (0..d)
                .map(|i| {
                    (0..d)
                        .map(|j| m.at(i, j).to_string())
                        .collect::<Vec<_>>()
                        .join(" ")
                })
                .collect();
            let _ = writeln!(out, "  {:>4} [{}]", srs.names[s], rows.join("; "));
        }
        for &r in &st.strict {
            let _ = writeln!(out, "  strict {:>3}: {}", r, srs.show_rule(&srs.rules[r]));
        }
    }
    out
}

/// `utmost srs FILE [--dims 1,2,3] [--bits 1,2] [--width W] [--conflicts N]`.
pub fn run_cmd(args: &[String]) -> Result<(), String> {
    let mut file = None;
    let mut dims = vec![1usize, 2, 3, 4];
    let mut bits = vec![1usize, 2];
    let mut width = 0usize;
    let mut conflicts = 200_000u64;
    let mut tri = false;
    let mut i = 0;
    let list = |s: &str| -> Result<Vec<usize>, String> {
        s.split(',')
            .map(|x| x.trim().parse::<usize>().map_err(|e| e.to_string()))
            .collect()
    };
    while i < args.len() {
        match args[i].as_str() {
            "--dims" => {
                i += 1;
                dims = list(args.get(i).ok_or("--dims needs a list")?)?;
            }
            "--bits" => {
                i += 1;
                bits = list(args.get(i).ok_or("--bits needs a list")?)?;
            }
            "--width" => {
                i += 1;
                width = args
                    .get(i)
                    .ok_or("--width needs a number")?
                    .parse()
                    .map_err(|e| format!("{e}"))?;
            }
            "--conflicts" => {
                i += 1;
                conflicts = args
                    .get(i)
                    .ok_or("--conflicts needs a number")?
                    .parse()
                    .map_err(|e| format!("{e}"))?;
            }
            "--tri" => tri = true,
            f => file = Some(f.to_string()),
        }
        i += 1;
    }
    let file = file.ok_or("usage: utmost srs FILE [--dims ..] [--bits ..] [--width W] [--tri]")?;
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{file}: {e}"))?;
    let srs = Srs::parse(&text)?;
    let mut shapes = Vec::new();
    for &d in &dims {
        for &b in &bits {
            let w = if width > 0 { width } else { (b * 4).max(8) };
            shapes.push(Shape {
                d,
                bits: b,
                width: w,
                triangular: tri,
            });
        }
    }
    let t0 = std::time::Instant::now();
    let mut log = String::new();
    let (stages, left) = search_partial(&srs, &shapes, conflicts, &mut log);
    print!("{log}");
    if left.is_empty() {
        check(&srs, &stages)?;
        print!("{}", show(&srs, &stages));
        println!(
            "terminating: {} stages, checked exactly, {:.2} s",
            stages.len(),
            t0.elapsed().as_secs_f64()
        );
    } else {
        check_partial(&srs, &stages, &left)?;
        print!("{}", show(&srs, &stages));
        for &i in &left {
            println!("core {:>3}: {}", i, srs.show_rule(&srs.rules[i]));
        }
        println!(
            "no certificate within the shapes tried: {} stages remove {} of {} rules, \
             checked exactly; every infinite derivation ends in the {} core rules ({:.2} s)",
            stages.len(),
            srs.rules.len() - left.len(),
            srs.rules.len(),
            left.len(),
            t0.elapsed().as_secs_f64()
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prove(text: &str) -> Option<Vec<Stage>> {
        let srs = Srs::parse(text).unwrap();
        let mut shapes = Vec::new();
        for d in 1..=3 {
            for b in 1..=2 {
                shapes.push(Shape {
                    d,
                    bits: b,
                    width: 8,
                    triangular: false,
                });
            }
        }
        let mut log = String::new();
        let st = search(&srs, &shapes, 100_000, &mut log)?;
        check(&srs, &st).unwrap();
        Some(st)
    }

    #[test]
    fn length_and_weight() {
        assert!(prove("a b -> b\nb b -> a").is_some());
    }

    #[test]
    fn needs_matrices() {
        // `a a b -> b a a` moves `b` left past `a a`: terminating, not by a
        // weight (it keeps the counts), by a matrix of dimension 2.
        assert!(prove("a a b -> b a a").is_some());
    }

    #[test]
    fn loops_have_no_certificate() {
        assert!(prove("a b -> b a\nb a -> a b").is_none());
    }
}
