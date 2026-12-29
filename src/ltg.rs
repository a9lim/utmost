//! Lexicographic linear ranking functions for linear transition graphs.
//!
//! A *linear transition graph* has nodes, each with a fixed number of
//! natural-number quantities, and edges `n(σ₁, …, σₖ) -> m(τ₁, …, τₗ)` whose
//! arguments are affine expressions with natural coefficients in the edge's
//! own variables. The edge lets a state `(n, σ(y))` move to `(m, τ(y))` for
//! every `y ∈ ℕ^p`. Side conditions are written as substitutions (`x+1` for
//! `x ≥ 1`, `2x` for even), as in the macro lane's rule format
//! (`decidability/targets/4x2-macro.md`, "Rule format").
//!
//! A ranking function gives every node `n` weights `w_n` and a constant `b_n`,
//! all natural, and a state the value `w_n · v + b_n`. It lowers an edge
//! weakly when the value cannot rise along it for any `y`, which (all
//! coefficients being natural) is a comparison of coefficients: for every
//! variable the source's coefficient is at least the target's, and the
//! constant terms compare the same way; strictly when the constant terms
//! differ by at least 1. A certificate is a list of stages as in
//! [`crate::srs`]: each stage lowers every edge not yet removed weakly and
//! removes those it lowers strictly. Then no path is infinite.
//!
//! Each stage is one linear program: weights, constants and a slack `s_e ≤ 1`
//! per edge, maximising `Σ s_e`. The edges that some ranking function can
//! lower strictly form a cone's support, so one optimum lowers all of them
//! strictly at once. The solution is turned into integers and checked
//! exactly; `lean/Utmost/Ltg.lean` checks the same certificate in the kernel.

use crate::lp::{gcd, rationalize, Lp, Solution};
use std::collections::HashMap;
use std::fmt::Write as _;

/// `c + Σ a[i]·y_i`.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Aff {
    pub c: u64,
    pub a: Vec<u64>,
}

impl Aff {
    pub fn coef(&self, i: usize) -> u64 {
        *self.a.get(i).unwrap_or(&0)
    }
}

#[derive(Clone, Debug)]
pub struct Edge {
    pub src: usize,
    pub sargs: Vec<Aff>,
    pub dst: usize,
    pub dargs: Vec<Aff>,
    /// Number of variables.
    pub vars: usize,
    /// The variable names, for printing.
    pub names: Vec<String>,
    /// An optional label.
    pub label: String,
}

#[derive(Clone, Debug, Default)]
pub struct Graph {
    pub nodes: Vec<String>,
    pub arity: Vec<usize>,
    /// Quantity names per node, when declared.
    pub qnames: Vec<Vec<String>>,
    pub edges: Vec<Edge>,
}

fn parse_aff(s: &str, vars: &mut Vec<String>) -> Result<Aff, String> {
    let mut out = Aff::default();
    let s = s.replace(' ', "");
    if s.is_empty() {
        return Err("empty expression".into());
    }
    for term in s.split('+') {
        if term.is_empty() {
            return Err(format!("bad expression `{s}`"));
        }
        let digits: String = term.chars().take_while(|c| c.is_ascii_digit()).collect();
        let rest = term[digits.len()..].trim_start_matches('*');
        let k: u64 = if digits.is_empty() {
            1
        } else {
            digits.parse().map_err(|e| format!("{e}"))?
        };
        if rest.is_empty() {
            out.c += k;
        } else {
            if !rest
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
            {
                return Err(format!("bad variable `{rest}`"));
            }
            let i = match vars.iter().position(|v| v == rest) {
                Some(i) => i,
                None => {
                    vars.push(rest.to_string());
                    vars.len() - 1
                }
            };
            if out.a.len() <= i {
                out.a.resize(i + 1, 0);
            }
            out.a[i] += k;
        }
    }
    Ok(out)
}

/// `NAME(e, e, …)` or `NAME`.
fn parse_call(s: &str, vars: &mut Vec<String>) -> Result<(String, Vec<Aff>), String> {
    let s = s.trim();
    match s.find('(') {
        None => Ok((s.to_string(), Vec::new())),
        Some(p) => {
            let name = s[..p].trim().to_string();
            let inner = s[p + 1..]
                .strip_suffix(')')
                .ok_or_else(|| format!("`{s}`: no closing parenthesis"))?;
            let mut args = Vec::new();
            if !inner.trim().is_empty() {
                for a in inner.split(',') {
                    args.push(parse_aff(a, vars)?);
                }
            }
            Ok((name, args))
        }
    }
}

impl Graph {
    fn node(&mut self, name: &str, arity: usize) -> Result<usize, String> {
        if let Some(i) = self.nodes.iter().position(|n| n == name) {
            if self.arity[i] != arity {
                return Err(format!(
                    "node {name}: {arity} arguments, {} before",
                    self.arity[i]
                ));
            }
            return Ok(i);
        }
        self.nodes.push(name.to_string());
        self.arity.push(arity);
        self.qnames
            .push((0..arity).map(|i| format!("q{i}")).collect());
        Ok(self.nodes.len() - 1)
    }

    /// Read a graph: `node NAME q1 q2 …` lines (optional) and edge lines
    /// `[label:] NAME(e, …) -> NAME(e, …)`; `#` starts a comment.
    pub fn parse(text: &str) -> Result<Graph, String> {
        let mut g = Graph::default();
        for (no, raw) in text.lines().enumerate() {
            let line = raw.split('#').next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            let err = |e: String| format!("line {}: {e}", no + 1);
            if let Some(rest) = line.strip_prefix("node ") {
                let mut it = rest.split_whitespace();
                let name = it.next().ok_or_else(|| err("node without a name".into()))?;
                let qs: Vec<String> = it.map(|s| s.to_string()).collect();
                let i = g.node(name, qs.len()).map_err(err)?;
                g.qnames[i] = qs;
                continue;
            }
            let (label, body) = match line.split_once(':') {
                Some((l, b)) if !l.contains('(') && !l.contains("->") => (l.trim().to_string(), b),
                _ => (String::new(), line),
            };
            let (l, r) = body.split_once("->").ok_or_else(|| err("no `->`".into()))?;
            let mut vars = Vec::new();
            let (sn, sargs) = parse_call(l, &mut vars).map_err(err)?;
            let (dn, dargs) = parse_call(r, &mut vars).map_err(err)?;
            let src = g.node(&sn, sargs.len()).map_err(err)?;
            let dst = g.node(&dn, dargs.len()).map_err(err)?;
            g.edges.push(Edge {
                src,
                sargs,
                dst,
                dargs,
                vars: vars.len(),
                names: vars,
                label,
            });
        }
        Ok(g)
    }

    pub fn show_edge(&self, e: &Edge) -> String {
        let aff = |a: &Aff| {
            let mut parts = Vec::new();
            for (i, &k) in a.a.iter().enumerate() {
                if k == 1 {
                    parts.push(e.names[i].clone());
                } else if k > 1 {
                    parts.push(format!("{k}{}", e.names[i]));
                }
            }
            if a.c > 0 || parts.is_empty() {
                parts.push(a.c.to_string());
            }
            parts.join("+")
        };
        let call = |n: usize, args: &[Aff]| {
            if args.is_empty() {
                self.nodes[n].clone()
            } else {
                format!(
                    "{}({})",
                    self.nodes[n],
                    args.iter().map(aff).collect::<Vec<_>>().join(", ")
                )
            }
        };
        let head = if e.label.is_empty() {
            String::new()
        } else {
            format!("{}: ", e.label)
        };
        format!(
            "{head}{} -> {}",
            call(e.src, &e.sargs),
            call(e.dst, &e.dargs)
        )
    }
}

/// A ranking function with natural weights.
#[derive(Clone, Debug)]
pub struct Rank {
    pub w: Vec<Vec<u64>>,
    pub b: Vec<u64>,
}

#[derive(Clone, Debug)]
pub struct Stage {
    pub rank: Rank,
    pub strict: Vec<usize>,
}

/// The coefficient of variable `i` and the constant term of the value's fall
/// along `e`, as (source part, target part).
fn parts(g: &Graph, rk: &Rank, e: &Edge) -> (Vec<(u128, u128)>, (u128, u128)) {
    let mut co = vec![(0u128, 0u128); e.vars];
    let (mut cs, mut ct) = (rk.b[e.src] as u128, rk.b[e.dst] as u128);
    for (q, a) in e.sargs.iter().enumerate() {
        let w = rk.w[e.src][q] as u128;
        cs += w * a.c as u128;
        for (i, slot) in co.iter_mut().enumerate() {
            slot.0 += w * a.coef(i) as u128;
        }
    }
    for (q, a) in e.dargs.iter().enumerate() {
        let w = rk.w[e.dst][q] as u128;
        ct += w * a.c as u128;
        for (i, slot) in co.iter_mut().enumerate() {
            slot.1 += w * a.coef(i) as u128;
        }
    }
    let _ = g;
    (co, (cs, ct))
}

/// How an edge fares: `Some(true)` strict, `Some(false)` weak, `None` rising.
pub fn fares(g: &Graph, rk: &Rank, e: &Edge) -> Option<bool> {
    let (co, (cs, ct)) = parts(g, rk, e);
    if co.iter().any(|&(s, t)| s < t) || cs < ct {
        return None;
    }
    Some(cs > ct)
}

/// Check a certificate exactly.
pub fn check(g: &Graph, stages: &[Stage]) -> Result<(), String> {
    let mut left = vec![true; g.edges.len()];
    for (k, st) in stages.iter().enumerate() {
        for (i, e) in g.edges.iter().enumerate() {
            if !left[i] {
                continue;
            }
            match (fares(g, &st.rank, e), st.strict.contains(&i)) {
                (None, _) => return Err(format!("stage {k}: edge {i} rises: {}", g.show_edge(e))),
                (Some(false), true) => return Err(format!("stage {k}: edge {i} not strict")),
                _ => {}
            }
        }
        for &i in &st.strict {
            left[i] = false;
        }
    }
    match left.iter().position(|&b| b) {
        Some(i) => Err(format!(
            "edge {i} never removed: {}",
            g.show_edge(&g.edges[i])
        )),
        None => Ok(()),
    }
}

/// One stage over the edges `live`: a ranking function lowering all of them
/// weakly and as many as possible strictly. `None` if none can be lowered
/// strictly.
pub fn stage(g: &Graph, live: &[usize]) -> Result<Option<Stage>, String> {
    // Variable layout: weights, then constants, then slacks.
    let mut off = Vec::with_capacity(g.nodes.len());
    let mut n = 0;
    for &a in &g.arity {
        off.push(n);
        n += a;
    }
    let boff = n;
    n += g.nodes.len();
    let soff = n;
    n += live.len();
    let mut lp = Lp::new(n);
    for (k, &ei) in live.iter().enumerate() {
        let e = &g.edges[ei];
        // Coefficient of each variable: source minus target ≥ 0, written
        // as target minus source ≤ 0.
        for i in 0..e.vars {
            let mut row: HashMap<usize, f64> = HashMap::new();
            for (q, a) in e.sargs.iter().enumerate() {
                if a.coef(i) > 0 {
                    *row.entry(off[e.src] + q).or_default() -= a.coef(i) as f64;
                }
            }
            for (q, a) in e.dargs.iter().enumerate() {
                if a.coef(i) > 0 {
                    *row.entry(off[e.dst] + q).or_default() += a.coef(i) as f64;
                }
            }
            let row: Vec<(usize, f64)> = row.into_iter().filter(|&(_, v)| v != 0.0).collect();
            if !row.is_empty() {
                lp.le(row, 0.0);
            }
        }
        // Constant term: source minus target ≥ s_e.
        let mut row: HashMap<usize, f64> = HashMap::new();
        for (q, a) in e.sargs.iter().enumerate() {
            if a.c > 0 {
                *row.entry(off[e.src] + q).or_default() -= a.c as f64;
            }
        }
        for (q, a) in e.dargs.iter().enumerate() {
            if a.c > 0 {
                *row.entry(off[e.dst] + q).or_default() += a.c as f64;
            }
        }
        *row.entry(boff + e.src).or_default() -= 1.0;
        *row.entry(boff + e.dst).or_default() += 1.0;
        *row.entry(soff + k).or_default() += 1.0;
        let row: Vec<(usize, f64)> = row.into_iter().filter(|&(_, v)| v != 0.0).collect();
        lp.le(row, 0.0);
        lp.le(vec![(soff + k, 1.0)], 1.0);
    }
    lp.obj = (0..live.len()).map(|k| (soff + k, 1.0)).collect();
    let (x, value) = match lp.solve(200_000) {
        Solution::Optimal { x, value } => (x, value),
        other => return Err(format!("lp: {other:?}")),
    };
    if value < 0.5 {
        return Ok(None);
    }
    let strict: Vec<usize> = live
        .iter()
        .enumerate()
        .filter(|&(k, _)| x[soff + k] > 0.5)
        .map(|(_, &ei)| ei)
        .collect();
    // Integers: rationalise, clear denominators, check; widen the
    // denominators if the first try fails.
    for &max_den in &[64u64, 1_000, 100_000, 10_000_000] {
        let rats: Vec<(i64, u64)> = x[..soff]
            .iter()
            .map(|&v| rationalize(v.max(0.0), max_den))
            .collect();
        let mut l = 1u64;
        let mut ok = true;
        for &(_, q) in &rats {
            let gq = gcd(l, q);
            match (l / gq).checked_mul(q) {
                Some(v) if v < 1 << 40 => l = v,
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        let ints: Vec<u64> = rats
            .iter()
            .map(|&(p, q)| (p.max(0) as u64) * (l / q))
            .collect();
        let mut rank = Rank {
            w: g.arity
                .iter()
                .enumerate()
                .map(|(i, &a)| ints[off[i]..off[i] + a].to_vec())
                .collect(),
            b: ints[boff..soff].to_vec(),
        };
        // Divide out a common factor.
        let gg = rank
            .w
            .iter()
            .flatten()
            .chain(rank.b.iter())
            .fold(0u64, |acc, &v| gcd(acc, v));
        if gg > 1 {
            for v in rank.w.iter_mut().flatten().chain(rank.b.iter_mut()) {
                *v /= gg;
            }
        }
        let good = live.iter().all(|&ei| match fares(g, &rank, &g.edges[ei]) {
            None => false,
            Some(s) => s || !strict.contains(&ei),
        });
        if good {
            return Ok(Some(Stage { rank, strict }));
        }
    }
    Err("lp: no exact integer solution near the floating one".into())
}

/// Stages until every edge is removed, or the edges left that no linear
/// ranking function lowers strictly.
pub fn search(g: &Graph) -> Result<(Vec<Stage>, Vec<usize>), String> {
    let mut live: Vec<usize> = (0..g.edges.len()).collect();
    let mut stages = Vec::new();
    while !live.is_empty() {
        match stage(g, &live)? {
            None => break,
            Some(st) => {
                live.retain(|e| !st.strict.contains(e));
                stages.push(st);
            }
        }
    }
    Ok((stages, live))
}

pub fn show(g: &Graph, stages: &[Stage]) -> String {
    let mut out = String::new();
    for (k, st) in stages.iter().enumerate() {
        let _ = writeln!(out, "stage {k}: {} edges strict", st.strict.len());
        for (i, name) in g.nodes.iter().enumerate() {
            let mut terms = Vec::new();
            for (q, &w) in st.rank.w[i].iter().enumerate() {
                if w > 0 {
                    terms.push(if w == 1 {
                        g.qnames[i][q].clone()
                    } else {
                        format!("{w}·{}", g.qnames[i][q])
                    });
                }
            }
            if st.rank.b[i] > 0 || terms.is_empty() {
                terms.push(st.rank.b[i].to_string());
            }
            let _ = writeln!(out, "  {name}: {}", terms.join(" + "));
        }
    }
    out
}

/// The graph and a certificate as a Lean module over `Utmost.Ltg`, with the
/// check by `decide +kernel`.
pub fn lean(g: &Graph, stages: &[Stage], ns: &str, source: &str) -> String {
    let mut out = String::new();
    let aff = |a: &Aff| {
        let mut co = a.a.clone();
        while co.last() == Some(&0) {
            co.pop();
        }
        format!("⟨{}, {:?}⟩", a.c, co)
    };
    let _ = writeln!(out, "import Utmost.Ltg\n");
    let _ = writeln!(
        out,
        "/-! Emitted by `utmost ltg --lean` from `{source}`. -/\n"
    );
    let _ = writeln!(out, "namespace {ns}\n\nopen Utmost.Ltg\n");
    let _ = writeln!(
        out,
        "/-- Nodes: {}. -/",
        g.nodes
            .iter()
            .enumerate()
            .map(|(i, n)| format!("{i} {n}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let _ = writeln!(out, "def graph : List Edge := [");
    for (i, e) in g.edges.iter().enumerate() {
        let sep = if i + 1 < g.edges.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "  ⟨{}, [{}], {}, [{}]⟩{sep}  -- {}",
            e.src,
            e.sargs.iter().map(aff).collect::<Vec<_>>().join(", "),
            e.dst,
            e.dargs.iter().map(aff).collect::<Vec<_>>().join(", "),
            g.show_edge(e)
        );
    }
    let _ = writeln!(out, "]\n\ndef ranks : List Rk := [");
    for (k, st) in stages.iter().enumerate() {
        let sep = if k + 1 < stages.len() { "," } else { "" };
        let _ = writeln!(out, "  ⟨{:?}, {:?}⟩{sep}", st.rank.w, st.rank.b);
    }
    let mut stage_of = vec![0usize; g.edges.len()];
    for (k, st) in stages.iter().enumerate() {
        for &e in &st.strict {
            stage_of[e] = k;
        }
    }
    let _ = writeln!(out, "]\n\ndef stageOf : List Nat := {:?}\n", stage_of);
    let _ = writeln!(
        out,
        "theorem graph_check : check graph ranks stageOf = true := by decide +kernel\n"
    );
    let _ = writeln!(out, "/-- No path of `graph` is infinite. -/");
    let _ = writeln!(
        out,
        "theorem graph_wf : WellFounded (fun t s => Step graph s t) := wf_of_check graph_check\n"
    );
    let _ = writeln!(out, "end {ns}");
    out
}

/// `utmost ltg FILE [--lean NAMESPACE]`.
pub fn run_cmd(args: &[String]) -> Result<(), String> {
    let file = args
        .first()
        .ok_or("usage: utmost ltg FILE [--lean NAMESPACE]")?;
    let lean_ns = args
        .iter()
        .position(|a| a == "--lean")
        .and_then(|i| args.get(i + 1))
        .cloned();
    let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let g = Graph::parse(&text)?;
    let t0 = std::time::Instant::now();
    let (stages, left) = search(&g)?;
    print!("{}", show(&g, &stages));
    if left.is_empty() {
        check(&g, &stages)?;
        if let Some(ns) = &lean_ns {
            let path = format!("{}.lean", ns.replace('.', "_"));
            std::fs::write(&path, lean(&g, &stages, ns, file))
                .map_err(|e| format!("{path}: {e}"))?;
            println!("wrote {path}");
        }
        println!(
            "terminating: {} nodes, {} edges, {} stages, checked exactly, {:.3} s",
            g.nodes.len(),
            g.edges.len(),
            stages.len(),
            t0.elapsed().as_secs_f64()
        );
    } else {
        println!(
            "{} edges left that no linear ranking function lowers strictly:",
            left.len()
        );
        for &e in &left {
            println!("  {}", g.show_edge(&g.edges[e]));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counter_loops() {
        // A two-counter loop: x falls, or x is refilled from y, which falls.
        let g = Graph::parse("L(x+1, y) -> L(x, y)\nL(0, y+1) -> L(y+5, y)").unwrap();
        let (st, left) = search(&g).unwrap();
        assert!(left.is_empty());
        check(&g, &st).unwrap();
    }

    #[test]
    fn rising_loop_is_left() {
        let g = Graph::parse("L(x) -> L(x+1)").unwrap();
        let (_, left) = search(&g).unwrap();
        assert_eq!(left, vec![0]);
    }
}
