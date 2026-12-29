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

use crate::macrorule::{self, head_cell, Book, Cert, Drive, End, Prove, Rule, SCfg, Seg, Side};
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

/// The extra segments of `c` past the pattern `p` on one side, if `c`'s side is an instance.
fn side_extra(p: &Side, c: &Side) -> Option<Vec<Seg>> {
    if !c.segs.starts_with(&p.segs) {
        return None;
    }
    let rest = c.segs[p.segs.len()..].to_vec();
    if p.free || (!c.free && rest.is_empty()) {
        Some(rest)
    } else {
        None
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exit {
    Halt,
    Marked,
    /// An instance of node `j`, with these segments put in front of its tails.
    Node {
        j: usize,
        extra_l: Vec<Seg>,
        extra_r: Vec<Seg>,
    },
}

#[derive(Clone, Debug)]
pub struct Edge {
    pub from: usize,
    /// The case of node `from`: its pattern with cells split off the tails, or a tail closed.
    pub case: SCfg,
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
}

/// Options of [`build`].
#[derive(Clone, Debug)]
pub struct Build {
    /// Cells kept on each side when a stuck configuration becomes a node.
    pub window: usize,
    /// Tail splits along one case at most.
    pub depth: usize,
    pub max_nodes: usize,
    pub fuel: u64,
}

impl Default for Build {
    fn default() -> Self {
        Build {
            window: 3,
            depth: 6,
            max_nodes: 2000,
            fuel: 10_000,
        }
    }
}

fn find_node(nodes: &[SCfg], c: &SCfg) -> Option<(usize, Vec<Seg>, Vec<Seg>)> {
    let mut best: Option<(usize, Vec<Seg>, Vec<Seg>, usize)> = None;
    for (j, p) in nodes.iter().enumerate() {
        if p.q != c.q {
            continue;
        }
        let (Some(xl), Some(xr)) = (side_extra(&p.l, &c.l), side_extra(&p.r, &c.r)) else {
            continue;
        };
        let size = p.l.segs.len() + p.r.segs.len();
        if best.as_ref().is_none_or(|b| size > b.3) {
            best = Some((j, xl, xr, size));
        }
    }
    best.map(|(j, l, r, _)| (j, l, r))
}

fn window_side(s: &Side, w: usize) -> Side {
    if !s.free && s.segs.len() <= w {
        return s.clone();
    }
    let keep = s
        .segs
        .iter()
        .take(w)
        .take_while(|x| matches!(x, Seg::Cell(_)))
        .cloned()
        .collect();
    Side {
        segs: keep,
        free: true,
    }
}

/// Build the graph from `starts`, adding a node wherever a case runs `depth` splits without
/// reaching one.
pub fn build(m: &Machine, closed: Option<&Closed>, starts: Vec<SCfg>, opt: &Build) -> Graph {
    let mut g = Graph {
        starts: starts.len(),
        trees: vec![],
        nodes: starts,
        edges: vec![],
        book: Book::default(),
        open: vec![],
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
        let stop =
            |c: &SCfg| find_node(&nodes_now, c).is_some() || closed.is_some_and(|a| a.marked(c));
        let (cases, tree) = macrorule::prove_tree(m, &mut g.book, &node, &stop, &popt);
        let mut at: Vec<usize> = vec![];
        for case in cases {
            at.push(g.edges.len());
            match (&case.end, case.rule) {
                (End::Halted, Some(j)) => g.edges.push(Edge {
                    from: i,
                    case: case.lhs,
                    rule: j,
                    exit: Exit::Halt,
                }),
                (End::At(c), Some(j)) => {
                    let exit = match find_node(&nodes_now, c) {
                        Some((k, extra_l, extra_r)) => Exit::Node {
                            j: k,
                            extra_l,
                            extra_r,
                        },
                        None => Exit::Marked,
                    };
                    g.edges.push(Edge {
                        from: i,
                        case: case.lhs,
                        rule: j,
                        exit,
                    });
                }
                (End::Stuck(why, c), None) if g.nodes.len() < opt.max_nodes => {
                    if matches!(why, macrorule::Why::Run(..)) {
                        g.open.push((i, case.lhs, format!("{why:?}")));
                        continue;
                    }
                    let fresh = SCfg {
                        q: c.q,
                        l: window_side(&c.l, opt.window),
                        r: window_side(&c.r, opt.window),
                    };
                    let k = match g.nodes.iter().position(|d| *d == fresh) {
                        Some(k) => k,
                        None => {
                            g.nodes.push(fresh.clone());
                            g.nodes.len() - 1
                        }
                    };
                    let (extra_l, extra_r) = (
                        side_extra(&fresh.l, &c.l).unwrap(),
                        side_extra(&fresh.r, &c.r).unwrap(),
                    );
                    let rule = Rule {
                        lhs: case.lhs.clone(),
                        rhs: Some(c.clone()),
                    };
                    let cert = Cert::Direct(case.steps.clone());
                    if !macrorule::check_rule(m, &g.book.plain(), &rule, &cert) {
                        g.open.push((i, case.lhs, "certificate failed".into()));
                        continue;
                    }
                    let j = g.book.add(rule, cert);
                    g.edges.push(Edge {
                        from: i,
                        case: case.lhs,
                        rule: j,
                        exit: Exit::Node {
                            j: k,
                            extra_l,
                            extra_r,
                        },
                    });
                }
                (end, _) => g.open.push((i, case.lhs, format!("{end:?}"))),
            }
        }
        at.push(g.edges.len());
        let edge_of: Vec<Option<usize>> = (0..at.len() - 1)
            .map(|k| (at[k + 1] > at[k]).then_some(at[k]))
            .collect();
        g.trees.push(relabel(&tree, &edge_of));
        i += 1;
    }
    g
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
    })
}

fn counts(segs: &[Seg], n: usize) -> Vec<u64> {
    let mut c = vec![0u64; n];
    for s in segs {
        if let Seg::Cell(a) = s {
            c[*a as usize] += 1;
        }
    }
    c
}

fn affine(k: u64, var: Option<&str>) -> String {
    match (k, var) {
        (0, Some(v)) => v.to_string(),
        (k, Some(v)) => format!("{v}+{k}"),
        (k, None) => k.to_string(),
    }
}

impl Graph {
    pub fn node_name(&self, i: usize) -> String {
        format!("N{i}")
    }

    /// The graph as a linear transition graph: node `Ni` has, for each free side, one quantity
    /// per symbol, the number of that symbol in the tail; an edge's variables are those counts
    /// of its case's tails.
    pub fn ltg(&self, n: usize) -> String {
        let mut out = String::new();
        let side_q = |free: bool, p: char| -> Vec<String> {
            if free {
                (0..n).map(|a| format!("{p}{a}")).collect()
            } else {
                vec![]
            }
        };
        for (i, d) in self.nodes.iter().enumerate() {
            let mut q = side_q(d.l.free, 'l');
            q.extend(side_q(d.r.free, 'r'));
            let _ = writeln!(
                out,
                "node {} {}   # {}",
                self.node_name(i),
                q.join(" "),
                d.text(&[])
            );
        }
        for (e_i, e) in self.edges.iter().enumerate() {
            let Exit::Node {
                j,
                extra_l,
                extra_r,
            } = &e.exit
            else {
                continue;
            };
            let src = &self.nodes[e.from];
            let dst = &self.nodes[*j];
            let mut sargs = vec![];
            let mut dargs = vec![];
            for (left, sp, dp, cs, extra, v) in [
                (true, &src.l, &dst.l, &e.case.l, extra_l, 'a'),
                (false, &src.r, &dst.r, &e.case.r, extra_r, 'b'),
            ] {
                let _ = left;
                let pre = counts(&cs.segs[sp.segs.len()..], n);
                let ex = counts(extra, n);
                for a in 0..n {
                    let var = format!("{v}{a}");
                    let var = cs.free.then_some(var.as_str());
                    if sp.free {
                        sargs.push(affine(pre[a], var));
                    }
                    if dp.free {
                        dargs.push(affine(ex[a], var));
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
            "{} nodes ({} start), {} edges ({h} halt, {mk} closed set, {nd} to nodes), {} open, {} rules",
            self.nodes.len(),
            self.starts,
            self.edges.len(),
            self.open.len(),
            self.book.rules.len()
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

fn side_instance(p: &Side, tail: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    // cells of the pattern, then the tail; None if the pattern has runs
    let mut v = vec![];
    for s in &p.segs {
        match s {
            Seg::Cell(a) => v.push(*a),
            _ => return None,
        }
    }
    Some((v, tail.to_vec()))
}

/// Which case of `node` the concrete tails fall in: the case whose split prefixes the tails
/// start with (a closed side asking for the tail to be exactly the prefix).
fn case_tails(node: &Side, case: &Side, tail: &[u8]) -> Option<Vec<u8>> {
    let pre: Vec<u8> = case.segs[node.segs.len()..]
        .iter()
        .map(|s| match s {
            Seg::Cell(a) => *a,
            _ => u8::MAX,
        })
        .collect();
    if !tail.starts_with(&pre) {
        return None;
    }
    let rest = &tail[pre.len()..];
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
    /// and the machine does what the case's exit says. Returns the failures.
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
                let gen = |free: bool, rnd: &mut dyn FnMut(u64) -> u64| -> Vec<u8> {
                    if !free {
                        return vec![];
                    }
                    let len = rnd(10);
                    (0..len).map(|_| rnd(n) as u8).collect()
                };
                let tl = gen(node.l.free, &mut rnd);
                let tr = gen(node.r.free, &mut rnd);
                let hits: Vec<(&Edge, Vec<u8>, Vec<u8>)> = edges
                    .iter()
                    .filter_map(|e| {
                        Some((
                            *e,
                            case_tails(&node.l, &e.case.l, &tl)?,
                            case_tails(&node.r, &e.case.r, &tr)?,
                        ))
                    })
                    .collect();
                if hits.len() != 1 {
                    bad.push(format!(
                        "N{i} tails {tl:?} {tr:?}: {} cases match",
                        hits.len()
                    ));
                    continue;
                }
                let (e, cl, cr) = &hits[0];
                let rule = &self.book.rules[e.rule].0;
                let ok = match &e.exit {
                    Exit::Halt => macrorule::concrete_holds(m, rule, &[], cl, cr, 1_000_000),
                    Exit::Marked => {
                        let d = rule.rhs.as_ref().unwrap();
                        let (q, l, r) = macrorule::instance(d, &[], cl, cr);
                        macrorule::concrete_holds(m, rule, &[], cl, cr, 1_000_000)
                            && closed.is_some_and(|a| a.contains(q, &l, &r))
                    }
                    Exit::Node {
                        j,
                        extra_l,
                        extra_r,
                    } => {
                        let dst = &self.nodes[*j];
                        let ex = |x: &[Seg]| -> Vec<u8> {
                            x.iter()
                                .map(|s| match s {
                                    Seg::Cell(a) => *a,
                                    _ => u8::MAX,
                                })
                                .collect()
                        };
                        let d = rule.rhs.as_ref().unwrap();
                        let mut nl = ex(extra_l);
                        if d.l.free {
                            nl.extend(cl);
                        }
                        let mut nr = ex(extra_r);
                        if d.r.free {
                            nr.extend(cr);
                        }
                        let target = macrorule::instance(dst, &[], &nl, &nr);
                        let got = macrorule::instance(d, &[], cl, cr);
                        let shape_ok = side_instance(&dst.l, &nl).is_some()
                            && (dst.l.free || nl.is_empty())
                            && (dst.r.free || nr.is_empty());
                        shape_ok
                            && target == got
                            && macrorule::concrete_holds(m, rule, &[], cl, cr, 1_000_000)
                    }
                };
                if !ok {
                    bad.push(format!("N{i} tails {tl:?} {tr:?}: exit {:?} fails", e.exit));
                }
            }
        }
        bad
    }
}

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
                     [--ltg <FILE>] [--lean <FILE>] [--verbose] [--validate <K>]
Builds a macro graph from the start nodes: --from configurations, else one node per exempt
class of the closed set in the Lean file (Mitm.ofTables and marksOfBits), its forced cells
up to K (default 4) on each side.";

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
    fn hex_round_trip() {
        let bits = hex_bits("0x8000002000000000000000002000040000").unwrap();
        assert_eq!(hex_of(&bits), "0x8000002000000000000000002000040000");
    }
}
