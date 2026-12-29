// Fast core of detsearch.py (same rules; see its docstring), from
// ../engine/detsearch.rs with one change that keeps the result: a leaf with
// no free entry left cannot be a candidate, so its hit runs are skipped
// (counted as 'full').
// Input file (from detsearch.py --dump): line 1 "m n vals"; then
// "Q R word" quiet rows, then "H name j gap tdev word" hit rows.
// Output: leaf tables, and CANDIDATE lines for hit runs that reach an
// entry the quiet battery never used.
use std::io::{BufRead, BufReader, Write};

const UNDEF: i32 = -1;
const HALT: i32 = -2;
const VOID: usize = 1;

fn step(x: &Vec<u64>) -> Vec<u64> { x.clone() }

fn r110_rows(word: &[u8], r: usize) -> Vec<Vec<u8>> {
    // word: bits, leftmost first; rightmost is the wall
    let mut cur: Vec<u8> = word.to_vec();
    let mut out = vec![cur.clone()];
    for _ in 0..r {
        let n = cur.len();
        let mut nx = vec![0u8; n + 1];
        for i in 0..n + 1 {
            // new cell i corresponds to old index i-1 (grow left by one)
            let get = |k: isize| -> u8 { if k < 0 || k as usize >= n { 0 } else { cur[k as usize] } };
            let c = i as isize - 1;
            let (l, m, rr) = (get(c - 1), get(c), get(c + 1));
            nx[i] = (110u32 >> (l * 4 + m * 2 + rr)) as u8 & 1;
        }
        // trim leading zeros
        let first = nx.iter().position(|&b| b == 1).unwrap();
        cur = nx[first..].to_vec();
        out.push(cur.clone());
    }
    out
}

#[derive(Clone)]
struct Test { word: Vec<u8>, r: usize, rows: Vec<Vec<u8>> }

#[derive(Clone)]
struct Cfg { tape: Vec<u8>, h: usize, q: usize, r: usize, steps: usize, np: usize }

enum Res { Undef(usize, Cfg), Halt(usize), Fail, Done }

struct S { m: usize, n: usize, val: Vec<u8>, quiet: Vec<Test>, hits: Vec<(String, Test)>, nodes: u64, nleaves: u64, nfull: u64, out: Vec<String>, frontier: Option<(usize, Vec<(Vec<i32>, usize, usize, Option<Cfg>)>)>, queue: Option<std::sync::Arc<std::sync::Mutex<Vec<(Vec<i32>, usize, usize, Option<Cfg>)>>>>, idle: Option<std::sync::Arc<std::sync::atomic::AtomicUsize>>,
           passdef: [[(u8, usize); 2]; 3], nv: [Vec<u8>; 2] }

impl S {
    fn is_pass(&self, q: usize, s: u8) -> bool { q < 3 && (s == 1 || s == 2) }
    fn run(&self, table: &Vec<i32>, t: &Test, cfg: Option<Cfg>, checked: bool) -> Res {
        let n = self.n;
        let mut c = match cfg {
            Some(c) => c,
            None => {
                let mut tape = vec![0u8; 8];
                for &b in &t.word { tape.push(if b == 0 { 1 } else { 2 }); }
                tape.extend(vec![0u8; 8]);
                Cfg { tape, h: 8, q: 0, r: 0, steps: 0, np: 0 }
            }
        };
        let limit = 3 * (t.word.len() + t.r) + 60;
        let mut total: usize = 0; let cap = 4 * (t.word.len() + t.r) * (t.r + 2);
        loop {
            let s = c.tape[c.h];
            let e = c.q * n + s as usize;
            let a = table[e];
            if a == UNDEF { return Res::Undef(e, c); }
            if a == HALT { return Res::Halt(c.r); }
            let w = (a & 15) as u8; let d: isize = if (a >> 4) & 1 == 1 { 1 } else { -1 }; let q2 = (a >> 5) as usize;
            let ispass = self.is_pass(c.q, s);
            total += 1; if !checked && total > cap { return Res::Fail; }
            if checked && !ispass {
                if s != 0 && (d < 0 || c.q >= 3) && self.val[w as usize] != self.val[s as usize] { return Res::Fail; }
                if s == 0 {
                    // distance from the word
                    let lm = c.tape.iter().position(|&x| x != 0);
                    if let Some(lm) = lm {
                        let rm = c.tape.len() - 1 - c.tape.iter().rev().position(|&x| x != 0).unwrap();
                        if c.h > rm + VOID || c.h + VOID < lm { return Res::Fail; }
                    }
                }
            }
            c.tape[c.h] = w;
            let nh = c.h as isize + d;
            if nh < 4 { let mut nt = vec![0u8; 64]; nt.extend_from_slice(&c.tape); c.tape = nt; c.h = (nh + 64) as usize; }
            else { c.h = nh as usize; if c.h + 5 >= c.tape.len() { c.tape.extend(vec![0u8; 64]); } }
            c.steps += 1;
            if !ispass { c.np += 1; if checked && c.np > t.word.len() + c.r + 40 { return Res::Fail; } }
            if checked && !ispass && q2 < 3 {
                let s2 = c.tape[c.h];
                if s2 == 1 || s2 == 2 {
                    if q2 != 0 || c.tape[c.h - 1] != 0 { return Res::Fail; }
                    let lm = c.tape.iter().position(|&x| x != 0).unwrap();
                    if c.h != lm { return Res::Fail; }
                    // decode and compare
                    let rm = c.tape.len() - 1 - c.tape.iter().rev().position(|&x| self.val[x as usize] != 0).unwrap_or(0);
                    let mut first = lm;
                    while first <= rm && self.val[c.tape[first] as usize] == 0 { first += 1; }
                    let dec: Vec<u8> = c.tape[first..=rm].iter().map(|&x| self.val[x as usize]).collect();
                    if c.r + 1 < t.rows.len() && dec == t.rows[c.r + 1] {
                        c.r += 1; c.steps = 0; c.np = 0;
                        if c.r == t.r { return Res::Done; }
                    } else if dec != t.rows[c.r] { return Res::Fail; }
                }
            }
            c.q = q2;
            if checked && c.steps > limit { return Res::Fail; }
        }
    }
    fn options(&self, e: usize, maxq: usize) -> Vec<(i32, usize)> {
        let q = e / self.n; let s = (e % self.n) as u8;
        let mut out = vec![];
        if self.is_pass(q, s) {
            let (newv, q2) = self.passdef[q][self.val[s as usize] as usize];
            // with three states every state is a pass state, so the return walks
            // left in pass states and must find extra symbols: the pass writes them
            for &w in &self.nv[newv as usize] { if self.m == 3 && w < 3 { continue; } out.push(((w as i32) | (1 << 4) | ((q2 as i32) << 5), maxq)); }
            return out;
        }
        let top = std::cmp::min(self.m, maxq + 2);
        // SKIP="D0=0RA,..." drops options already searched as their own subtree
        static SKIP: std::sync::OnceLock<String> = std::sync::OnceLock::new();
        let skip = SKIP.get_or_init(|| std::env::var("SKIP").unwrap_or_default());
        for q2 in 0..top { for w in 0..self.n { for d in 0..2 {
            if s != 0 && (d == 0 || q >= 3) && self.val[w] != self.val[s as usize] { continue; }
            if !skip.is_empty() {
                let tag = format!("{}{}={}{}{}", b"ABCDEFGH"[q] as char, s, w, if d == 1 { 'R' } else { 'L' }, b"ABCDEFGH"[q2] as char);
                if skip.split(',').any(|x| x == tag) { continue; }
            }
            out.push(((w as i32) | ((d as i32) << 4) | ((q2 as i32) << 5), std::cmp::max(maxq, q2)));
        }}}
        out
    }
    fn leaf(&mut self, t: &Vec<i32>) {
        self.nleaves += 1;
        if !t.iter().any(|&a| a == UNDEF) { self.nfull += 1; return; }
        if std::env::var("SHOWLEAVES").is_ok() && self.nleaves % 50 == 1 { eprintln!("leaf {}", fmt(t, self.m, self.n)); }
        let mut found: std::collections::BTreeMap<usize, Vec<String>> = Default::default();
        for (lab, ht) in &self.hits {
            match self.run(t, ht, None, true) { Res::Undef(e, _) => found.entry(e).or_default().push(lab.clone()),
                Res::Fail => { if let Res::Undef(e, _) = self.run(t, ht, None, false) { found.entry(e).or_default().push(format!("{} (after divergence)", lab)); } },
                _ => {} }
        }
        if !found.is_empty() {
            let mut s = format!("CANDIDATE {}", fmt(t, self.m, self.n));
            for (e, v) in &found { s += &format!("\n   entry {}{} reached on {} hits e.g. {:?}", b"ABCDEFGH"[e / self.n] as char, e % self.n, v.len(), &v[..std::cmp::min(4, v.len())]); }
            eprintln!("{}", s);
            self.out.push(s);
        }
    }
    fn dfs(&mut self, table: Vec<i32>, maxq: usize, mut ti: usize, mut cfg: Option<Cfg>) {
        self.nodes += 1;
        if self.nodes % 10_000_000 == 0 { eprintln!("nodes {} leaves {} ti {}", self.nodes, self.nleaves, ti); }
        if let Some((lim, fr)) = &mut self.frontier {
            if self.nodes as usize > *lim { fr.push((table, maxq, ti, cfg)); return; }
        }
        while ti < self.quiet.len() {
            let res = self.run(&table, &self.quiet[ti], cfg.take(), true);
            match res {
                Res::Done => { ti += 1; cfg = None; }
                Res::Fail | Res::Halt(_) => return,
                Res::Undef(e, c) => {
                    let opts = self.options(e, maxq);
                    if let (Some(q), Some(idle)) = (&self.queue, &self.idle) {
                        if idle.load(std::sync::atomic::Ordering::Relaxed) > 0 && opts.len() > 1 {
                            let mut g = q.lock().unwrap();
                            for (a, mq) in opts.iter().skip(1) { let mut t2 = table.clone(); t2[e] = *a; g.push((t2, *mq, ti, Some(c.clone()))); }
                            drop(g);
                            let (a, mq) = opts[0]; let mut t2 = table.clone(); t2[e] = a;
                            self.dfs(t2, mq, ti, Some(c.clone()));
                            return;
                        }
                    }
                    for (a, mq) in opts {
                        let mut t2 = table.clone(); t2[e] = a;
                        self.dfs(t2, mq, ti, Some(c.clone()));
                    }
                    return;
                }
            }
        }
        self.leaf(&table);
    }
}

fn fmt(t: &Vec<i32>, m: usize, n: usize) -> String {
    let l = b"ABCDEFGH";
    let mut parts = vec![];
    for q in 0..m { let mut p = String::new(); for s in 0..n { let a = t[q * n + s];
        if a == UNDEF { p += "..."; } else if a == HALT { p += "---"; } else {
            p += &format!("{}{}{}", a & 15, if (a >> 4) & 1 == 1 { 'R' } else { 'L' }, l[(a >> 5) as usize] as char); } }
        parts.push(p); }
    parts.join("_")
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let f = BufReader::new(std::fs::File::open(&args[1]).unwrap());
    let mut lines = f.lines();
    let hdr = lines.next().unwrap().unwrap();
    let hv: Vec<&str> = hdr.split_whitespace().collect();
    let m: usize = hv[0].parse().unwrap(); let n: usize = hv[1].parse().unwrap();
    let val: Vec<u8> = hv[2].bytes().map(|b| b - b'0').collect();
    let mut quiet = vec![]; let mut hits = vec![];
    for line in lines { let line = line.unwrap(); let v: Vec<&str> = line.split_whitespace().collect();
        if v[0] == "Q" { let r: usize = v[1].parse().unwrap(); let word: Vec<u8> = v[2].bytes().map(|b| b - b'0').collect();
            let rows = r110_rows(&word, r); quiet.push(Test { word, r, rows }); }
        else { let tdev: usize = v[4].parse().unwrap(); let r = tdev + 40; let word: Vec<u8> = v[5].bytes().map(|b| b - b'0').collect();
            let rows = r110_rows(&word, r); hits.push((format!("{} {} {}", v[1], v[2], v[3]), v[1].to_string(), Test { word, r, rows })); } }
    let nv0: Vec<u8> = (1..n as u8).filter(|&s| val[s as usize] == 0).collect();
    let nv1: Vec<u8> = (1..n as u8).filter(|&s| val[s as usize] == 1).collect();
    let nthreads: usize = if args.len() > 2 { args[2].parse().unwrap() } else { 1 };
    let mk = |quiet: Vec<Test>, hits: Vec<(String, Test)>| S { m, n, val: val.clone(), quiet, hits, nodes: 0, nleaves: 0, nfull: 0, out: vec![], frontier: None, queue: None, idle: None,
        passdef: [[(0, 0), (1, 1)], [(1, 0), (1, 2)], [(1, 0), (0, 2)]], nv: [nv0.clone(), nv1.clone()] };
    let t0 = std::time::Instant::now();
    // frontier: a BFS-ish cut by node budget
    let mut s0 = mk(quiet, hits.into_iter().map(|(l, _k, t)| (l, t)).collect());
    s0.frontier = Some((20000, vec![]));
    let mut init = vec![UNDEF; m * n];
    let mut maxq0 = 2usize;
    if args.len() > 3 {
        // prefill from a standard-format string ('...' = free, '---' = halt)
        let l = "ABCDEFGH";
        for (q, part) in args[3].split('_').enumerate() {
            let b = part.as_bytes();
            for k in 0..n { let a = &b[3 * k..3 * k + 3];
                if a == b"..." { continue; }
                if a == b"---" { init[q * n + k] = HALT; continue; }
                let w = (a[0] - b'0') as i32; let d = if a[1] == b'R' { 1 } else { 0 };
                let q2 = l.find(a[2] as char).unwrap(); maxq0 = maxq0.max(q2);
                init[q * n + k] = w | (d << 4) | ((q2 as i32) << 5); }
        }
    }
    s0.dfs(init, maxq0, 0, None);
    let (_, fr) = s0.frontier.take().unwrap();
    eprintln!("frontier {} nodes {} leaves {}", fr.len(), s0.nodes, s0.nleaves);
    let s0 = std::sync::Arc::new(s0);
    let tasks = std::sync::Arc::new(std::sync::Mutex::new(fr));
    let mut hs = vec![];
    let idle = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let active = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(nthreads));
    for _ in 0..nthreads {
        let tasks = tasks.clone(); let base = s0.clone(); let idle = idle.clone(); let active = active.clone();
        hs.push(std::thread::spawn(move || {
            let mut s = S { m: base.m, n: base.n, val: base.val.clone(), quiet: vec![], hits: vec![], nodes: 0, nleaves: 0, nfull: 0, out: vec![], frontier: None, queue: Some(tasks.clone()), idle: Some(idle.clone()), passdef: base.passdef, nv: base.nv.clone() };
            // share tests by cloning (small)
            s.quiet = base.quiet.iter().map(|t| Test { word: t.word.clone(), r: t.r, rows: t.rows.clone() }).collect();
            s.hits = base.hits.iter().map(|(l, t)| (l.clone(), Test { word: t.word.clone(), r: t.r, rows: t.rows.clone() })).collect();
            let mut waiting = false;
            loop {
                let job = { let mut g = tasks.lock().unwrap(); g.pop() };
                match job {
                    Some((t, mq, ti, c)) => { if waiting { idle.fetch_sub(1, std::sync::atomic::Ordering::SeqCst); active.fetch_add(1, std::sync::atomic::Ordering::SeqCst); waiting = false; } s.dfs(t, mq, ti, c) }
                    None => {
                        if !waiting { waiting = true; idle.fetch_add(1, std::sync::atomic::Ordering::SeqCst); active.fetch_sub(1, std::sync::atomic::Ordering::SeqCst); }
                        if active.load(std::sync::atomic::Ordering::SeqCst) == 0 { break; }
                        std::thread::sleep(std::time::Duration::from_millis(20));
                    }
                }
            }
            (s.nodes, s.nleaves, s.out, s.nfull)
        }));
    }
    let mut nodes = s0.nodes; let mut leaves = s0.nleaves; let mut outs = s0.out.clone(); let mut full = s0.nfull;
    for h in hs { let (a, b, c, d) = h.join().unwrap(); nodes += a; leaves += b; outs.extend(c); full += d; }
    let out = std::io::stdout(); let mut o = out.lock();
    for s in &outs { writeln!(o, "{}", s).unwrap(); }
    writeln!(o, "m {} n {} vals {:?} prefill {}: nodes {} leaves {} (full {}) candidates {} secs {:.1}", m, n, val, if args.len() > 3 { args[3].as_str() } else { "-" }, nodes, leaves, full, outs.len(), t0.elapsed().as_secs_f64()).unwrap();
    let _ = step(&vec![]);
}
