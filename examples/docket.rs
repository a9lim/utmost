//! Probe one machine's closed set and rank by hand.
//!
//! ```bash
//! cargo run --release --example docket -- <SPEC> [--list] [--cand NAME]
//!     [--left TABLE] [--right TABLE] [--lwin K] [--rwin K] [--regrow]
//!     [--minimize]
//!     [--shapes D:B,...] [--conflicts N] [--first N] [--grow N] [--all N]
//!     [--levels K]
//!     [--quiet]
//! ```
//!
//! The closed set is, in this order: the greatest closed set over the side
//! automata given by `--left` and `--right` (a missing one is derived from
//! the other); the candidate of `utmost decide` named by `--cand`; or the
//! first candidate that settles every start configuration up to span 6.
//! `--lwin K` and `--rwin K` then refine a side by the window of its `K`
//! cells nearest the head, and `--lprod TABLE`, `--rprod TABLE` by a given
//! automaton, which leaves the marked set alone and gives a rank more classes
//! to tell apart; `--regrow` re-marks the greatest closed set
//! over the refined sides. `--minimize` rewrites the closed set, before any
//! refinement, over the smallest side automata that carry the same marked
//! set. The rank search runs over the result, and what it leaves is printed
//! transition by transition.
//!
//! `--conflicts`, `--first`, `--grow` and `--all` are the solver's budgets
//! (`rank::Effort`): for one machine, for a level strict on one transition,
//! for each attempt to make it strict on one more, and for a level strict on
//! all of them at once. `--levels K` stops the search after `K` levels, to
//! see which transitions are still live there.
//!
//! `--pairs` tries every pair of the parity automata, one on each side.
//! `--greedy` adds menu automata one at a time, keeping at each round the one
//! that leaves the fewest transitions. `--menu` tries a fixed list of such automata (see `menu_labels`) on either
//! side and on both, and `--lprod`/`--rprod` also take their names. `--save
//! FILE` appends a found certificate to a certificate file as `utmost rank
//! --certs` reads it, after a comment line holding the command.
//!
//! `--line FILE` reads this machine's certificate from a `--certs` file
//! instead of searching (with `--lean NAME`, to write it as a module).
//! `--lean NAME` writes the certificate found as a Lean module `NAME.lean` in
//! the current directory, for a kernel check of one machine.
//!
//! `--exempt PATTERN` (may be repeated; patterns as `utmost rank --exempt`
//! takes them) asks the rank to fall only outside the refined closed set and
//! the patterns, and reports what is found. It writes no certificate.
//!
//! A side automaton `TABLE` is its states separated by `/`, each state the
//! successors on symbols `0, 1, …` separated by commas, state 0 first:
//! `0,1,0/0,1,1` has two states.

use std::env;

use utmost::decide::{self, Effort};
use utmost::enumerate::Table;
use utmost::rank::{self, Fall, Origin, Transition};
use utmost::regular::{Mitm, Side};
use utmost::survey::{Surveyor, MAX_DERIVED_STATES};
use utmost::tm::{Action, Dir};
use utmost::Machine;

fn parse_side(text: &str, n: usize) -> Result<Side, String> {
    let mut d = Vec::new();
    let rows: Vec<&str> = text.split('/').collect();
    for row in &rows {
        let cells: Vec<&str> = row.split(',').collect();
        if cells.len() != n {
            return Err(format!("side state '{row}' needs {n} successors"));
        }
        for c in cells {
            let v: u32 = c
                .trim()
                .parse()
                .map_err(|_| format!("bad successor '{c}'"))?;
            if v as usize >= rows.len() {
                return Err(format!("successor {v} out of range"));
            }
            d.push(v);
        }
    }
    Ok(Side { k: rows.len(), d })
}

/// A side automaton by its name in the menu (`w1`, `p0`, …) or as a table.
fn named_side(text: &str, n: usize) -> Result<Side, String> {
    match menu_labels(n).into_iter().find(|(name, _)| name == text) {
        Some((_, side)) => Ok(side),
        None => parse_side(text, n),
    }
}

/// The product of a side automaton with the window of its `depth` nearest
/// cells, reachable part only; returns the product and each state's old state.
fn with_side(n: usize, d: &[u32], win: &Side) -> (Side, Vec<u32>) {
    let mut pairs = vec![(0u32, 0u32)];
    let mut index = std::collections::HashMap::from([((0u32, 0u32), 0u32)]);
    let mut out = Vec::new();
    let mut i = 0;
    while i < pairs.len() {
        let (a, w) = pairs[i];
        for x in 0..n {
            let next = (d[a as usize * n + x], win.d[w as usize * n + x]);
            let id = *index.entry(next).or_insert_with(|| {
                pairs.push(next);
                pairs.len() as u32 - 1
            });
            out.push(id);
        }
        i += 1;
    }
    (
        Side {
            k: pairs.len(),
            d: out,
        },
        pairs.iter().map(|p| p.0).collect(),
    )
}

/// `c` over the products of its side automata with `l` and `r`: the same
/// marked set of configurations, more classes.
fn refine(c: &Mitm, l: &Side, r: &Side) -> Mitm {
    let (left, lold) = with_side(c.n, &c.dl, l);
    let (right, rold) = with_side(c.n, &c.dr, r);
    let mut out = Mitm::over(c.m, c.n, left, right);
    for a in 0..out.kl {
        for q in 0..c.m {
            for s in 0..c.n {
                for b in 0..out.kr {
                    let old = ((lold[a] as usize * c.m + q) * c.n + s) * c.kr + rold[b] as usize;
                    out.nonhalt[((a * c.m + q) * c.n + s) * out.kr + b] = c.nonhalt[old];
                }
            }
        }
    }
    out
}

/// The labelling automata tried by `--menu`: windows (`w1`, `w2`), the parity
/// of the distance to the nearest cell holding a given symbol (`p0`, `p1`,
/// `p2`), the parity of the distance to the far end of the support (`pe`),
/// the parity of the length of the run of one symbol next to the head (`r0`,
/// `r1`, `r2`), parities of counts (`c1`, `c2`, `c12`), and whether a symbol
/// occurs (`has0`, `has1`, `has2`). With two symbols the list is `has1`
/// (whether the half-tape is blank), `pe`, `p1`, `r1` and `c1`.
fn menu_labels(n: usize) -> Vec<(String, Side)> {
    let mut out = vec![
        ("w1".to_string(), Side::window(n, 1)),
        ("w2".to_string(), Side::window(n, 2)),
    ];
    if n == 2 {
        // With two symbols the nearest 1 is the end of the run of 0s next to
        // the head, so `p1` is also that run's parity and there is no `r0`.
        for (name, table) in [
            ("has1", "0,1/1,1"),
            ("pe", "0,1/2,2/1,1"),
            ("p1", "0,1/2,1/1,1"),
            ("r1", "0,1/0,0"),
            ("c1", "0,1/1,0"),
        ] {
            out.push((name.to_string(), parse_side(table, n).unwrap()));
        }
    }
    if n == 3 {
        for (name, table) in [
            ("p0", "0,1,1/0,0,0"),
            ("p1", "0,1,0/2,1,2/1,1,1"),
            ("p2", "0,0,1/2,2,1/1,1,1"),
            ("pe", "0,1,1/2,2,2/1,1,1"),
            ("r0", "0,1,1/2,1,1/1,1,1"),
            ("r1", "0,1,0/0,0,0"),
            ("r2", "0,0,1/0,0,0"),
            ("c1", "0,1,0/1,0,1"),
            ("c2", "0,0,1/1,1,0"),
            ("c12", "0,1,1/1,0,0"),
            ("has0", "0,1,1/2,1,1/2,2,2"),
            ("has1", "0,1,0/1,1,1"),
            ("has2", "0,0,1/1,1,1"),
        ] {
            out.push((name.to_string(), parse_side(table, n).unwrap()));
        }
    }
    out
}

/// A shortest half-tape (nearest cell last) reaching each side state.
fn representatives(n: usize, k: usize, d: &[u32]) -> Vec<String> {
    let mut rep: Vec<Option<String>> = vec![None; k];
    rep[0] = Some(String::new());
    let mut queue = vec![0usize];
    let mut i = 0;
    while i < queue.len() {
        let a = queue[i];
        for x in 0..n {
            let b = d[a * n + x] as usize;
            if rep[b].is_none() {
                rep[b] = Some(format!("{}{}", rep[a].clone().unwrap(), x));
                queue.push(b);
            }
        }
        i += 1;
    }
    rep.into_iter()
        .map(|r| r.unwrap_or_else(|| "?".into()))
        .collect()
}

fn main() {
    if let Err(e) = run() {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let spec = args.first().ok_or("usage: docket <SPEC> [options]")?;
    let machine = Machine::parse_standard(spec).map_err(|e| e.to_string())?;
    let table = Table::from_machine(&machine).ok_or("machine too large")?;
    let (m, n) = (table.m as usize, table.n as usize);
    let mut split = Effort {
        rounds: 6,
        experiments: 3,
        max_states: MAX_DERIVED_STATES,
        max_span: 6,
        max_steps: 100_000,
    };
    let mut effort = rank::Effort::default();
    let (mut list, mut regrow, mut quiet, mut menu) = (false, false, false, false);
    let mut minimize = false;
    let mut growth = 0usize;
    let mut dump: Option<String> = None;
    let mut greedy = false;
    let mut pairs = false;
    let mut save: Option<String> = None;
    let mut lean: Option<String> = None;
    let mut line: Option<String> = None;
    let (mut cand, mut left, mut right): (Option<String>, Option<Side>, Option<Side>) =
        (None, None, None);
    let (mut lwin, mut rwin) = (0usize, 0usize);
    let (mut lprod, mut rprod): (Vec<Side>, Vec<Side>) = (Vec::new(), Vec::new());
    let mut exempt: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        let flag = args[i].as_str();
        i += 1;
        match flag {
            "--list" => list = true,
            "--regrow" => regrow = true,
            "--minimize" => minimize = true,
            "--quiet" => quiet = true,
            "--menu" => menu = true,
            "--pairs" => (menu, pairs) = (true, true),
            "--greedy" => greedy = true,
            _ => {
                let val = args
                    .get(i)
                    .ok_or_else(|| format!("{flag} requires a value"))?;
                let bad = || format!("invalid value '{val}' for {flag}");
                match flag {
                    "--cand" => cand = Some(val.clone()),
                    "--left" => left = Some(parse_side(val, n)?),
                    "--right" => right = Some(parse_side(val, n)?),
                    "--lprod" => lprod.push(named_side(val, n)?),
                    "--rprod" => rprod.push(named_side(val, n)?),
                    "--exempt" => exempt.push(val.clone()),
                    "--save" => save = Some(val.clone()),
                    "--lean" => lean = Some(val.clone()),
                    "--line" => line = Some(val.clone()),
                    "--dump" => dump = Some(val.clone()),
                    "--growth" => growth = val.parse().map_err(|_| bad())?,
                    "--lwin" => lwin = val.parse().map_err(|_| bad())?,
                    "--rwin" => rwin = val.parse().map_err(|_| bad())?,
                    "--max-span" => split.max_span = val.parse().map_err(|_| bad())?,
                    "--max-steps" => split.max_steps = val.parse().map_err(|_| bad())?,
                    "--conflicts" => effort.total_conflicts = val.parse().map_err(|_| bad())?,
                    "--first" => effort.first_conflicts = val.parse().map_err(|_| bad())?,
                    "--grow" => effort.grow_conflicts = val.parse().map_err(|_| bad())?,
                    "--levels" => effort.max_levels = val.parse().map_err(|_| bad())?,
                    "--all" => effort.all_conflicts = val.parse().map_err(|_| bad())?,
                    "--shapes" => {
                        effort.shapes = val
                            .split(',')
                            .map(|p| {
                                let (d, b) = p.split_once(':')?;
                                Some((d.parse().ok()?, b.parse().ok()?))
                            })
                            .collect::<Option<Vec<_>>>()
                            .ok_or_else(bad)?
                    }
                    _ => return Err(format!("unknown flag '{flag}'")),
                }
                i += 1;
            }
        }
    }
    if let Some(path) = &line {
        // A certificate built elsewhere (`decidability/docket2x3/buildrank.py`):
        // read its line, which checks it, and write it as a Lean module.
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        let row = text
            .lines()
            .find(|l| !l.starts_with('#') && l.split('\t').next() == Some(spec.as_str()))
            .ok_or_else(|| format!("{path}: no line for {spec}"))?;
        let entry = utmost::cell::Entry::parse_line(table.m, table.n, row)?;
        let unmarked = entry.cert.nonhalt.iter().filter(|&&b| !b).count();
        let squares: usize = entry.levels.iter().map(|l| l.d * l.d).sum();
        println!(
            "{spec}: sides {}x{}, {} unmarked classes, {} levels (d = {:?}), weight {}",
            entry.cert.kl,
            entry.cert.kr,
            unmarked,
            entry.levels.len(),
            entry.levels.iter().map(|l| l.d).collect::<Vec<_>>(),
            unmarked * n * (1 + squares)
        );
        if let Some(name) = &lean {
            let mut out = String::from("import Utmost.Rank\n\n");
            out.push_str(&utmost::emit::emit_lean(&table.to_machine(), name));
            out.push('\n');
            out.push_str(&entry.cert.emit_lean(&format!("{name}Closed")));
            out.push_str(&format!("\ntheorem {name}Closed_check : {name}Closed.check {name} = true := by decide +kernel\n\n"));
            out.push_str(&rank::emit_lean(&entry.cert, &entry.levels, name));
            out.push('\n');
            out.push_str(&rank::emit_lean_theorem(name));
            out.push_str(&format!("\n#print axioms {name}_decided\n"));
            let file = format!("{name}.lean");
            std::fs::write(&file, out).map_err(|e| format!("{file}: {e}"))?;
            println!("Lean written to {file}");
        }
        return Ok(());
    }
    let mut surveyor = Surveyor::new(table.n, split.max_steps).with_max_states(40);
    let (source, mut cert) = match (left, right) {
        (Some(l), Some(r)) => {
            let mut c = Mitm::over(m, n, l, r);
            c.mark_greatest_closed(&table);
            ("given sides".to_string(), c)
        }
        (Some(l), None) => (
            "given left".to_string(),
            Mitm::from_left(&table, &l, split.max_states).ok_or("derived side too large")?,
        ),
        (None, Some(r)) => (
            "given right".to_string(),
            Mitm::from_right(&table, &r, split.max_states).ok_or("derived side too large")?,
        ),
        (None, None) => {
            let cands = decide::candidates(&mut surveyor, &table, split);
            if list {
                for (name, c) in &cands {
                    let a = decide::audit(&table, c, split.max_span, split.max_steps);
                    println!(
                        "{name}: {}x{} marked={} halted={} absorbed={} unresolved={} max_halt={} max_absorb={}",
                        c.kl, c.kr, c.marked(), a.halted, a.absorbed, a.unresolved, a.max_halt, a.max_absorb
                    );
                }
            }
            match cand {
                Some(name) => cands
                    .into_iter()
                    .find(|(s, _)| *s == name)
                    .ok_or("no such candidate")?,
                None => match cands
                    .into_iter()
                    .find(|(_, c)| decide::settles(&table, c, split.max_span, split.max_steps))
                {
                    Some(found) => found,
                    None => {
                        // As `utmost rank`: join searched closed sets.
                        let empty = Mitm::over(m, n, Side::window(n, 0), Side::window(n, 0));
                        let (c, patches) =
                            decide::patched(&table, empty, split).ok_or("no closed set settles")?;
                        (format!("patched-{patches}"), c)
                    }
                },
            }
        }
    };
    if minimize {
        cert = utmost::search::minimize(&cert);
    }
    if lwin > 0 || rwin > 0 {
        cert = refine(&cert, &Side::window(n, lwin), &Side::window(n, rwin));
    }
    let one = Side::window(n, 0);
    for l in &lprod {
        cert = refine(&cert, l, &one);
    }
    for r in &rprod {
        cert = refine(&cert, &one, r);
    }
    if regrow {
        cert.mark_greatest_closed(&table);
    }
    if greedy {
        // Labellings added one at a time: each round tries every menu
        // labelling on either side over the ones already chosen and keeps the
        // one that leaves the fewest transitions.
        let labels: Vec<(String, Side)> = menu_labels(n)
            .into_iter()
            .filter(|(name, _)| name != "w2")
            .collect();
        let none = Side::window(n, 0);
        let mut cur = cert.clone();
        let mut chosen: Vec<String> = Vec::new();
        let mut last = rank::search(&cur, &table, &effort).remaining;
        println!("greedy {spec}: start {}x{}, {} left", cur.kl, cur.kr, last);
        for round in 1..=4 {
            let mut best: Option<(usize, usize, String, Mitm)> = None;
            for (name, side) in &labels {
                for left in [true, false] {
                    let c = if left {
                        refine(&cur, side, &none)
                    } else {
                        refine(&cur, &none, side)
                    };
                    if (c.kl, c.kr) == (cur.kl, cur.kr) || c.kl * c.kr > 1500 {
                        continue;
                    }
                    let found = rank::search(&c, &table, &effort);
                    let option = format!("{} {name}", if left { "--lprod" } else { "--rprod" });
                    let key = (found.remaining, c.kl * c.kr);
                    if best.as_ref().is_none_or(|b| key < (b.0, b.1)) {
                        best = Some((found.remaining, c.kl * c.kr, option, c));
                    }
                    if found.complete() {
                        break;
                    }
                }
                if best.as_ref().is_some_and(|b| b.0 == 0) {
                    break;
                }
            }
            let Some((remaining, _, option, c)) = best else {
                break;
            };
            chosen.push(option);
            println!(
                "  round {round}: {} -> sides {}x{}, {} left",
                chosen.join(" "),
                c.kl,
                c.kr,
                remaining
            );
            if remaining == 0 {
                println!("RANK FOUND with {}", chosen.join(" "));
                return Ok(());
            }
            if remaining >= last && round >= 2 {
                break;
            }
            last = remaining;
            cur = c;
        }
        println!("NO RANK by greedy labelling");
        return Ok(());
    }
    if menu {
        // Every labelling of the menu on the left, on the right, and the
        // same one on both: how many transitions the rank search leaves.
        let labels = menu_labels(n);
        let mut best: Vec<(usize, usize, String)> = Vec::new();
        let none = ("-".to_string(), Side::window(n, 0));
        type Label = (String, Side);
        let mut combos: Vec<(&Label, &Label)> = Vec::new();
        for l in &labels {
            combos.push((&none, l));
            combos.push((l, &none));
        }
        for l in &labels {
            combos.push((l, l));
        }
        if pairs {
            let parity = |name: &str| name.starts_with('p') || name.starts_with('r');
            combos.clear();
            for l in labels.iter().filter(|l| parity(&l.0)) {
                for r in labels.iter().filter(|r| parity(&r.0)) {
                    combos.push((l, r));
                }
            }
        }
        for (l, r) in combos {
            let c = refine(&cert, &l.1, &r.1);
            let found = rank::search(&c, &table, &effort);
            println!(
                "  left={} right={}: sides {}x{}, {} of {} left{}",
                l.0,
                r.0,
                c.kl,
                c.kr,
                found.remaining,
                found.transitions,
                if found.complete() { "  RANK FOUND" } else { "" }
            );
            best.push((
                found.remaining,
                found.transitions,
                format!("left={} right={}", l.0, r.0),
            ));
            if found.complete() {
                break;
            }
        }
        best.sort();
        println!("best: {:?}", &best[..best.len().min(4)]);
        return Ok(());
    }
    if !cert.check(&table) {
        return Err("certificate fails its check".into());
    }
    let audit = decide::audit(&table, &cert, split.max_span, split.max_steps);
    println!(
        "machine={spec} source={source} sides={}x{} classes={} marked={}",
        cert.kl,
        cert.kr,
        cert.nonhalt.len(),
        cert.marked()
    );
    println!(
        "span<={}: marked={} halted={} (slowest {}) absorbed={} (longest {}) unresolved={}",
        split.max_span,
        audit.marked,
        audit.halted,
        audit.max_halt,
        audit.absorbed,
        audit.max_absorb,
        audit.unresolved
    );
    if let Some(path) = dump {
        // The certificate as plain text: sizes, the two side tables, the marking.
        let join = |v: &[u32]| {
            v.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        };
        let bits: String = cert
            .nonhalt
            .iter()
            .map(|&b| if b { '1' } else { '0' })
            .collect();
        let text = format!(
            "{spec}\n{m} {n} {} {}\n{}\n{}\n{bits}\n",
            cert.kl,
            cert.kr,
            join(&cert.dl),
            join(&cert.dr)
        );
        std::fs::write(&path, text).map_err(|e| format!("{path}: {e}"))?;
        return Ok(());
    }
    if growth > 0 {
        // Slowest halt, longest run into the set and unresolved runs, for
        // start configurations up to each span.
        let (mut halts, mut absorbs, mut open) = (Vec::new(), Vec::new(), Vec::new());
        for span in 1..=growth {
            let a = decide::audit(&table, &cert, span, split.max_steps);
            halts.push(a.max_halt.to_string());
            absorbs.push(a.max_absorb.to_string());
            open.push(a.unresolved.to_string());
        }
        println!("  slowest halt: {}", halts.join(" "));
        println!("  longest absorb: {}", absorbs.join(" "));
        println!("  unresolved: {}", open.join(" "));
        // The first few start configurations that neither halt nor enter
        // the set, to look at by hand.
        let mut shown = 0;
        decide::for_each_start(m, n, growth, |state, cells, head| {
            if shown < 8
                && decide::fate(&table, &cert, state, cells, head, split.max_steps)
                    == decide::Fate::Unresolved
            {
                shown += 1;
                let text = |c: &[u8]| c.iter().map(|x| x.to_string()).collect::<String>();
                println!(
                    "  unresolved start: {}:{}[{}]{}",
                    (b'A' + state as u8) as char,
                    text(&cells[..head]),
                    cells[head],
                    text(&cells[head + 1..])
                );
            }
        });
        return Ok(());
    }
    let lrep = representatives(n, cert.kl, &cert.dl);
    let rrep = representatives(n, cert.kr, &cert.dr);
    let name = |class: u32| {
        let c = class as usize;
        let b = c % cert.kr;
        let s = (c / cert.kr) % n;
        let q = (c / cert.kr / n) % m;
        let a = c / cert.kr / n / m;
        format!(
            "L{a}<{}> {}{s} R{b}<{}>",
            lrep[a],
            (b'A' + q as u8) as char,
            rrep[b].chars().rev().collect::<String>()
        )
    };
    if !quiet {
        println!("left automaton (state: successors on 0..; shortest word, far end first):");
        for a in 0..cert.kl {
            println!("  L{a}: {:?}  <{}>", &cert.dl[a * n..(a + 1) * n], lrep[a]);
        }
        println!("right automaton (shortest word shown head-side first):");
        for b in 0..cert.kr {
            println!(
                "  R{b}: {:?}  <{}>",
                &cert.dr[b * n..(b + 1) * n],
                rrep[b].chars().rev().collect::<String>()
            );
        }
        println!("marked classes:");
        for (c, &on) in cert.nonhalt.iter().enumerate() {
            if on {
                println!("  {}", name(c as u32));
            }
        }
    }
    // With --exempt the rank is asked to fall only outside the closed set
    // and the patterns, as `utmost rank --exempt` does over its own closed
    // sets; here the closed set is the refined one. This reports whether
    // such a rank exists and what is left, and writes nothing.
    let searched = match utmost::pattern::parse_all(table.m as usize, n, &exempt)? {
        None => cert.clone(),
        Some(e) => {
            if save.is_some() || lean.is_some() {
                return Err("--exempt goes without --save and --lean".into());
            }
            let (cert, e) = utmost::pattern::over_product(&cert, &e);
            let marked = cert.with_marks(&e);
            println!(
                "exempt: sides={}x{} classes={} marked with the patterns={}",
                marked.kl,
                marked.kr,
                marked.nonhalt.len(),
                marked.nonhalt.iter().filter(|&&b| b).count()
            );
            marked
        }
    };
    let found = rank::search(&searched, &table, &effort);
    let mut live: Vec<Transition> = rank::transitions(&searched, &table);
    let total = live.len();
    for (i, level) in found.levels.iter().enumerate() {
        let before = live.len();
        live.retain(|t| level.fall(t) != Fall::Strict);
        println!(
            "  level {}: {} d={} max entry {}, strict on {} of {before}",
            i + 1,
            match found.origins[i] {
                Origin::Free => "free".to_string(),
                Origin::Solved { d, bound } => format!("solver {d}:{bound}"),
            },
            level.d,
            level.max_entry(),
            before - live.len()
        );
    }
    println!(
        "{}: {} levels over {total} transitions, {} left, {} conflicts",
        if found.complete() {
            "RANK FOUND"
        } else {
            "NO RANK"
        },
        found.levels.len(),
        live.len(),
        found.conflicts
    );
    if let Some(name) = &lean {
        // The certificate as a Lean module of its own, as `utmost rank
        // <SPEC> --lean` writes one for a certificate it found.
        if !found.complete() {
            return Err("no rank to emit".into());
        }
        let mut text = String::from("import Utmost.Rank\n\n");
        text.push_str(&utmost::emit::emit_lean(&table.to_machine(), name));
        text.push('\n');
        text.push_str(&cert.emit_lean(&format!("{name}Closed")));
        text.push_str(&format!("\ntheorem {name}Closed_check : {name}Closed.check {name} = true := by decide +kernel\n\n"));
        text.push_str(&rank::emit_lean(&cert, &found.levels, name));
        text.push('\n');
        text.push_str(&rank::emit_lean_theorem(name));
        text.push_str(&format!("\n#print axioms {name}_decided\n"));
        let path = format!("{name}.lean");
        std::fs::write(&path, text).map_err(|e| format!("{path}: {e}"))?;
        println!("Lean written to {path}");
    }
    if let Some(path) = save {
        if !found.complete() {
            return Err("no rank to save".into());
        }
        use std::io::Write;
        let how = format!(
            "cargo run --release --example docket -- {}",
            args.iter()
                .filter(|a| *a != "--save" && **a != path)
                .cloned()
                .collect::<Vec<_>>()
                .join(" ")
        );
        let entry = utmost::cell::Entry {
            table,
            cert: cert.clone(),
            levels: found.levels.clone(),
        };
        let line = entry.to_line();
        utmost::cell::Entry::parse_line(table.m, table.n, &line)
            .map_err(|e| format!("the certificate fails its check: {e}"))?;
        let mut file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path)
            .map_err(|e| format!("{path}: {e}"))?;
        file.write_all(format!("# {how}\n{line}\n").as_bytes())
            .map_err(|e| format!("{path}: {e}"))?;
        println!("saved to {path}");
    }
    // Classes are named over the automata of the closed set, which are not
    // those of the search when patterns are exempted.
    if !found.complete() && !quiet && exempt.is_empty() {
        println!("transitions left:");
        for t in &live {
            let c = t.src as usize;
            let (q, s) = ((c / cert.kr / n) % m, (c / cert.kr) % n);
            let act = match Table::decode(table.m, table.cells[q * n + s]) {
                Action::Step { write, dir, next } => {
                    format!(
                        "{write}{}{}",
                        if dir == Dir::Left { 'L' } else { 'R' },
                        (b'A' + next) as char
                    )
                }
                Action::Halt => "halt".into(),
            };
            println!("  {}  --{act}-->  {}", name(t.src), name(t.dst));
        }
    }
    Ok(())
}
