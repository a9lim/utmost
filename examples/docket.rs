//! Probe one machine's closed set and rank by hand.
//!
//! ```bash
//! cargo run --release --example docket -- <SPEC> [--list] [--cand NAME]
//!     [--left TABLE] [--right TABLE] [--lwin K] [--rwin K] [--regrow]
//!     [--shapes D:B,...] [--conflicts N] [--quiet]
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
//! over the refined sides. The rank search runs over the result, and what it
//! leaves is printed transition by transition.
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
            let v: u32 = c.trim().parse().map_err(|_| format!("bad successor '{c}'"))?;
            if v as usize >= rows.len() {
                return Err(format!("successor {v} out of range"));
            }
            d.push(v);
        }
    }
    Ok(Side { k: rows.len(), d })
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
    (Side { k: pairs.len(), d: out }, pairs.iter().map(|p| p.0).collect())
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
    rep.into_iter().map(|r| r.unwrap_or_else(|| "?".into())).collect()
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
    let mut split = Effort { rounds: 6, experiments: 3, max_states: MAX_DERIVED_STATES, max_span: 6, max_steps: 100_000 };
    let mut effort = rank::Effort::default();
    let (mut list, mut regrow, mut quiet) = (false, false, false);
    let mut growth = 0usize;
    let (mut cand, mut left, mut right): (Option<String>, Option<Side>, Option<Side>) = (None, None, None);
    let (mut lwin, mut rwin) = (0usize, 0usize);
    let (mut lprod, mut rprod): (Vec<Side>, Vec<Side>) = (Vec::new(), Vec::new());
    let mut i = 1;
    while i < args.len() {
        let flag = args[i].as_str();
        i += 1;
        match flag {
            "--list" => list = true,
            "--regrow" => regrow = true,
            "--quiet" => quiet = true,
            _ => {
                let val = args.get(i).ok_or_else(|| format!("{flag} requires a value"))?;
                let bad = || format!("invalid value '{val}' for {flag}");
                match flag {
                    "--cand" => cand = Some(val.clone()),
                    "--left" => left = Some(parse_side(val, n)?),
                    "--right" => right = Some(parse_side(val, n)?),
                    "--lprod" => lprod.push(parse_side(val, n)?),
                    "--rprod" => rprod.push(parse_side(val, n)?),
                    "--growth" => growth = val.parse().map_err(|_| bad())?,
                    "--lwin" => lwin = val.parse().map_err(|_| bad())?,
                    "--rwin" => rwin = val.parse().map_err(|_| bad())?,
                    "--max-span" => split.max_span = val.parse().map_err(|_| bad())?,
                    "--max-steps" => split.max_steps = val.parse().map_err(|_| bad())?,
                    "--conflicts" => effort.total_conflicts = val.parse().map_err(|_| bad())?,
                    "--first" => effort.first_conflicts = val.parse().map_err(|_| bad())?,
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
    let mut surveyor = Surveyor::new(table.n, split.max_steps).with_max_states(40);
    let (source, mut cert) = match (left, right) {
        (Some(l), Some(r)) => {
            let mut c = Mitm::over(m, n, l, r);
            c.mark_greatest_closed(&table);
            ("given sides".to_string(), c)
        }
        (Some(l), None) => ("given left".to_string(), Mitm::from_left(&table, &l, split.max_states).ok_or("derived side too large")?),
        (None, Some(r)) => ("given right".to_string(), Mitm::from_right(&table, &r, split.max_states).ok_or("derived side too large")?),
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
                Some(name) => cands.into_iter().find(|(s, _)| *s == name).ok_or("no such candidate")?,
                None => cands
                    .into_iter()
                    .find(|(_, c)| decide::settles(&table, c, split.max_span, split.max_steps))
                    .ok_or("no candidate settles")?,
            }
        }
    };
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
        split.max_span, audit.marked, audit.halted, audit.max_halt, audit.absorbed, audit.max_absorb, audit.unresolved
    );
    if growth > 0 {
        // Slowest halt and longest run into the set, by exact span.
        let mut prev = decide::Audit::default();
        for span in 1..=growth {
            let a = decide::audit(&table, &cert, span, split.max_steps);
            println!(
                "  span<={span}: configs={} slowest halt={} longest absorb={} unresolved={}",
                a.configs - prev.configs, a.max_halt, a.max_absorb, a.unresolved
            );
            prev = a;
        }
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
        format!("L{a}<{}> {}{s} R{b}<{}>", lrep[a], (b'A' + q as u8) as char, rrep[b].chars().rev().collect::<String>())
    };
    if !quiet {
        println!("left automaton (state: successors on 0..; shortest word, far end first):");
        for a in 0..cert.kl {
            println!("  L{a}: {:?}  <{}>", &cert.dl[a * n..(a + 1) * n], lrep[a]);
        }
        println!("right automaton (shortest word shown head-side first):");
        for b in 0..cert.kr {
            println!("  R{b}: {:?}  <{}>", &cert.dr[b * n..(b + 1) * n], rrep[b].chars().rev().collect::<String>());
        }
        println!("marked classes:");
        for (c, &on) in cert.nonhalt.iter().enumerate() {
            if on {
                println!("  {}", name(c as u32));
            }
        }
    }
    let found = rank::search(&cert, &table, &effort);
    let mut live: Vec<Transition> = rank::transitions(&cert, &table);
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
        if found.complete() { "RANK FOUND" } else { "NO RANK" },
        found.levels.len(),
        live.len(),
        found.conflicts
    );
    if !found.complete() && !quiet {
        println!("transitions left:");
        for t in &live {
            let c = t.src as usize;
            let (q, s) = ((c / cert.kr / n) % m, (c / cert.kr) % n);
            let act = match Table::decode(table.m, table.cells[q * n + s]) {
                Action::Step { write, dir, next } => {
                    format!("{write}{}{}", if dir == Dir::Left { 'L' } else { 'R' }, (b'A' + next) as char)
                }
                Action::Halt => "halt".into(),
            };
            println!("  {}  --{act}-->  {}", name(t.src), name(t.dst));
        }
    }
    Ok(())
}
