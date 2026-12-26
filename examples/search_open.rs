//! Run the side-automaton search over a list of open machines.
//!
//! ```bash
//! cargo run --release --example search_open -- \
//!     decidability/data/4x2_open_span8.tsv --search 10 --windows 12 \
//!     --max-span 8 --max-steps 200000 \
//!     --out decidability/data/4x2_open_span8_search.tsv
//! ```
//!
//! The input is tab-separated with a header: the machine in the column named
//! `machine` and a start configuration in `example_start`.
//!
//! First the example start. It is tried with [`utmost::search::search`] up to
//! the bound and then, failing that, with the least closed set grown from it
//! at windows up to `--windows`. A row says `certified` only for a certificate
//! that passes its check and contains the start; its sizes are given as found
//! and after [`utmost::search::minimize`]. `no_side_up_to` is the largest
//! number of states at which no side automaton certifies the start, and
//! `set_aside` counts automata that do but were passed over because the
//! derived side needs more than `--max-derived` states.
//!
//! Then, with `--max-span`, every start configuration of the machine up to
//! that span, enumerated as `utmost survey` does. A run that reaches the step
//! cap outside the certificates found so far is certified the same way, from
//! its start and then from where it has got to, and the certificate is kept
//! for the runs after it. The row ends with how many runs there were, how
//! many ended in a certificate, how many certificates that took, and how many
//! runs are left.

use std::env;
use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use utmost::enumerate::Table;
use utmost::regular::Mitm;
use utmost::search::{minimize, search, Limits};
use utmost::survey::{halt_reachable_states, Start, Surveyor, Verdict, MAX_SPAN};
use utmost::Machine;

struct Options {
    limits: Limits,
    windows: usize,
    max_span: usize,
    max_steps: u32,
}

/// A checked certificate containing the configuration and how it was found,
/// then the search's own account: the largest bound with no side automaton,
/// the partial automata visited, and the automata set aside because their
/// derived side passed the state cap.
fn certify(
    table: &Table,
    state: usize,
    cells: &[u8],
    head: usize,
    opt: &Options,
) -> (Option<(String, Mitm)>, [u64; 3]) {
    let report = search(table, state, cells, head, &opt.limits);
    let found = match report.found {
        Some(f) => Some((
            format!(
                "search {} {}",
                if f.left { "left" } else { "right" },
                f.bound
            ),
            f.cert,
        )),
        None => (1..=opt.windows).find_map(|w| {
            Some((
                format!("closure window {w}"),
                Mitm::local_closure(table, state, cells, head, w)?,
            ))
        }),
    };
    if let Some((_, c)) = &found {
        assert!(c.check(table), "certificate fails its check");
        assert!(
            c.contains(state, cells, head),
            "certificate misses its configuration"
        );
    }
    (
        found,
        [report.exhausted as u64, report.nodes, report.set_aside],
    )
}

#[derive(Default)]
struct Sweep {
    runs: u64,
    closed: u64,
    unresolved: u64,
    by_search: u32,
    by_closure: u32,
    first_unresolved: Option<Start>,
}

/// Classify every start configuration of span `1..=opt.max_span`.
fn sweep(table: &Table, surveyor: &mut Surveyor, opt: &Options) -> Sweep {
    let n = table.n as usize;
    let can_halt = halt_reachable_states(table);
    let mut out = Sweep::default();
    let mut closed: Vec<Mitm> = Vec::new();
    let mut cells = [0u8; MAX_SPAN];
    for span in 1..=opt.max_span {
        for code in 0..(n as u64).pow(span as u32) {
            let mut c = code;
            for cell in cells.iter_mut().take(span) {
                *cell = (c % n as u64) as u8;
                c /= n as u64;
            }
            for head in 0..span {
                let left_ok = head == 0 || cells[0] != 0;
                let right_ok = head == span - 1 || cells[span - 1] != 0;
                if !(left_ok && right_ok) {
                    continue;
                }
                for state in 0..table.m {
                    out.runs += 1;
                    if can_halt & (1 << state) == 0 {
                        continue;
                    }
                    let mut verdict =
                        surveyor.classify_with(table, &closed, state, &cells[..span], head);
                    if verdict == Verdict::Unresolved {
                        let reached = surveyor.reached().clone();
                        // From the start first: its tape is short, and a set
                        // that holds the start holds the rest of the run.
                        let (mut found, _) =
                            certify(table, state as usize, &cells[..span], head, opt);
                        if found.is_none() {
                            found =
                                certify(table, reached.state, &reached.cells, reached.head, opt).0;
                        }
                        if let Some((method, c)) = found {
                            if method.starts_with("search") {
                                out.by_search += 1;
                            } else {
                                out.by_closure += 1;
                            }
                            let small = minimize(&c);
                            assert!(small.check(table), "minimized certificate fails its check");
                            closed.push(small);
                            verdict = Verdict::ClosedSet;
                        }
                    }
                    match verdict {
                        Verdict::ClosedSet => out.closed += 1,
                        Verdict::Unresolved => {
                            out.unresolved += 1;
                            out.first_unresolved.get_or_insert(Start {
                                state,
                                head: head as u8,
                                span: span as u8,
                                cells,
                            });
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    out
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let usage =
        "usage: search_open <FILE> [--search K] [--max-nodes N] [--max-derived K] [--windows W]
                   [--max-span L] [--max-steps S] [--threads T] [--out FILE]";
    let Some(path) = args.first() else {
        eprintln!("{usage}");
        std::process::exit(1);
    };
    let mut opt = Options {
        limits: Limits::new(10),
        windows: 0,
        max_span: 0,
        max_steps: 200_000,
    };
    let mut threads = thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(1);
    let mut out_path: Option<String> = None;
    let mut i = 1;
    while i + 1 < args.len() {
        let val = &args[i + 1];
        match args[i].as_str() {
            "--search" => opt.limits.max_states = val.parse().expect("--search"),
            "--max-nodes" => opt.limits.max_nodes = val.parse().expect("--max-nodes"),
            "--max-derived" => opt.limits.max_derived = val.parse().expect("--max-derived"),
            "--windows" => opt.windows = val.parse().expect("--windows"),
            "--max-span" => opt.max_span = val.parse().expect("--max-span"),
            "--max-steps" => opt.max_steps = val.parse().expect("--max-steps"),
            "--threads" => threads = val.parse().expect("--threads"),
            "--out" => out_path = Some(val.clone()),
            flag => {
                eprintln!("unknown flag '{flag}'\n{usage}");
                std::process::exit(1);
            }
        }
        i += 2;
    }
    assert!(opt.max_span <= MAX_SPAN, "--max-span is at most {MAX_SPAN}");

    let text = fs::read_to_string(path).expect("read input");
    let mut lines = text.lines();
    let header: Vec<&str> = lines.next().expect("header").split('\t').collect();
    let col = |name: &str| {
        header
            .iter()
            .position(|h| *h == name)
            .unwrap_or_else(|| panic!("no column {name}"))
    };
    let (c_machine, c_start) = (col("machine"), col("example_start"));
    let jobs: Vec<(String, String)> = lines
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split('\t').collect();
            (f[c_machine].to_string(), f[c_start].to_string())
        })
        .collect();

    let rows: Mutex<Vec<(usize, bool, u64, String)>> = Mutex::new(Vec::new());
    let cursor = AtomicUsize::new(0);
    let began = Instant::now();
    thread::scope(|scope| {
        for _ in 0..threads.max(1) {
            scope.spawn(|| loop {
                let i = cursor.fetch_add(1, Ordering::Relaxed);
                let Some((spec, start)) = jobs.get(i) else { break };
                let machine = Machine::parse_standard(spec).expect("machine");
                let table = Table::from_machine(&machine).expect("table");
                let st = Start::parse(start).expect("start");
                let cells = &st.cells[..st.span as usize];
                let t0 = Instant::now();
                let (found, [exhausted, nodes, set_aside]) =
                    certify(&table, st.state as usize, cells, st.head as usize, &opt);
                let secs = t0.elapsed().as_secs_f64();
                let mut row = match &found {
                    Some((method, c)) => {
                        let small = minimize(c);
                        assert!(small.check(&table) && small.contains(st.state as usize, cells, st.head as usize));
                        format!(
                            "{spec}\t{start}\tcertified\t{method}\t{exhausted}\t{set_aside}\t{nodes}\t{secs:.3}\t{}\t{}\t{}\t{}\t{}\t{}",
                            c.kl,
                            c.kr,
                            c.marked(),
                            small.kl,
                            small.kr,
                            small.marked(),
                        )
                    }
                    None => format!("{spec}\t{start}\topen\t\t{exhausted}\t{set_aside}\t{nodes}\t{secs:.3}\t\t\t\t\t\t"),
                };
                let mut unresolved = 0;
                if opt.max_span > 0 {
                    let mut surveyor = Surveyor::new(table.n, opt.max_steps);
                    let t0 = Instant::now();
                    let s = sweep(&table, &mut surveyor, &opt);
                    unresolved = s.unresolved;
                    row.push_str(&format!(
                        "\t{}\t{}\t{}\t{}\t{}\t{}\t{:.3}",
                        s.runs,
                        s.closed,
                        s.by_search,
                        s.by_closure,
                        s.unresolved,
                        s.first_unresolved.map(|s| s.format()).unwrap_or_default(),
                        t0.elapsed().as_secs_f64()
                    ));
                }
                eprintln!("{row}");
                rows.lock().unwrap().push((i, found.is_some(), unresolved, row));
            });
        }
    });
    let mut rows = rows.into_inner().unwrap();
    rows.sort();
    let certified = rows.iter().filter(|r| r.1).count();
    let mut out = String::from(
        "machine\texample_start\tstatus\tmethod\tno_side_up_to\tset_aside\tsearch_nodes\tseconds\tleft_states\tright_states\tmarked\tmin_left_states\tmin_right_states\tmin_marked",
    );
    if opt.max_span > 0 {
        out.push_str(&format!(
            "\truns_span{0}\truns_in_closed_sets\tcertificates_by_search\tcertificates_by_closure\tunresolved_span{0}\tfirst_unresolved\tsweep_seconds",
            opt.max_span
        ));
    }
    out.push('\n');
    for (_, _, _, r) in &rows {
        out.push_str(r);
        out.push('\n');
    }
    match out_path {
        Some(p) => fs::write(&p, &out).expect("write output"),
        None => print!("{out}"),
    }
    eprintln!(
        "example starts: certified {certified} of {} (search bound {}, {} partial automata per size and side, windows up to {})",
        rows.len(),
        opt.limits.max_states,
        opt.limits.max_nodes,
        opt.windows
    );
    if opt.max_span > 0 {
        let open = rows.iter().filter(|r| r.2 > 0).count();
        let runs: u64 = rows.iter().map(|r| r.2).sum();
        eprintln!(
            "span {} at {} steps: {open} machines with an unresolved run, {runs} unresolved runs",
            opt.max_span, opt.max_steps
        );
    }
    eprintln!("{:.1} s", began.elapsed().as_secs_f64());
}
