use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::process;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use utmost::decide::{find_split, trace_split, Audit, Effort};
use utmost::enumerate::{Enumerator, Table};
use utmost::regular::{Mitm, Side};
use utmost::survey::{MachineStats, Start, Surveyor, MAX_DERIVED_STATES, MAX_SPAN, MAX_STATES};
use utmost::{emit, machine, reference, search, tm, Machine, Outcome};

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return;
    }

    let res = match args[0].as_str() {
        "parse" => cmd_parse(&args[1..]),
        "run" => cmd_run(&args[1..], false),
        "diff" => cmd_run(&args[1..], true),
        "lean" => cmd_lean(&args[1..]),
        "enum" => cmd_enum(&args[1..]),
        "survey" => cmd_survey(&args[1..]),
        "closed" => cmd_closed(&args[1..]),
        "decide" => cmd_decide(&args[1..]),
        "rank" => utmost::rank_cmd::run(&args[1..]),
        "macro" => utmost::macrorule::run_cli(&args[1..]),
        "macro-graph" => utmost::macrograph::run_cli(&args[1..]),
        "srs" => utmost::srs::run_cmd(&args[1..]),
        "ltg" => utmost::ltg::run_cmd(&args[1..]),
        "utm" => utmost::universal::cli::run(&args[1..]),
        "table" => {
            print_table();
            Ok(())
        }
        other => Err(format!("unknown subcommand '{other}'")),
    };

    if let Err(err) = res {
        eprintln!("error: {err}");
        process::exit(1);
    }
}

fn print_usage() {
    println!(
        "\
utmost — small Turing machine frontier helper

USAGE:
  utmost parse <SPEC>
  utmost run   <SPEC> [--tape <SYMBOLS>] [--state <A..Y>] [--max-steps <N>]
  utmost diff  <SPEC> [--tape <SYMBOLS>] [--state <A..Y>] [--max-steps <N>]
  utmost lean  <SPEC> [--name <IDENT>]
  utmost enum  <M> <N> [--list] [--threads <T>]
  utmost survey <M> <N> [--max-span <L>] [--max-steps <S>] [--sample <K>]
                        [--windows <W>] [--experiments <E>] [--max-states <K>]
                        [--from <FILE>]
                        [--threads <T>] [--top <N>] [--out <FILE>]
  utmost decide <SPEC> | <M> <N> [--max-span <L>] [--max-steps <S>] [--experiments <E>]
                        [--from <FILE>] [--threads <T>] [--out <FILE>]
  utmost rank   <SPEC> | <M> <N> [--lean <IDENT>] [--sample <K>] [--threads <T>] [--out <FILE>]
                        [--lean-root <DIR>] [--file-chunks <J>]
  utmost closed <SPEC> [--start <CONFIG>] [--windows <W>] [--side left|right]
                       [--experiments <E> | --depth <D> | --search <K>]
                       [--minimize] [--lean <IDENT>]
  utmost macro  <SPEC> --from <CFG> [--stop <ANCHOR>]... [--split-tails] [--lean <NAME>]
  utmost table"
    );
}

fn cmd_parse(args: &[String]) -> Result<(), String> {
    let spec = args
        .first()
        .ok_or_else(|| "usage: utmost parse <SPEC>".to_string())?;
    let m = Machine::parse_standard(spec).map_err(|e| e.to_string())?;
    println!(
        "states={} symbols={} active_instructions={} has_halt={}",
        m.states,
        m.symbols,
        m.active_instruction_count(),
        m.has_halt_transition()
    );
    println!("canonical={}", m.format_standard());
    Ok(())
}

fn cmd_run(args: &[String], check_diff: bool) -> Result<(), String> {
    let spec = args.first().ok_or_else(|| {
        "usage: utmost run <SPEC> [--tape S] [--state A] [--max-steps N]".to_string()
    })?;
    let m = Machine::parse_standard(spec).map_err(|e| e.to_string())?;

    let mut tape_str = String::new();
    let mut start_state: u8 = 0;
    let mut max_steps: u64 = 1_000_000;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--tape" => {
                i += 1;
                tape_str = args
                    .get(i)
                    .ok_or_else(|| "--tape requires a value".to_string())?
                    .clone();
            }
            "--state" => {
                i += 1;
                let s = args
                    .get(i)
                    .ok_or_else(|| "--state requires a value".to_string())?;
                if s.len() != 1 {
                    return Err(format!("invalid start state '{s}' for {} states", m.states));
                }
                let b = s.as_bytes()[0];
                if !(b'A'..=b'Y').contains(&b) || (b - b'A') >= m.states {
                    return Err(format!("invalid start state '{s}' for {} states", m.states));
                }
                start_state = b - b'A';
            }
            "--max-steps" => {
                i += 1;
                let s = args
                    .get(i)
                    .ok_or_else(|| "--max-steps requires a value".to_string())?;
                max_steps = s
                    .parse()
                    .map_err(|_| format!("invalid --max-steps '{s}'"))?;
            }
            flag => return Err(format!("unknown flag '{flag}'")),
        }
        i += 1;
    }

    let input = tm::parse_tape(&tape_str, m.symbols).map_err(|e| e.to_string())?;
    let fast = machine::run(&m, start_state, &input, max_steps);
    if check_diff {
        let spec_res = reference::run(&m, start_state, &input, max_steps);
        if fast != spec_res {
            return Err(format!(
                "DIFFERENTIAL MISMATCH!\n  fast={fast:?}\n  reference={spec_res:?}"
            ));
        }
    }

    match fast.outcome {
        Outcome::Halt { steps } => println!(
            "HALT steps={steps} final_pos={} span=[{}, {}] nonzero={}",
            fast.final_pos,
            fast.min_pos,
            fast.max_pos,
            fast.nonzero_cells.len()
        ),
        Outcome::Timeout { steps, state } => println!(
            "TIMEOUT steps={steps} state={} pos={} span=[{}, {}] nonzero={}",
            (b'A' + state) as char,
            fast.final_pos,
            fast.min_pos,
            fast.max_pos,
            fast.nonzero_cells.len()
        ),
    }
    if check_diff {
        println!("differential=OK");
    }
    Ok(())
}

fn cmd_lean(args: &[String]) -> Result<(), String> {
    let spec = args
        .first()
        .ok_or_else(|| "usage: utmost lean <SPEC> [--name IDENT]".to_string())?;
    let m = Machine::parse_standard(spec).map_err(|e| e.to_string())?;

    let mut name = "machine".to_string();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--name" => {
                i += 1;
                name = args
                    .get(i)
                    .ok_or_else(|| "--name requires a value".to_string())?
                    .clone();
            }
            flag => return Err(format!("unknown flag '{flag}'")),
        }
        i += 1;
    }

    print!("{}", emit::emit_lean(&m, &name));
    Ok(())
}

/// The states and the symbols of the frontier table: the square `[2, 14]²`.
const FRONTIER_RANGE: std::ops::RangeInclusive<u8> = 2..=14;

/// The mark of the cell `(m, n)` in the frontier table of `README.md`, which
/// explains each mark and names the machines. A test holds the two together.
///
/// A letter gives the cell's status and a suffix where it came from: `★` settled
/// first here, `✓` settled elsewhere since Neary and Woods's frontier of 2009 and
/// kernel-checked here, `?` claimed and not yet verified. A cell that has not moved
/// since 2009, or is settled only by monotonicity, takes the bare letter.
fn frontier_mark(m: u8, n: u8) -> &'static str {
    // Decidable, kernel-checked in `lean/`: settled first here, and settled by 2009
    // (Pavlotskaya's `(2, 2)` and `(3, 2)`).
    const DECIDED_FIRST: &[(u8, u8)] = &[(2, 3)];
    const DECIDED_BY_2009: &[(u8, u8)] = &[(2, 2), (3, 2)];
    // Standard universal, kernel-checked in `lean/`: found here, found elsewhere since
    // 2009, and found by 2009 (Kudlek and Rogozhin's `(3, 9)`, Neary and Woods's
    // `(5, 5)`). `(13, 2)`, `(12, 2)`, `(11, 2)`, `(5, 4)`, `(7, 3)` and `(3, 7)` use Mathlib
    // and the upstream stack simulation in `lean-upstream/`.
    const UTM_FIRST: &[(u8, u8)] = &[(3, 7), (3, 8), (5, 4), (7, 3), (8, 3), (11, 2), (12, 2)];
    const UTM_SINCE_2009: &[(u8, u8)] = &[(2, 13), (2, 14), (4, 5), (13, 2), (14, 2)];
    const UTM_BY_2009: &[(u8, u8)] = &[(3, 9), (5, 5)];
    // Claims not yet verified here: none at present.
    const CLAIMED_DECIDABLE: &[(u8, u8)] = &[];
    const CLAIMED_UTM: &[(u8, u8)] = &[];
    // Halting exact `3x+1` machines, kernel-checked in `lean/Decidability/Collatz/`.
    const COLLATZ_HALT: &[(u8, u8)] = &[(2, 7), (3, 4), (4, 3), (7, 2)];
    // Collatz-like machines on general inputs (Michel).
    const COLLATZ_LIKE: &[(u8, u8)] = &[(2, 4), (3, 3), (5, 2)];

    let at = |list: &[(u8, u8)]| list.contains(&(m, n));
    let above = |list: &[(u8, u8)]| list.iter().any(|&(a, b)| m >= a && n >= b);
    let below = |list: &[(u8, u8)]| list.iter().any(|&(a, b)| m <= a && n <= b);

    if at(DECIDED_FIRST) {
        "D★"
    } else if below(DECIDED_FIRST) || below(DECIDED_BY_2009) {
        "D"
    } else if at(UTM_FIRST) {
        "U★"
    } else if at(UTM_SINCE_2009) {
        "U✓"
    } else if above(UTM_FIRST) || above(UTM_SINCE_2009) || above(UTM_BY_2009) {
        "U"
    } else if at(CLAIMED_DECIDABLE) {
        "D?"
    } else if at(CLAIMED_UTM) {
        "U?"
    } else if at(COLLATZ_HALT) {
        "C✓"
    } else if above(COLLATZ_HALT) {
        "C"
    } else if above(COLLATZ_LIKE) {
        "c"
    } else {
        "?"
    }
}

fn print_table() {
    print!("m\\n");
    for n in FRONTIER_RANGE {
        print!(" {n:>2}");
    }
    println!();
    for m in FRONTIER_RANGE {
        print!("{m:>3}");
        for n in FRONTIER_RANGE {
            print!(" {:>2}", frontier_mark(m, n));
        }
        println!();
    }
    println!(
        "
D   decidable                            U   standard universal
C   open, holds a halting 3x+1 machine   c   open, holds a Collatz-like machine
?   open, no Collatz-like machine known

★   first here, kernel-checked in lean/
✓   from elsewhere since 2009, kernel-checked here
?   claimed, not yet verified (D?, U?)

A bare D, U or C has not moved since 2009 or follows by monotonicity. Of the
cells settled by 2009, (2, 2), (3, 2), (3, 9) and (5, 5) are kernel-checked too.
The c cells are Michel's machines. Every class outside the square is settled.
README.md names the machines and the sources."
    );
}

fn parse_class(args: &[String], usage: &str) -> Result<(u8, u8), String> {
    let m: u8 = args
        .first()
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| usage.to_string())?;
    let n: u8 = args
        .get(1)
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| usage.to_string())?;
    if m == 0 || n == 0 || (m as usize) * (n as usize) > utmost::enumerate::MAX_CELLS {
        return Err(format!(
            "class ({m}, {n}) is outside the enumerator's range"
        ));
    }
    Ok((m, n))
}

fn default_threads() -> usize {
    thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(1)
}

/// Visit every orbit representative of the class on `threads` workers, each
/// with its own state from `init`; returns the workers' final states.
fn par_canonical<S: Send>(
    en: &Enumerator,
    threads: usize,
    init: impl Fn() -> S + Sync,
    visit: impl Fn(&mut S, &Table) + Sync,
) -> Vec<S> {
    let prefixes = en.prefixes(3);
    let cursor = AtomicUsize::new(0);
    thread::scope(|scope| {
        let handles: Vec<_> = (0..threads.max(1))
            .map(|_| {
                scope.spawn(|| {
                    let mut state = init();
                    loop {
                        let i = cursor.fetch_add(1, Ordering::Relaxed);
                        if i >= prefixes.len() {
                            break;
                        }
                        en.for_each(&prefixes[i], &mut |t: &Table| visit(&mut state, t));
                    }
                    state
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

fn cmd_enum(args: &[String]) -> Result<(), String> {
    let (m, n) = parse_class(args, "usage: utmost enum <M> <N> [--list] [--threads T]")?;
    let mut list = false;
    let mut threads = default_threads();
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--list" => list = true,
            "--threads" => {
                i += 1;
                threads = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| "--threads requires a number".to_string())?;
            }
            flag => return Err(format!("unknown flag '{flag}'")),
        }
        i += 1;
    }
    let en = Enumerator::new(m, n);
    let cells = m as usize * n as usize;
    if list {
        let rows = par_canonical(&en, threads, Vec::new, |rows: &mut Vec<String>, t| {
            if t.halt_count() > 0 {
                rows.push(t.to_machine().format_standard());
            }
        });
        let mut all: Vec<String> = rows.into_iter().flatten().collect();
        all.sort();
        let stdout = std::io::stdout();
        let mut out = BufWriter::new(stdout.lock());
        for row in all {
            writeln!(out, "{row}").map_err(|e| e.to_string())?;
        }
        return Ok(());
    }
    let counts = par_canonical(
        &en,
        threads,
        || vec![0u64; cells + 1],
        |by_halts: &mut Vec<u64>, t| by_halts[t.halt_count()] += 1,
    );
    let mut by_halts = vec![0u64; cells + 1];
    for c in counts {
        for (k, v) in c.into_iter().enumerate() {
            by_halts[k] += v;
        }
    }
    let total: u64 = by_halts.iter().sum();
    println!("class=({m}, {n}) group_order={}", en.group_order());
    println!("orbits={total}");
    println!("orbits_with_halt={}", total - by_halts[0]);
    for (k, v) in by_halts.iter().enumerate() {
        println!("  halt_transitions={k} orbits={v}");
    }
    Ok(())
}

struct SurveyRow {
    table: Table,
    stats: MachineStats,
}

struct SurveyWorker {
    surveyor: Surveyor,
    machines: u64,
    configs: u64,
    halted: u64,
    no_halt_reachable: u64,
    cycles: u64,
    translated: u64,
    closed: u64,
    unresolved: u64,
    fully_resolved: u64,
    /// Machines with an unresolved start configuration.
    open: Vec<SurveyRow>,
    /// Fully resolved machines with the longest halting runs.
    slow: Vec<SurveyRow>,
}

impl SurveyWorker {
    fn absorb(&mut self, t: &Table, stats: MachineStats, top: usize) {
        self.machines += 1;
        self.configs += stats.configs;
        self.halted += stats.halted;
        self.no_halt_reachable += stats.no_halt_reachable;
        self.cycles += stats.cycles;
        self.translated += stats.translated;
        self.closed += stats.closed;
        self.unresolved += stats.unresolved;
        if stats.unresolved == 0 {
            self.fully_resolved += 1;
            self.slow.push(SurveyRow { table: *t, stats });
            if self.slow.len() > 4 * top.max(1) {
                self.slow
                    .sort_by_key(|r| std::cmp::Reverse(r.stats.max_halt));
                self.slow.truncate(top.max(1));
            }
        } else {
            self.open.push(SurveyRow { table: *t, stats });
        }
    }
}

/// Machines named in the first tab-separated column of `path`, one per line;
/// a header line starting with `machine` is skipped.
fn read_machine_list(path: &str, m: u8, n: u8) -> Result<Vec<Table>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut out = Vec::new();
    for line in text.lines() {
        let spec = line.split('\t').next().unwrap_or("").trim();
        if spec.is_empty() || spec == "machine" {
            continue;
        }
        let machine = Machine::parse_standard(spec).map_err(|e| format!("{path}: {spec}: {e}"))?;
        if (machine.states, machine.symbols) != (m, n) {
            return Err(format!("{path}: {spec} is not a ({m}, {n}) machine"));
        }
        out.push(Table::from_machine(&machine).ok_or_else(|| format!("{spec}: too large"))?);
    }
    Ok(out)
}

/// Default longest experiments for learned side automata.
const DEFAULT_EXPERIMENTS: usize = 2;

/// Largest window whose automaton has at most 32 states per side.
fn default_windows(n: u8) -> usize {
    let mut w = 0;
    while (n as usize).pow(w as u32 + 1) <= 32 {
        w += 1;
    }
    w
}

fn sample_hash(t: &Table) -> u64 {
    let idx = t.index();
    let mut z = (idx as u64) ^ ((idx >> 64) as u64).rotate_left(29);
    z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn span_list(v: &[u32; MAX_SPAN + 1], max_span: usize) -> String {
    v[1..=max_span]
        .iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn cmd_survey(args: &[String]) -> Result<(), String> {
    let usage = "usage: utmost survey <M> <N> [--max-span L] [--max-steps S] [--sample K] [--threads T] [--top N] [--out FILE]";
    let (m, n) = parse_class(args, usage)?;
    let mut max_span = 5usize;
    let mut max_steps = 1000u32;
    let mut sample = 1u64;
    let mut threads = default_threads();
    let mut top = 15usize;
    let mut out_path: Option<String> = None;
    let mut from_path: Option<String> = None;
    let mut experiments = DEFAULT_EXPERIMENTS;
    let mut windows = default_windows(n);
    let mut max_states = MAX_STATES;
    let mut i = 2;
    while i < args.len() {
        let flag = args[i].as_str();
        i += 1;
        let val = args
            .get(i)
            .ok_or_else(|| format!("{flag} requires a value"))?;
        let bad = || format!("invalid value '{val}' for {flag}");
        match flag {
            "--max-span" => max_span = val.parse().map_err(|_| bad())?,
            "--max-steps" => max_steps = val.parse().map_err(|_| bad())?,
            "--sample" => sample = val.parse().map_err(|_| bad())?,
            "--threads" => threads = val.parse().map_err(|_| bad())?,
            "--top" => top = val.parse().map_err(|_| bad())?,
            "--out" => out_path = Some(val.clone()),
            "--from" => from_path = Some(val.clone()),
            "--max-states" => max_states = val.parse().map_err(|_| bad())?,
            "--windows" => windows = val.parse().map_err(|_| bad())?,
            "--experiments" => experiments = val.parse().map_err(|_| bad())?,
            _ => return Err(format!("unknown flag '{flag}'")),
        }
        i += 1;
    }
    if max_span == 0 || max_span > MAX_SPAN || sample == 0 {
        return Err(usage.to_string());
    }

    let en = Enumerator::new(m, n);
    let new_worker = || SurveyWorker {
        surveyor: Surveyor::new(n, max_steps)
            .with_windows(windows)
            .with_experiments(experiments)
            .with_max_states(max_states),
        machines: 0,
        configs: 0,
        halted: 0,
        no_halt_reachable: 0,
        cycles: 0,
        translated: 0,
        closed: 0,
        unresolved: 0,
        fully_resolved: 0,
        open: Vec::new(),
        slow: Vec::new(),
    };
    let workers = match &from_path {
        None => par_canonical(&en, threads, new_worker, |w: &mut SurveyWorker, t| {
            if t.halt_count() == 0 || (sample > 1 && !sample_hash(t).is_multiple_of(sample)) {
                return;
            }
            let stats = w.surveyor.survey(t, max_span);
            w.absorb(t, stats, top);
        }),
        Some(path) => {
            let tables = read_machine_list(path, m, n)?;
            let cursor = AtomicUsize::new(0);
            thread::scope(|scope| {
                let handles: Vec<_> = (0..threads.max(1))
                    .map(|_| {
                        scope.spawn(|| {
                            let mut w = new_worker();
                            loop {
                                let i = cursor.fetch_add(1, Ordering::Relaxed);
                                if i >= tables.len() {
                                    break;
                                }
                                let stats = w.surveyor.survey(&tables[i], max_span);
                                w.absorb(&tables[i], stats, top);
                            }
                            w
                        })
                    })
                    .collect();
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            })
        }
    };

    let (mut machines, mut configs, mut halted, mut cycles, mut translated, mut unresolved) =
        (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut no_halt_reachable = 0u64;
    let mut closed = 0u64;
    let mut fully_resolved = 0u64;
    let mut open = Vec::new();
    let mut slow = Vec::new();
    for w in workers {
        machines += w.machines;
        configs += w.configs;
        halted += w.halted;
        no_halt_reachable += w.no_halt_reachable;
        cycles += w.cycles;
        translated += w.translated;
        closed += w.closed;
        unresolved += w.unresolved;
        fully_resolved += w.fully_resolved;
        open.extend(w.open);
        slow.extend(w.slow);
    }
    open.sort_by(|a: &SurveyRow, b: &SurveyRow| {
        b.stats
            .unresolved
            .cmp(&a.stats.unresolved)
            .then(a.table.cells.cmp(&b.table.cells))
    });
    slow.sort_by(|a: &SurveyRow, b: &SurveyRow| {
        b.stats
            .max_halt
            .cmp(&a.stats.max_halt)
            .then(a.table.cells.cmp(&b.table.cells))
    });
    slow.truncate(top);

    println!(
        "class=({m}, {n}) max_span={max_span} max_steps={max_steps} sample=1/{sample} windows={windows} experiments={} source={}",
        experiments,
        from_path.as_deref().unwrap_or("all orbits")
    );
    println!("machines={machines} start_configs={configs}");
    println!(
        "runs: halted={halted} no_halt_reachable={no_halt_reachable} cycle={cycles} translated_cycle={translated} closed_set={closed} unresolved={unresolved}"
    );
    println!(
        "machines: fully_resolved={fully_resolved} with_unresolved={}",
        open.len()
    );

    let row_line = |r: &SurveyRow| {
        format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            r.table.to_machine().format_standard(),
            r.table.halt_count(),
            r.stats.configs,
            r.stats.halted,
            r.stats.cycles,
            r.stats.translated,
            r.stats.closed,
            r.stats.unresolved,
            r.stats.max_halt,
            span_list(&r.stats.max_halt_by_span, max_span),
            span_list(&r.stats.unresolved_by_span, max_span),
            r.stats.worst_halt.map(|s| s.format()).unwrap_or_default(),
            r.stats
                .first_unresolved
                .map(|s| s.format())
                .unwrap_or_default(),
        )
    };
    let header = "machine\thalt_transitions\tconfigs\thalted\tcycle\ttranslated\tclosed_set\tunresolved\tmax_halt\tmax_halt_by_span\tunresolved_by_span\tworst_halt\tfirst_unresolved";

    println!("\nslowest fully resolved machines (max halting steps):");
    for r in &slow {
        println!(
            "  {}  max_halt={} by_span=[{}] from {}",
            r.table.to_machine().format_standard(),
            r.stats.max_halt,
            span_list(&r.stats.max_halt_by_span, max_span),
            r.stats.worst_halt.map(|s| s.format()).unwrap_or_default()
        );
    }
    println!("\nmachines with the most unresolved start configurations:");
    for r in open.iter().take(top) {
        println!(
            "  {}  unresolved={}/{} by_span=[{}] max_halt={} e.g. {}",
            r.table.to_machine().format_standard(),
            r.stats.unresolved,
            r.stats.configs,
            span_list(&r.stats.unresolved_by_span, max_span),
            r.stats.max_halt,
            r.stats
                .first_unresolved
                .map(|s| s.format())
                .unwrap_or_default()
        );
    }

    if let Some(path) = out_path {
        let file = File::create(&path).map_err(|e| format!("{path}: {e}"))?;
        let mut out = BufWriter::new(file);
        writeln!(out, "{header}").map_err(|e| e.to_string())?;
        for r in &open {
            writeln!(out, "{}", row_line(r)).map_err(|e| e.to_string())?;
        }
        out.flush().map_err(|e| e.to_string())?;
        println!("\nwrote {} open machines to {path}", open.len());
    }
    Ok(())
}

fn cmd_closed(args: &[String]) -> Result<(), String> {
    let usage = "usage: utmost closed <SPEC> [--start CONFIG] [--windows W]
                     [--side left|right] [--experiments E | --depth D]
                     [--search K] [--max-nodes N] [--minimize]
                     [--max-steps S] [--max-states K] [--lean IDENT]

With only --start: the least closed set grown from CONFIG, at the smallest
window up to W. Otherwise the greatest closed set over one fixed side
automaton, learned with experiments up to length E (default) or remembering
the D cells nearest the head; --start then asks that it contain CONFIG.

With --search: the smallest side automaton of at most K states whose derived
certificate contains CONFIG, on either side or the one --side names, visiting
at most N partial automata per size and side. --minimize rewrites whatever
was found over the smallest side automata that carry the same set.";
    let spec = args.first().ok_or_else(|| usage.to_string())?;
    let machine = Machine::parse_standard(spec).map_err(|e| e.to_string())?;
    let table = Table::from_machine(&machine).ok_or_else(|| "machine too large".to_string())?;
    let (m, n) = (machine.states as usize, machine.symbols as usize);
    let mut experiments: Option<usize> = None;
    let mut depth: Option<usize> = None;
    let mut left: Option<bool> = None;
    let mut max_states = MAX_STATES;
    let mut max_steps = 4000u32;
    let mut start: Option<Start> = None;
    let mut windows = default_windows(machine.symbols);
    let mut lean: Option<String> = None;
    let mut search_bound: Option<usize> = None;
    let mut max_nodes: Option<u64> = None;
    let mut minimize = false;
    let mut i = 1;
    while i < args.len() {
        let flag = args[i].as_str();
        i += 1;
        if flag == "--minimize" {
            minimize = true;
            continue;
        }
        let val = args
            .get(i)
            .ok_or_else(|| format!("{flag} requires a value"))?;
        let bad = || format!("invalid value '{val}' for {flag}");
        match flag {
            "--search" => search_bound = Some(val.parse().map_err(|_| bad())?),
            "--max-nodes" => max_nodes = Some(val.parse().map_err(|_| bad())?),
            "--experiments" => experiments = Some(val.parse().map_err(|_| bad())?),
            "--depth" => depth = Some(val.parse().map_err(|_| bad())?),
            "--side" => {
                left = Some(match val.as_str() {
                    "left" => true,
                    "right" => false,
                    _ => return Err(bad()),
                })
            }
            "--max-steps" => max_steps = val.parse().map_err(|_| bad())?,
            "--max-states" => max_states = val.parse().map_err(|_| bad())?,
            "--start" => start = Some(Start::parse(val).ok_or_else(bad)?),
            "--windows" => windows = val.parse().map_err(|_| bad())?,
            "--lean" => lean = Some(val.clone()),
            _ => return Err(format!("unknown flag '{flag}'")),
        }
        i += 1;
    }
    if let Some(st) = &start {
        if st.state as usize >= m
            || st.cells[..st.span as usize]
                .iter()
                .any(|&c| c as usize >= n)
        {
            return Err("--start names a state or symbol the machine lacks".into());
        }
    }
    let fixed_side = experiments.is_some() || depth.is_some() || left.is_some() || start.is_none();
    let cert = if let Some(bound) = search_bound {
        let st = start
            .as_ref()
            .ok_or_else(|| "--search needs --start".to_string())?;
        let mut limits = search::Limits::new(bound);
        limits.max_derived = MAX_DERIVED_STATES;
        limits.max_nodes = max_nodes.unwrap_or(limits.max_nodes);
        if let Some(left) = left {
            (limits.left, limits.right) = (left, !left);
        }
        let cells = &st.cells[..st.span as usize];
        let report = search::search(&table, st.state as usize, cells, st.head as usize, &limits);
        let found = report.found.ok_or_else(|| {
            format!(
                "no side automaton of up to {bound} states certifies {} ({} partial automata visited; none exists up to {} states; {} set aside for a derived side of more than {MAX_DERIVED_STATES} states)",
                st.format(),
                report.nodes,
                report.exhausted,
                report.set_aside
            )
        })?;
        eprintln!(
            "search: {} automaton, bound {}, {} partial automata visited",
            if found.left { "left" } else { "right" },
            found.bound,
            report.nodes
        );
        found.cert
    } else if fixed_side {
        let left = left.unwrap_or(true);
        let side = match depth {
            Some(depth) => Side::window(n, depth),
            None => Surveyor::new(machine.symbols, max_steps)
                .with_max_states(max_states)
                .learn_side(&table, left, experiments.unwrap_or(DEFAULT_EXPERIMENTS))
                .ok_or_else(|| {
                    "learning gave up: the side needs more states or longer queries".to_string()
                })?,
        };
        let c = if left {
            Mitm::from_left(&table, &side, MAX_DERIVED_STATES)
        } else {
            Mitm::from_right(&table, &side, MAX_DERIVED_STATES)
        }
        .ok_or_else(|| format!("the derived side needs more than {MAX_DERIVED_STATES} states"))?;
        if let Some(st) = &start {
            if !c.contains(
                st.state as usize,
                &st.cells[..st.span as usize],
                st.head as usize,
            ) {
                return Err(format!("the closed set does not contain {}", st.format()));
            }
        }
        c
    } else {
        let st = start.unwrap();
        let cells = &st.cells[..st.span as usize];
        (1..=windows)
            .find_map(|w| {
                Mitm::local_closure(&table, st.state as usize, cells, st.head as usize, w)
            })
            .ok_or_else(|| {
                format!("no closed set up to window {windows}: every one meets a halting class")
            })?
    };
    let cert = if minimize {
        search::minimize(&cert)
    } else {
        cert
    };
    if !cert.check(&table) {
        return Err("internal error: the closed set fails its own check".into());
    }
    match lean {
        None => {
            println!(
                "machine={} side_states={}x{} classes={} marked={}",
                machine.format_standard(),
                cert.kl,
                cert.kr,
                cert.nonhalt.len(),
                cert.marked()
            );
        }
        Some(name) => {
            print!("{}", emit::emit_lean(&machine, &name));
            println!();
            print!("{}", cert.emit_lean(&format!("{name}Closed")));
            println!();
            println!(
                "theorem {name}Closed_check : {name}Closed.check {name} = true := by decide +kernel"
            );
            if let Some(st) = &start {
                let cells = &st.cells[..st.span as usize];
                let head = st.head as usize;
                let fin = |c: &u8| format!("⟨{c}, by omega⟩");
                let left: Vec<String> = cells[..head].iter().rev().map(fin).collect();
                let right: Vec<String> = cells[head + 1..].iter().map(fin).collect();
                println!();
                println!(
                    "/-- `{}` never halts from `{}`. -/",
                    machine.format_standard(),
                    st.format()
                );
                println!("theorem {name}_not_halts :");
                println!("    ¬ Utmost.HaltsFrom {name} ⟨{}, by omega⟩", st.state);
                println!(
                    "      ({{ left := [{}], head := {}, right := [{}] }} : Utmost.Tape {n}) :=",
                    left.join(", "),
                    fin(&cells[head]),
                    right.join(", ")
                );
                println!(
                    "  {name}Closed.not_halts_of_check {name} {name}Closed_check _ _ (by decide +kernel)"
                );
            }
        }
    }
    Ok(())
}

/// One machine's row in `utmost decide` output.
struct DecideRow {
    machine: String,
    /// Side sizes, where the certificate came from, whether the complement
    /// is closed, and the audit; `None` if no certificate settled every start
    /// configuration.
    found: Option<(usize, usize, String, bool, Audit)>,
}

fn cmd_decide(args: &[String]) -> Result<(), String> {
    let usage = "usage: utmost decide <SPEC> | <M> <N> [--from FILE] [--out FILE] [--threads T]
                     [--max-span L] [--max-steps S] [--max-states K] [--rounds R]
                     [--experiments E] [--learn-states K]

Look for a closed regular set of configurations that never halt such that
every start configuration up to span L either halts or enters the set within
S steps. Candidates: sets grown from nothing by deriving each side automaton
from the other in turn (up to R rounds from each side), and sets derived from
a side learned from halting behaviour with experiments of length 1..=E. The
smallest that works is reported. With a class, do so for every machine in it
that has a halting transition.";
    let first = args.first().ok_or_else(|| usage.to_string())?;
    let class = first.parse::<u8>().is_ok();
    let (m, n, tables, mut i) = if class {
        let (m, n) = parse_class(args, usage)?;
        (m, n, None, 2)
    } else {
        let machine = Machine::parse_standard(first).map_err(|e| e.to_string())?;
        let t = Table::from_machine(&machine).ok_or_else(|| "machine too large".to_string())?;
        (machine.states, machine.symbols, Some(vec![t]), 1)
    };
    let mut tables = tables;
    let mut max_span = 6usize;
    let mut max_steps = 4000u32;
    let mut max_states = MAX_DERIVED_STATES;
    let mut experiments = 3usize;
    let mut rounds = 6usize;
    let mut learn_states = 40usize;
    let mut threads = default_threads();
    let mut out_path: Option<String> = None;
    while i < args.len() {
        let flag = args[i].as_str();
        i += 1;
        let val = args
            .get(i)
            .ok_or_else(|| format!("{flag} requires a value"))?;
        let bad = || format!("invalid value '{val}' for {flag}");
        match flag {
            "--max-span" => max_span = val.parse().map_err(|_| bad())?,
            "--max-steps" => max_steps = val.parse().map_err(|_| bad())?,
            "--max-states" => max_states = val.parse().map_err(|_| bad())?,
            "--experiments" => experiments = val.parse().map_err(|_| bad())?,
            "--rounds" => rounds = val.parse().map_err(|_| bad())?,
            "--learn-states" => learn_states = val.parse().map_err(|_| bad())?,
            "--threads" => threads = val.parse().map_err(|_| bad())?,
            "--out" => out_path = Some(val.clone()),
            "--from" => tables = Some(read_machine_list(val, m, n)?),
            _ => return Err(format!("unknown flag '{flag}'")),
        }
        i += 1;
    }
    if max_span == 0 || max_span > MAX_SPAN {
        return Err(format!("--max-span must be 1..={MAX_SPAN}"));
    }
    let effort = Effort {
        rounds,
        experiments,
        max_states,
        max_span,
        max_steps,
    };
    let init = || {
        (
            Surveyor::new(n, max_steps).with_max_states(learn_states),
            Vec::<DecideRow>::new(),
        )
    };
    let visit = |state: &mut (Surveyor, Vec<DecideRow>), t: &Table| {
        if t.halt_count() > 0 {
            let found = find_split(&mut state.0, t, effort).map(|f| {
                assert!(f.cert.check(t), "certificate fails its check");
                (
                    f.cert.kl,
                    f.cert.kr,
                    f.source,
                    f.cert.complement_closed(t),
                    f.audit,
                )
            });
            state.1.push(DecideRow {
                machine: t.to_machine().format_standard(),
                found,
            });
        }
    };
    let mut rows: Vec<DecideRow> = match &tables {
        Some(list) => {
            let cursor = AtomicUsize::new(0);
            thread::scope(|scope| {
                let handles: Vec<_> = (0..threads.max(1).min(list.len().max(1)))
                    .map(|_| {
                        scope.spawn(|| {
                            let mut state = init();
                            loop {
                                let i = cursor.fetch_add(1, Ordering::Relaxed);
                                if i >= list.len() {
                                    break;
                                }
                                visit(&mut state, &list[i]);
                            }
                            state.1
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .flat_map(|h| h.join().unwrap())
                    .collect()
            })
        }
        None => {
            let en = Enumerator::new(m, n);
            par_canonical(&en, threads, init, visit)
                .into_iter()
                .flat_map(|s| s.1)
                .collect()
        }
    };
    rows.sort_by(|a, b| a.machine.cmp(&b.machine));
    let (mut none, mut settled, mut closed, mut all_halt, mut with_absorption) =
        (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut by_source: std::collections::BTreeMap<String, u64> = Default::default();
    let (mut max_kl, mut max_kr, mut max_halt, mut max_absorb, mut max_classes) =
        (0usize, 0usize, 0u32, 0u32, 0usize);
    for row in &rows {
        match &row.found {
            None => none += 1,
            Some((kl, kr, e, cc, a)) => {
                settled += 1;
                closed += *cc as u64;
                all_halt += (a.marked == 0 && a.absorbed == 0) as u64;
                with_absorption += (a.absorbed > 0) as u64;
                *by_source.entry(e.clone()).or_default() += 1;
                max_kl = max_kl.max(*kl);
                max_kr = max_kr.max(*kr);
                max_classes = max_classes.max(kl * kr * m as usize * n as usize);
                max_halt = max_halt.max(a.max_halt);
                max_absorb = max_absorb.max(a.max_absorb);
            }
        }
    }
    println!(
        "class=({m}, {n}) machines={} max_span={max_span} max_steps={max_steps} rounds<={rounds} experiments<={experiments} learn_states={learn_states}",
        rows.len()
    );
    println!("every start configuration halts or enters the set: {settled}");
    println!("  of which nothing marked and every one halts: {all_halt}");
    println!("  of which the complement is closed too: {closed}");
    println!("  of which some run enters the set from outside: {with_absorption}");
    println!("no such set found: {none}");
    let hist: Vec<String> = by_source.iter().map(|(e, c)| format!("{e}:{c}")).collect();
    println!("source of the certificate: {}", hist.join(" "));
    println!("largest sides: left {max_kl}, right {max_kr}; most classes: {max_classes}");
    println!("slowest halt from outside: {max_halt}; longest run into the set: {max_absorb}");
    if !class {
        if let Some(t) = tables.as_ref().and_then(|l| l.first()) {
            if let Some((kl, kr, e, cc, a)) = &rows[0].found {
                println!(
                    "{} side_states={kl}x{kr} source={e} complement_closed={cc} {a:?}",
                    rows[0].machine
                );
            }
            let mut surveyor = Surveyor::new(n, max_steps).with_max_states(learn_states);
            for line in trace_split(&mut surveyor, t, effort) {
                println!("  {line}");
            }
        }
    }
    if let Some(path) = out_path {
        let file = File::create(&path).map_err(|e| format!("{path}: {e}"))?;
        let mut w = BufWriter::new(file);
        let io = |e: std::io::Error| format!("{path}: {e}");
        writeln!(
            w,
            "machine\tfound\tleft_states\tright_states\tsource\tcomplement_closed\tmarked\thalted\tabsorbed\tmax_halt\tmax_absorb"
        )
        .map_err(io)?;
        for row in &rows {
            match &row.found {
                None => writeln!(w, "{}\tno\t\t\t\t\t\t\t\t\t", row.machine).map_err(io)?,
                Some((kl, kr, e, cc, a)) => writeln!(
                    w,
                    "{}\tyes\t{kl}\t{kr}\t{e}\t{cc}\t{}\t{}\t{}\t{}\t{}",
                    row.machine, a.marked, a.halted, a.absorbed, a.max_halt, a.max_absorb
                )
                .map_err(io)?,
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{frontier_mark, FRONTIER_RANGE};

    /// The table `utmost table` prints is the table of `README.md`, cell for cell.
    #[test]
    fn table_is_the_readme_table() {
        let readme = include_str!("../README.md");
        let mut rows = 0;
        for line in readme.lines() {
            // A row of the table reads `| **m** | mark | mark | ... |`.
            let Some(rest) = line.strip_prefix("| **") else {
                continue;
            };
            let (m, rest) = rest.split_once("** |").expect("row label");
            let m: u8 = m.parse().expect("row number");
            let marks: Vec<&str> = rest
                .trim_end()
                .trim_end_matches('|')
                .split('|')
                .map(str::trim)
                .collect();
            assert_eq!(marks.len(), FRONTIER_RANGE.count(), "row {m}");
            for (n, mark) in FRONTIER_RANGE.zip(marks) {
                assert_eq!(frontier_mark(m, n), mark, "cell ({m}, {n})");
            }
            rows += 1;
        }
        assert_eq!(rows, FRONTIER_RANGE.count());
    }
}
