use std::env;
use std::process;

use utmost::{emit, machine, reference, tm, Machine, Outcome};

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
    let spec = args
        .first()
        .ok_or_else(|| "usage: utmost run <SPEC> [--tape S] [--state A] [--max-steps N]".to_string())?;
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

fn print_table() {
    const STD_UTM: &[(u8, u8)] = &[(2, 18), (3, 9), (4, 6), (5, 5), (6, 4), (9, 3), (15, 2)];
    const COLLATZ_HALT: &[(u8, u8)] = &[(3, 10), (4, 6), (5, 4), (6, 3), (13, 2)];
    const COLLATZ_INF: &[(u8, u8)] = &[(2, 8), (3, 4), (5, 3), (10, 2)];
    const COLLATZ_LIKE: &[(u8, u8)] = &[(2, 4), (3, 3), (5, 2)];

    let dominates = |m: u8, n: u8, list: &[(u8, u8)]| list.iter().any(|&(a, b)| m >= a && n >= b);

    print!("m\\n");
    for n in 2..=17u8 {
        print!(" {n:>2}");
    }
    println!();
    for m in 2..=14u8 {
        print!("{m:>3}");
        for n in 2..=17u8 {
            let cell = if (m == 2 && n == 2) || (m == 3 && n == 2) {
                "D"
            } else if m == 2 && n == 3 {
                "D?"
            } else if dominates(m, n, STD_UTM) {
                "U"
            } else if dominates(m, n, COLLATZ_HALT) {
                "C!"
            } else if dominates(m, n, COLLATZ_INF) {
                "C"
            } else if dominates(m, n, COLLATZ_LIKE) {
                "c"
            } else {
                "?"
            };
            print!(" {cell:>2}");
        }
        println!();
    }
}
