//! `utmost utm`: run the universal-machine batteries and print, for each
//! machine, its table in standard text format, what was checked, and which
//! table entries the battery never used.

use super::bench::{bitag_battery, tag_battery, Summary};
use super::neary_woods::ALL as NW_ALL;
use super::rogozhin::{Rz, ALL as RZ_ALL};
use crate::tm::{Action, Machine};

const USAGE: &str = "usage: utmost utm [--cases N] [--productions N] [--seed N]";

fn report(name: &str, model: &str, start: u8, m: &Machine, sum: &Summary) {
    println!("{name}  {}", m.format_standard());
    println!(
        "  start state {}; {} instructions; {} random {model} systems, {} reaching the halting symbol, {} productions checked, {} machine steps",
        (b'A' + start) as char,
        m.active_instruction_count(),
        sum.cases,
        sum.halting,
        sum.macro_steps,
        sum.steps
    );
    let unused: Vec<String> = (0..m.states)
        .flat_map(|q| (0..m.symbols).map(move |s| (q, s)))
        .filter(|&(q, s)| {
            m.trans(q, s) != Action::Halt
                && sum.uses[q as usize * m.symbols as usize + s as usize] == 0
        })
        .map(|(q, s)| format!("({},{s})", (b'A' + q) as char))
        .collect();
    println!(
        "  instructions never used: {}",
        if unused.is_empty() {
            "none".to_string()
        } else {
            unused.join(" ")
        }
    );
    let halts: Vec<String> = (0..m.states)
        .flat_map(|q| (0..m.symbols).map(move |s| (q, s)))
        .filter(|&(q, s)| m.trans(q, s) == Action::Halt)
        .map(|(q, s)| {
            format!(
                "({},{s}) x{}",
                (b'A' + q) as char,
                sum.uses[q as usize * m.symbols as usize + s as usize]
            )
        })
        .collect();
    println!(
        "  halting entries and how often the battery halted there: {}",
        halts.join(" ")
    );
}

pub fn run(args: &[String]) -> Result<(), String> {
    let (mut cases, mut productions, mut seed) = (60u64, 40u64, 0xC0FFEEu64);
    let mut it = args.iter();
    while let Some(flag) = it.next() {
        let slot = match flag.as_str() {
            "--cases" => &mut cases,
            "--productions" => &mut productions,
            "--seed" => &mut seed,
            other => return Err(format!("unknown flag '{other}'\n{USAGE}")),
        };
        *slot = it
            .next()
            .and_then(|v| v.parse().ok())
            .ok_or_else(|| format!("{flag} needs a number\n{USAGE}"))?;
    }
    const FUEL: u64 = 200_000_000;
    for nw in NW_ALL {
        let sum = bitag_battery(nw, seed, cases, productions, FUEL)
            .map_err(|e| format!("{}: {e}", nw.name()))?;
        report(nw.name(), "bi-tag", 0, &nw.machine(), &sum);
    }
    for rz in RZ_ALL {
        let sum = tag_battery(rz, seed, cases, productions, FUEL)
            .map_err(|e| format!("{}: {e}", rz.name()))?;
        let model = if rz == Rz::U4x6 {
            "2-tag (class T2)"
        } else {
            "2-tag"
        };
        report(rz.name(), model, rz.start_state(), &rz.machine(), &sum);
    }
    Ok(())
}
