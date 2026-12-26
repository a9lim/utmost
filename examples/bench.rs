use std::hint::black_box;
use std::time::Instant;

use utmost::{emit, machine, CompiledMachine, Machine, Runner};

fn bench_oneshot(label: &str, m: &Machine, input: &[u8], max_steps: u64, reps: u32) {
    let res = machine::run(m, 0, input, max_steps);
    let steps = res.steps();

    let t0 = Instant::now();
    for _ in 0..reps {
        black_box(machine::run(black_box(m), 0, black_box(input), max_steps));
    }
    let dt = t0.elapsed();
    let per_run_us = dt.as_secs_f64() * 1e6 / reps as f64;
    let msteps_s = (steps as f64 * reps as f64) / dt.as_secs_f64() / 1e6;

    println!(
        "{label:<28} | {:>10} steps | {:>9.2} us/run | {:>10.1} Msteps/s | halted={} nz={}",
        steps,
        per_run_us,
        msteps_s,
        res.halted(),
        res.nonzero_cells.len(),
    );
}

fn bench_summary(label: &str, m: &Machine, input: &[u8], max_steps: u64, reps: u32) {
    let compiled = CompiledMachine::new(m);
    let mut runner = Runner::new();
    let res = runner.run_summary(&compiled, 0, input, max_steps);
    let steps = res.steps();

    let t0 = Instant::now();
    for _ in 0..reps {
        black_box(runner.run_summary(&compiled, 0, black_box(input), max_steps));
    }
    let dt = t0.elapsed();
    let per_run_us = dt.as_secs_f64() * 1e6 / reps as f64;
    let msteps_s = (steps as f64 * reps as f64) / dt.as_secs_f64() / 1e6;

    println!(
        "{label:<28} | {:>10} steps | {:>9.2} us/run | {:>10.1} Msteps/s | halted={} nz={}",
        steps,
        per_run_us,
        msteps_s,
        res.halted(),
        res.nonzero_count,
    );
}

fn main() {
    let bb4 = Machine::parse_standard("1RB1LB_1LA0LC_1RZ1LD_1RD0RA").unwrap();
    let bb24 = Machine::parse_standard("1RB2LA1RA1RA_1LB1LA3RB1RZ").unwrap();
    let bb5 = Machine::parse_standard("1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA").unwrap();
    // Binary counter (non-repeating high-entropy blocks across 5M steps)
    let bin_counter = Machine::parse_standard("1RB0LA_0LB1LA").unwrap();
    let utm15_2 = Machine::parse_standard(
        "0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN",
    ).unwrap();
    let utm9_3 = Machine::parse_standard(
        "1RA0LB2RC_0LC0LB2LB_0LC1LD2RA_1LI1LD2LD_0RF---2LH_1LD1RF2RF_2LD1RG2RG_0RG0RI2RH_1LE0RH0RA",
    )
    .unwrap();
    let utm6_4 = Machine::parse_standard(
        "2LA3LA0RB1LA_3RE3RB0RB3RA_2LC1LE2LE1LC_0RE3RD0RD1RB_1LC3RF2RE1LF_---3RE3RA1LD",
    )
    .unwrap();
    let utm5_5 = Machine::parse_standard(
        "2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD",
    )
    .unwrap();
    let messy_input: Vec<u8> = (0..64).map(|i| ((i * 37 + 13) % 2) as u8).collect();
    let messy_input_3: Vec<u8> = (0..64).map(|i| ((i * 37 + 13) % 3) as u8).collect();
    let messy_input_4: Vec<u8> = (0..64).map(|i| ((i * 37 + 13) % 4) as u8).collect();
    let messy_input_5: Vec<u8> = (0..64).map(|i| ((i * 37 + 13) % 5) as u8).collect();

    println!("=== One-shot machine::run (full RunResult with nonzero_cells) ===");
    bench_oneshot("BB(4) short (107)", &bb4, &[], 1_000, 200_000);
    bench_oneshot("BB(2,4) (3.93M)", &bb24, &[], 4_000_000, 100);
    bench_oneshot("BB(5) (47.18M)", &bb5, &[], 50_000_000, 50);
    bench_oneshot(
        "BB(5) messy input (58)",
        &bb5,
        &messy_input,
        5_000_000,
        200_000,
    );
    bench_oneshot("BinCounter (5M)", &bin_counter, &[], 5_000_000, 50);
    bench_oneshot("UTM(15,2) blank (5M)", &utm15_2, &[], 5_000_000, 100);
    bench_oneshot(
        "UTM(15,2) messy (5M)",
        &utm15_2,
        &messy_input,
        5_000_000,
        100,
    );
    bench_oneshot(
        "UTM(9,3) messy (5M)",
        &utm9_3,
        &messy_input_3,
        5_000_000,
        500,
    );
    bench_oneshot(
        "UTM(6,4) messy (5M)",
        &utm6_4,
        &messy_input_4,
        5_000_000,
        20,
    );
    bench_oneshot(
        "UTM(5,5) messy (5M)",
        &utm5_5,
        &messy_input_5,
        5_000_000,
        20,
    );

    println!("\n=== CompiledMachine + Runner::run_summary (zero-alloc search mode) ===");
    bench_summary("BB(4) summary (107)", &bb4, &[], 1_000, 500_000);
    bench_summary("BB(2,4) summary (3.93M)", &bb24, &[], 4_000_000, 1_000);
    bench_summary("BB(5) summary (47.18M)", &bb5, &[], 50_000_000, 500);
    bench_summary("BinCounter summary (5M)", &bin_counter, &[], 5_000_000, 200);
    bench_summary(
        "UTM(15,2) summary (5M)",
        &utm15_2,
        &messy_input,
        5_000_000,
        1_000,
    );
    bench_summary(
        "UTM(6,4) summary (5M)",
        &utm6_4,
        &messy_input_4,
        5_000_000,
        5_000,
    );
    bench_summary(
        "UTM(5,5) summary (5M)",
        &utm5_5,
        &messy_input_5,
        5_000_000,
        5_000,
    );

    println!("\n=== Batch & utility benchmarks ===");
    let tapes: Vec<Vec<u8>> = (0..1000u32)
        .map(|k| (0..16).map(|b| ((k >> b) & 1) as u8).collect())
        .collect();
    let t0 = Instant::now();
    let mut total_steps = 0u64;
    for t in &tapes {
        let r = machine::run(&bb5, 0, t, 5_000);
        total_steps += r.steps();
        black_box(r);
    }
    let dt = t0.elapsed();
    println!(
        "{:<28} | {:>10} steps | {:>9.2} ms/1k  | {:>10.1} Msteps/s",
        "Batch 1k x 5k BB(5) oneshot",
        total_steps,
        dt.as_secs_f64() * 1e3,
        total_steps as f64 / dt.as_secs_f64() / 1e6,
    );

    let compiled_bb5 = CompiledMachine::new(&bb5);
    let mut runner = Runner::new();
    let t0 = Instant::now();
    let mut total_steps = 0u64;
    for t in &tapes {
        let r = runner.run_summary(&compiled_bb5, 0, t, 5_000);
        total_steps += r.steps();
        black_box(r);
    }
    let dt = t0.elapsed();
    println!(
        "{:<28} | {:>10} steps | {:>9.2} ms/1k  | {:>10.1} Msteps/s",
        "Batch 1k x 5k BB(5) summary",
        total_steps,
        dt.as_secs_f64() * 1e3,
        total_steps as f64 / dt.as_secs_f64() / 1e6,
    );

    let spec = "0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN";
    let t0 = Instant::now();
    for _ in 0..100_000 {
        let m = Machine::parse_standard(black_box(spec)).unwrap();
        let s = m.format_standard();
        let l = emit::emit_lean(&m, "utm");
        black_box((s, l));
    }
    let dt = t0.elapsed();
    println!(
        "{:<28} | {:>10} iters | {:>9.2} us/iter",
        "parse+fmt+emit UTM(15,2)",
        100_000,
        dt.as_secs_f64() * 1e6 / 100_000.0,
    );
}
