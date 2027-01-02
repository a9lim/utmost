//! `utmost` — small Turing machine frontier engine, reference spec, and Lean 4 emitter.
//!
//! Design mirrors `blam`: a textbook-faithful executable specification (`reference`)
//! paired with a differential-tested fast contiguous-tape simulator (`machine`),
//! a canonical bbchallenge-compatible parser/formatter (`tm`), and a direct Lean 4
//! literal emitter (`emit`) targeting `lean/Utmost/TM.lean`.
//!
//! For the decidability direction, `enumerate` generates one transition table
//! per symmetry orbit of a class, `survey` runs each on every small start
//! configuration, and `regular` computes closed regular sets of configurations,
//! the non-halting certificates that `lean/Utmost/Mitm.lean` checks. `search`
//! looks for the side automaton such a set needs to contain one configuration.
//! `rank` finds the other half of a per-machine decision, `family` tests which
//! machines a structural theorem already decides, and `cell` lays the
//! certificates of the rest of a class out as the table
//! `lean/Utmost/Cell.lean` checks. `pattern` reads a regular set of
//! configurations written as a pattern, which is how a set whose fate is
//! proved by hand is exempted from a rank.

pub mod cell;
pub mod decide;
pub mod emit;
pub mod enumerate;
pub mod family;
pub mod lp;
pub mod ltg;
pub mod machine;
pub mod macrograph;
pub mod macrorule;
pub mod pattern;
pub mod rank;
pub mod rank_cmd;
pub mod reference;
pub mod regular;
pub mod sat;
pub mod search;
pub mod srs;
pub mod survey;
pub mod tm;
pub mod universal;

pub use machine::{CompiledMachine, Outcome, RunResult, RunSummary, Runner};
pub use tm::{Action, Dir, Machine, ParseError};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bb2_matches_known_steps_and_reference() {
        let m = Machine::parse_standard("1RB1LB_1LA1RZ").unwrap();
        assert_eq!((m.states, m.symbols), (2, 2));
        let fast = machine::run(&m, 0, &[], 1_000);
        let spec = reference::run(&m, 0, &[], 1_000);
        assert_eq!(fast, spec);
        assert_eq!(fast.steps(), 6);
        assert!(fast.halted());
    }

    #[test]
    fn bb4_matches_known_steps_and_reference() {
        let m = Machine::parse_standard("1RB1LB_1LA0LC_1RZ1LD_1RD0RA").unwrap();
        assert_eq!((m.states, m.symbols), (4, 2));
        let fast = machine::run(&m, 0, &[], 1_000);
        let spec = reference::run(&m, 0, &[], 1_000);
        assert_eq!(fast, spec);
        assert_eq!(fast.steps(), 107);
        assert!(fast.halted());
    }

    #[test]
    fn bb24_matches_known_steps() {
        let m = Machine::parse_standard("1RB2LA1RA1RA_1LB1LA3RB1RZ").unwrap();
        assert_eq!((m.states, m.symbols), (2, 4));
        let fast = machine::run(&m, 0, &[], 4_000_000);
        assert!(fast.halted());
        assert_eq!(fast.steps(), 3_932_964);
    }

    #[test]
    fn differential_arbitrary_finite_inputs() {
        let specs = [
            "1RB1LB_1LA0LC_1RZ1LD_1RD0RA",
            "1RB0LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA",
            "0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN",
        ];
        let tapes: [&[u8]; 5] = [&[], &[1], &[1, 0, 1, 1], &[0, 0, 1, 0, 1], &[1, 1, 1, 1, 1]];
        for spec_str in specs {
            let m = Machine::parse_standard(spec_str).unwrap();
            for tape in tapes {
                let fast = machine::run(&m, 0, tape, 5_000);
                let spec = reference::run(&m, 0, tape, 5_000);
                assert_eq!(fast, spec, "mismatch on {spec_str} tape={tape:?}");
            }
        }
    }

    #[test]
    fn three_state_parity_queue() {
        let m = Machine::parse_standard(
            "4RB3RA4RB2LB1LA6RC5LA_2LC4RB3RA1LB2LA6RB5LA_---5LA5LA---1LA6RC---",
        )
        .unwrap();
        assert_eq!((m.states, m.symbols), (3, 7));
        // Empty delete (C0) and empty sample (C6), both starting on the blank.
        for (tape, steps) in [
            (&[0, 5, 2, 2, 2, 2, 5, 2][..], 97),
            (&[0, 5, 2, 2, 2, 1, 2, 5, 2][..], 107),
        ] {
            let fast = machine::run(&m, 0, tape, steps);
            assert_eq!(fast, reference::run(&m, 0, tape, steps));
            assert!(fast.halted());
            assert_eq!(fast.steps(), steps);
        }
    }

    fn check_binary_queue(m: &Machine, examples: &[(&str, u64)]) {
        // Q followed by 15 deletes. All entries are visited on 110101.
        for &(data, halt) in examples {
            let tape: Vec<u8> = "0101111111111111111111111111111100"
                .bytes()
                .chain(data.bytes())
                .map(|b| b - b'0')
                .collect();
            for fuel in [halt - 1, halt, halt + 1] {
                let fast = machine::run(m, 0, &tape, fuel);
                assert_eq!(fast, reference::run(m, 0, &tape, fuel));
                assert_eq!(fast.halted(), fuel >= halt);
                assert_eq!(fast.steps(), fuel.min(halt));
            }
        }
    }

    #[test]
    fn eleven_state_parity_queue() {
        let m = Machine::parse_standard(
            "1RC1RB_0RF0RA_1RE1RD_1RB1RC_---0RG_0LJ0LJ_0RH1RG_0RI1RH_0RD1RG_0LK1LJ_0RA1LJ",
        )
        .unwrap();
        assert_eq!((m.states, m.symbols), (11, 2));
        // The next Q detects the empty queue.
        check_binary_queue(&m, &[("110101", 1729), ("1101", 1709), ("", 35)]);
    }

    #[test]
    fn twelve_state_parity_queue() {
        let m = Machine::parse_standard(
            "1RC1RB_0RF0RA_1RE1RD_1RB1RC_0LK0RH_0RG0LK_---1LE_0RI1RH_0RJ1RI_0RL1RH_0LL1LK_0RA1LK",
        )
        .unwrap();
        assert_eq!((m.states, m.symbols), (12, 2));
        check_binary_queue(&m, &[("110101", 1623), ("1101", 1105)]);
    }

    #[test]
    fn seven_state_parity_queue() {
        let m = Machine::parse_standard(
            "1RC1RA1RB_2RD2RB2RA_1LF0RB0RB_1RC0LG0LG_---1LE2LF_0LG2LE1LF_0RA1LG2LG",
        )
        .unwrap();
        assert_eq!((m.states, m.symbols), (7, 3));
        // QDDD on data 10 visits all 21 entries, including the halt on E0.
        let tape = [2, 1, 1, 2, 0, 2, 1];
        for fuel in [193, 194, 195] {
            let fast = machine::run(&m, 0, &tape, fuel);
            assert_eq!(fast, reference::run(&m, 0, &tape, fuel));
            assert_eq!(fast.halted(), fuel >= 194);
            assert_eq!(fast.steps(), fuel.min(194));
        }
    }

    #[test]
    fn baseline_neary_woods_utms_parse_and_roundtrip() {
        let cases = [
            (
                15,
                2,
                "0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN",
            ),
            (
                9,
                3,
                "1RA0LB2RC_0LC0LB2LB_0LC1LD2RA_1LI1LD2LD_0RF---2LH_1LD1RF2RF_2LD1RG2RG_0RG0RI2RH_1LE0RH0RA",
            ),
            (
                6,
                4,
                "2LA3LA0RB1LA_3RE3RB0RB3RA_2LC1LE2LE1LC_0RE3RD0RD1RB_1LC3RF2RE1LF_---3RE3RA1LD",
            ),
            (
                5,
                5,
                "2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD",
            ),
        ];
        for (states, symbols, text) in cases {
            let m = Machine::parse_standard(text).unwrap();
            assert_eq!((m.states, m.symbols), (states, symbols));
            assert_eq!(m.format_standard(), text);
            let lean = emit::emit_lean(&m, "baseline");
            assert!(lean.contains(&format!("Utmost.TM {states} {symbols}")));
        }
    }

    #[test]
    fn differential_exhaustive_edge_cases_and_rle_promotion() {
        // Explicit edge cases:
        // 1. In-block internal loop (oscillating between cells 0 and 1 forever)
        let looper = Machine::parse_standard("1RB1RB_1LA1LA").unwrap();
        // 1b. Boundary-bouncing translated cycler
        let bouncer = Machine::parse_standard("1RB0LA_1LA0RB").unwrap();
        // 2. Pure blank-tape escaper (glides right writing 0 forever)
        let blank_glide_r = Machine::parse_standard("0RA0RA").unwrap();
        let blank_glide_l = Machine::parse_standard("0LA0LA").unwrap();
        // 3. Painting escaper (glides right writing 1 forever)
        let paint_r = Machine::parse_standard("1RA1RA").unwrap();
        // 4. Trivial (1,1) machines (halt and loop)
        let m11_halt = Machine::parse_standard("---").unwrap();
        let m11_loop = Machine::parse_standard("0RA").unwrap();
        // 5. BB(4) and BB(5) and BB(2,4) and UTMs
        let bb4 = Machine::parse_standard("1RB1LB_1LA0LC_1RZ1LD_1RD0RA").unwrap();
        let bb5 = Machine::parse_standard("1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA").unwrap();
        let bb24 = Machine::parse_standard("1RB2LA1RA1RA_1LB1LA3RB1RZ").unwrap();
        let utm15 = Machine::parse_standard(
            "0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN",
        )
        .unwrap();
        let utm9 = Machine::parse_standard(
            "1RA0LB2RC_0LC0LB2LB_0LC1LD2RA_1LI1LD2LD_0RF---2LH_1LD1RF2RF_2LD1RG2RG_0RG0RI2RH_1LE0RH0RA",
        )
        .unwrap();
        let utm6 = Machine::parse_standard(
            "2LA3LA0RB1LA_3RE3RB0RB3RA_2LC1LE2LE1LC_0RE3RD0RD1RB_1LC3RF2RE1LF_---3RE3RA1LD",
        )
        .unwrap();
        let utm5 = Machine::parse_standard(
            "2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD",
        )
        .unwrap();

        let step_limits = [
            0u64, 1, 2, 10, 106, 107, 108, 1023, 1024, 1025, 4095, 4096, 4097, 12_345, 50_000,
        ];
        let machines = [
            &looper,
            &bouncer,
            &blank_glide_r,
            &blank_glide_l,
            &paint_r,
            &m11_halt,
            &m11_loop,
            &bb4,
            &bb5,
            &bb24,
            &utm15,
            &utm9,
            &utm6,
            &utm5,
        ];

        for m in machines {
            let compiled = CompiledMachine::new(m);
            let mut runner = Runner::new();
            let short_tape: Vec<u8> = (0..17).map(|i| (i % m.symbols as usize) as u8).collect();
            let long_tape: Vec<u8> = (0..300)
                .map(|i| ((i * 7 + 3) % m.symbols as usize) as u8)
                .collect();
            for tape in [&[][..], &short_tape[..], &long_tape[..]] {
                for &limit in &step_limits {
                    let expected = reference::run(m, 0, tape, limit);
                    let got_oneshot = machine::run(m, 0, tape, limit);
                    assert_eq!(
                        got_oneshot,
                        expected,
                        "oneshot mismatch for ({},{}) len={} limit={}",
                        m.states,
                        m.symbols,
                        tape.len(),
                        limit
                    );
                    let got_runner = runner.run(&compiled, 0, tape, limit);
                    assert_eq!(
                        got_runner,
                        expected,
                        "runner mismatch for ({},{}) len={} limit={}",
                        m.states,
                        m.symbols,
                        tape.len(),
                        limit
                    );
                    let got_summary = runner.run_summary(&compiled, 0, tape, limit);
                    assert_eq!(got_summary.outcome, expected.outcome);
                    assert_eq!(got_summary.final_pos, expected.final_pos);
                    assert_eq!(got_summary.min_pos, expected.min_pos);
                    assert_eq!(got_summary.max_pos, expected.max_pos);
                    assert_eq!(
                        got_summary.nonzero_count,
                        expected.nonzero_cells.len() as u64
                    );
                }
            }
        }
    }

    #[test]
    fn differential_randomized_machines_and_tapes() {
        // Deterministic PRNG (xorshift64*) — zero external dependencies.
        let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u64 = || -> u64 {
            seed ^= seed >> 12;
            seed ^= seed << 25;
            seed ^= seed >> 27;
            seed.wrapping_mul(0x2545_F491_4F6C_DD1D)
        };

        let dims: [(u8, u8); 10] = [
            (2, 2),
            (3, 2),
            (4, 2),
            (5, 2),
            (2, 3),
            (3, 3),
            (2, 4),
            (4, 5),
            (3, 7),
            (2, 18),
        ];

        let mut runner = Runner::new();
        for &(states, symbols) in &dims {
            for _ in 0..30 {
                let len = states as usize * symbols as usize;
                let mut table = Vec::with_capacity(len);
                for _ in 0..len {
                    let r = next_u64();
                    if r % 16 == 0 {
                        table.push(Action::Halt);
                    } else {
                        let write = ((r >> 8) % symbols as u64) as u8;
                        let dir = if (r >> 16) & 1 == 0 {
                            Dir::Left
                        } else {
                            Dir::Right
                        };
                        let next = ((r >> 24) % states as u64) as u8;
                        table.push(Action::Step { write, dir, next });
                    }
                }
                let m = Machine::new(states, symbols, table).unwrap();
                let compiled = CompiledMachine::new(&m);
                let start_state = (next_u64() % states as u64) as u8;
                let tape_len = match next_u64() % 4 {
                    0 => 0,
                    1 => (next_u64() % 15 + 1) as usize,
                    2 => (next_u64() % 80 + 16) as usize,
                    _ => (next_u64() % 60 + 260) as usize,
                };
                let tape: Vec<u8> = (0..tape_len)
                    .map(|_| (next_u64() % symbols as u64) as u8)
                    .collect();
                let limit = match next_u64() % 4 {
                    0 => (next_u64() % 200) + 1,
                    1 => (next_u64() % 4000) + 1000,
                    2 => (next_u64() % 20_000) + 5_000,
                    _ => 40_000,
                };

                let expected = reference::run(&m, start_state, &tape, limit);
                let fast = machine::run(&m, start_state, &tape, limit);
                assert_eq!(
                    fast,
                    expected,
                    "random mismatch on {} start={} tape_len={} limit={}",
                    m.format_standard(),
                    start_state,
                    tape.len(),
                    limit
                );
                let fast_r = runner.run(&compiled, start_state, &tape, limit);
                assert_eq!(fast_r, expected);
                runner.clear_cache();
            }
        }
    }

    #[test]
    fn compiled_machine_cache_isolation_and_multithread() {
        // Ensure Runner never serves stale macro entries when two CompiledMachines
        // share dimensions (even if allocated at the same address after drop).
        let mut runner = Runner::new();
        {
            let m1 = Machine::parse_standard("1RB0LA_1LA0RB").unwrap();
            let c1 = CompiledMachine::new(&m1);
            let r1 = runner.run(&c1, 0, &[], 10_000);
            assert_eq!(r1, reference::run(&m1, 0, &[], 10_000));
        }
        {
            let m2 = Machine::parse_standard("1RB1LB_1LA1RZ").unwrap();
            let c2 = CompiledMachine::new(&m2);
            let r2 = runner.run(&c2, 0, &[], 10_000);
            assert_eq!(r2, reference::run(&m2, 0, &[], 10_000));
            assert!(r2.halted());
            assert_eq!(r2.steps(), 6);
        }

        // Verify extreme max_steps on a true in-block internal-loop and pure-blank-glide machine.
        let looper = Machine::parse_standard("1RB1RB_1LA1LA").unwrap();
        // Differential check small steps first:
        assert_eq!(
            machine::run(&looper, 0, &[], 5_000),
            reference::run(&looper, 0, &[], 5_000)
        );
        let sum_loop = machine::run_summary(&looper, 0, &[], 1_000_000_000_000);
        assert_eq!(
            sum_loop.outcome,
            Outcome::Timeout {
                steps: 1_000_000_000_000,
                state: 0
            }
        );
        assert_eq!(sum_loop.final_pos, 0);
        assert_eq!(sum_loop.min_pos, 0);
        assert_eq!(sum_loop.max_pos, 1);
        assert_eq!(sum_loop.nonzero_count, 2);

        let glider = Machine::parse_standard("0RA0RA").unwrap();
        let sum_glide = machine::run_summary(&glider, 0, &[], 1_000_000_000_000);
        assert_eq!(
            sum_glide.outcome,
            Outcome::Timeout {
                steps: 1_000_000_000_000,
                state: 0
            }
        );
        assert_eq!(sum_glide.final_pos, 1_000_000_000_000);
        assert_eq!(sum_glide.nonzero_count, 0);

        // Multi-threaded execution using shared CompiledMachine + TLS Runner.
        let bb5 = std::sync::Arc::new(CompiledMachine::new(
            &Machine::parse_standard("1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA").unwrap(),
        ));
        let handles: Vec<_> = (0..8)
            .map(|_| {
                let c = std::sync::Arc::clone(&bb5);
                std::thread::spawn(move || {
                    let r = c.run(0, &[], 50_000_000);
                    assert!(r.halted());
                    assert_eq!(r.steps(), 47_176_870);
                    assert_eq!(r.nonzero_cells.len(), 4097);
                })
            })
            .collect();
        for h in handles {
            h.join().unwrap();
        }
    }
}
