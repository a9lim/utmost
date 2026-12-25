//! `utmost` — small Turing machine frontier engine, reference spec, and Lean 4 emitter.
//!
//! Design mirrors `blam`: a textbook-faithful executable specification (`reference`)
//! paired with a differential-tested fast contiguous-tape simulator (`machine`),
//! a canonical bbchallenge-compatible parser/formatter (`tm`), and a direct Lean 4
//! literal emitter (`emit`) targeting `lean/Utmost/TM.lean`.

pub mod emit;
pub mod machine;
pub mod reference;
pub mod tm;

pub use machine::{Outcome, RunResult};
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
}
