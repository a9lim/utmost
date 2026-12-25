//! Textbook executable specification of `Utmost.TM` over a sparse `BTreeMap<i64, u8>` tape.
//!
//! Serves as the differential-testing oracle for `crate::machine`.

use std::collections::BTreeMap;

use crate::machine::{Outcome, RunResult};
use crate::tm::{Action, Dir, Machine};

/// Run `machine` from `start_state` with finite `input` placed at positions `0..input.len()`,
/// head initially at `0`, for at most `max_steps` transitions.
pub fn run(machine: &Machine, start_state: u8, input: &[u8], max_steps: u64) -> RunResult {
    assert!(start_state < machine.states, "start_state out of range");
    let mut tape: BTreeMap<i64, u8> = BTreeMap::new();
    for (i, &sym) in input.iter().enumerate() {
        assert!(sym < machine.symbols, "input symbol out of range");
        if sym != 0 {
            tape.insert(i as i64, sym);
        }
    }

    let mut state = start_state;
    let mut pos: i64 = 0;
    let mut min_pos: i64 = 0;
    let mut max_pos: i64 = if input.is_empty() {
        0
    } else {
        (input.len() - 1) as i64
    };

    for step in 1..=max_steps {
        let sym = *tape.get(&pos).unwrap_or(&0);
        match machine.trans(state, sym) {
            Action::Halt => {
                return RunResult {
                    outcome: Outcome::Halt { steps: step },
                    final_pos: pos,
                    min_pos,
                    max_pos,
                    nonzero_cells: tape.into_iter().collect(),
                };
            }
            Action::Step { write, dir, next } => {
                if write == 0 {
                    tape.remove(&pos);
                } else {
                    tape.insert(pos, write);
                }
                match dir {
                    Dir::Left => pos -= 1,
                    Dir::Right => pos += 1,
                }
                if pos < min_pos {
                    min_pos = pos;
                }
                if pos > max_pos {
                    max_pos = pos;
                }
                state = next;
            }
        }
    }

    RunResult {
        outcome: Outcome::Timeout {
            steps: max_steps,
            state,
        },
        final_pos: pos,
        min_pos,
        max_pos,
        nonzero_cells: tape.into_iter().collect(),
    }
}
