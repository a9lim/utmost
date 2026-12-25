//! Fast contiguous-tape simulator, differential-tested against `crate::reference`.

use crate::tm::{Action, Dir, Machine};

/// Typed termination outcome (the simulator is total: fuel exhaustion never hangs).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Halt { steps: u64 },
    Timeout { steps: u64, state: u8 },
}

/// Complete run record including sorted `(position, symbol)` pairs for non-blank cells.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunResult {
    pub outcome: Outcome,
    pub final_pos: i64,
    pub min_pos: i64,
    pub max_pos: i64,
    pub nonzero_cells: Vec<(i64, u8)>,
}

impl RunResult {
    pub fn halted(&self) -> bool {
        matches!(self.outcome, Outcome::Halt { .. })
    }

    pub fn steps(&self) -> u64 {
        match self.outcome {
            Outcome::Halt { steps } | Outcome::Timeout { steps, .. } => steps,
        }
    }
}

/// Run `machine` from `start_state` on finite `input` placed at `0..input.len()`,
/// head initially at `0`, for at most `max_steps` transitions.
pub fn run(machine: &Machine, start_state: u8, input: &[u8], max_steps: u64) -> RunResult {
    assert!(start_state < machine.states, "start_state out of range");

    let pad_left: usize = 64;
    let init_len = (pad_left + input.len() + 64).max(128);
    let mut tape = vec![0u8; init_len];
    for (i, &sym) in input.iter().enumerate() {
        assert!(sym < machine.symbols, "input symbol out of range");
        tape[pad_left + i] = sym;
    }

    let mut origin: i64 = -(pad_left as i64);
    let mut head: usize = pad_left;
    let mut pos: i64 = 0;
    let mut min_pos: i64 = 0;
    let mut max_pos: i64 = if input.is_empty() {
        0
    } else {
        (input.len() - 1) as i64
    };
    let mut state = start_state;

    let syms = machine.symbols as usize;
    let table = &machine.table;

    for step in 1..=max_steps {
        let sym = tape[head];
        match table[state as usize * syms + sym as usize] {
            Action::Halt => {
                return RunResult {
                    outcome: Outcome::Halt { steps: step },
                    final_pos: pos,
                    min_pos,
                    max_pos,
                    nonzero_cells: collect_nonzero(&tape, origin),
                };
            }
            Action::Step { write, dir, next } => {
                tape[head] = write;
                match dir {
                    Dir::Left => {
                        if head == 0 {
                            let grow = tape.len().max(64);
                            let mut next_tape = vec![0u8; grow + tape.len()];
                            next_tape[grow..].copy_from_slice(&tape);
                            tape = next_tape;
                            origin -= grow as i64;
                            head += grow;
                        }
                        head -= 1;
                        pos -= 1;
                        if pos < min_pos {
                            min_pos = pos;
                        }
                    }
                    Dir::Right => {
                        head += 1;
                        if head == tape.len() {
                            let grow = tape.len().max(64);
                            tape.resize(tape.len() + grow, 0);
                        }
                        pos += 1;
                        if pos > max_pos {
                            max_pos = pos;
                        }
                    }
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
        nonzero_cells: collect_nonzero(&tape, origin),
    }
}

fn collect_nonzero(tape: &[u8], origin: i64) -> Vec<(i64, u8)> {
    tape.iter()
        .enumerate()
        .filter_map(|(i, &v)| {
            if v != 0 {
                Some((origin + i as i64, v))
            } else {
                None
            }
        })
        .collect()
}
