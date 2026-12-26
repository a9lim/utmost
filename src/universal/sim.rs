//! Plain array-tape simulator for driving universal machines.
//!
//! `crate::machine` is the fast engine, but it starts the head at the left end
//! of its input and has no hooks. A universal machine is started in the middle
//! of its tape and is watched at macro-step boundaries, so this simulator takes
//! a head offset, stops after any flagged transition (a checkpoint), and counts
//! how often each table entry is used. It is total: every run is fuel-bounded.

use crate::tm::{Action, Dir, Machine};

/// Why a run stopped.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stop {
    /// A `Halt` entry was reached (counted as one step, tape unchanged).
    Halted,
    /// The fuel given to this call ran out.
    Fuel,
    /// A flagged transition was just applied.
    Checkpoint,
}

/// Bit 31 marks a halt or flagged checkpoint entry so the hot loop needs only
/// one branch per transition.
/// Layout: `STOP_BIT (31) | next_off (16..31) | delta_i8 (8..16) | write (0..8)`.
/// For a halt entry, `delta_i8 == 0` and `STOP_BIT` is set.
const STOP_BIT: u32 = 1 << 31;

/// One machine on one growable tape.
pub struct Sim {
    symbols: usize,
    table: Vec<u32>,
    /// Tape cells; cell `i` holds coordinate `i as i64 - origin as i64`.
    pub tape: Vec<u8>,
    pub origin: usize,
    /// Index into `tape` of the scanned cell.
    pub head: usize,
    pub state: u8,
    pub steps: u64,
    /// Uses of each `(state, symbol)` entry, row-major, halts included.
    pub uses: Vec<u64>,
}

const MARGIN: usize = 1 << 12;

impl Sim {
    /// Start `machine` in `state` on `cells`, scanning `cells[head]`.
    /// `head` may equal `cells.len()` (the blank cell just right of the input).
    pub fn new(machine: &Machine, state: u8, cells: &[u8], head: usize) -> Self {
        assert!(state < machine.states, "start state out of range");
        assert!(head <= cells.len(), "head outside the input");
        let symbols = machine.symbols as usize;
        assert!(
            machine.states as usize * symbols <= 32767,
            "transition table exceeds packed offset range"
        );
        let table = machine
            .table
            .iter()
            .map(|a| match *a {
                Action::Halt => STOP_BIT,
                Action::Step { write, dir, next } => {
                    let delta_byte: u32 = if dir == Dir::Left { 0xFF } else { 0x01 };
                    let next_off = (next as u32) * (symbols as u32);
                    (next_off << 16) | (delta_byte << 8) | (write as u32)
                }
            })
            .collect::<Vec<_>>();
        let mut tape = vec![0u8; MARGIN + cells.len() + MARGIN];
        tape[MARGIN..MARGIN + cells.len()].copy_from_slice(cells);
        let uses = vec![0u64; table.len()];
        Sim {
            symbols,
            table,
            tape,
            origin: MARGIN,
            head: MARGIN + head,
            state,
            steps: 0,
            uses,
        }
    }

    /// Flag the entry `(state, symbol)`: `run` returns right after applying it.
    pub fn flag(&mut self, state: u8, symbol: u8) {
        self.table[state as usize * self.symbols + symbol as usize] |= STOP_BIT;
    }

    pub fn scanned(&self) -> u8 {
        self.tape[self.head]
    }

    /// Head coordinate relative to the first input cell.
    pub fn head_pos(&self) -> i64 {
        self.head as i64 - self.origin as i64
    }

    fn grow_left(&mut self) {
        let add = self.tape.len().max(MARGIN);
        let mut t = vec![0u8; add + self.tape.len()];
        t[add..].copy_from_slice(&self.tape);
        self.tape = t;
        self.origin += add;
        self.head += add;
    }

    /// Run for at most `fuel` steps.
    pub fn run(&mut self, fuel: u64) -> Stop {
        let symbols = self.symbols;
        let table_ptr = self.table.as_ptr();
        let uses_ptr = self.uses.as_mut_ptr();
        let mut left = fuel;
        let mut soff = self.state as usize * symbols;
        while left > 0 {
            if self.head == 0 {
                self.grow_left();
            } else if self.head + 1 >= self.tape.len() {
                let n = self.tape.len();
                self.tape.resize(n + n.max(MARGIN), 0);
            }
            // The head moves one cell per step, so this many steps stay in bounds.
            let room = self.head.min(self.tape.len() - 1 - self.head) as u64;
            let chunk = left.min(room);
            let base_ptr = self.tape.as_mut_ptr();
            let mut cur = unsafe { base_ptr.add(self.head) };
            let mut done = 0u64;
            let mut stop = None;
            while done < chunk {
                // SAFETY: `cur` stays strictly inside `tape` for `chunk` steps;
                // `soff + sym < table.len() == uses.len()`.
                let sym = unsafe { *cur };
                let idx = soff + sym as usize;
                let entry = unsafe { *table_ptr.add(idx) };
                if (entry & STOP_BIT) != 0 {
                    unsafe { *uses_ptr.add(idx) += 1 };
                    done += 1;
                    let delta = (entry >> 8) as i8;
                    if delta == 0 {
                        stop = Some(Stop::Halted);
                        break;
                    }
                    unsafe {
                        *cur = entry as u8;
                        cur = cur.offset(delta as isize);
                    }
                    soff = ((entry & !STOP_BIT) >> 16) as usize;
                    stop = Some(Stop::Checkpoint);
                    break;
                }
                let next_soff = (entry >> 16) as usize;
                let write = entry as u8;
                let delta = (entry >> 8) as i8;
                if next_soff == soff {
                    // Self-loop sweep: process consecutive identical symbols with
                    // 8-byte SWAR chunks and one batched `uses[idx]` update.
                    let rem = chunk - done;
                    let splat_s = u64::from_ne_bytes([sym; 8]);
                    let mut run = 0u64;
                    if delta > 0 {
                        if write == sym {
                            while run + 8 <= rem
                                && unsafe { cur.cast::<u64>().read_unaligned() } == splat_s
                            {
                                cur = unsafe { cur.add(8) };
                                run += 8;
                            }
                            while run < rem && unsafe { *cur } == sym {
                                cur = unsafe { cur.add(1) };
                                run += 1;
                            }
                        } else {
                            let splat_w = u64::from_ne_bytes([write; 8]);
                            while run + 8 <= rem
                                && unsafe { cur.cast::<u64>().read_unaligned() } == splat_s
                            {
                                unsafe { cur.cast::<u64>().write_unaligned(splat_w) };
                                cur = unsafe { cur.add(8) };
                                run += 8;
                            }
                            while run < rem && unsafe { *cur } == sym {
                                unsafe { *cur = write };
                                cur = unsafe { cur.add(1) };
                                run += 1;
                            }
                        }
                    } else if write == sym {
                        while run + 8 <= rem
                            && unsafe { cur.sub(7).cast::<u64>().read_unaligned() } == splat_s
                        {
                            cur = unsafe { cur.sub(8) };
                            run += 8;
                        }
                        while run < rem && unsafe { *cur } == sym {
                            cur = unsafe { cur.sub(1) };
                            run += 1;
                        }
                    } else {
                        let splat_w = u64::from_ne_bytes([write; 8]);
                        while run + 8 <= rem
                            && unsafe { cur.sub(7).cast::<u64>().read_unaligned() } == splat_s
                        {
                            unsafe { cur.sub(7).cast::<u64>().write_unaligned(splat_w) };
                            cur = unsafe { cur.sub(8) };
                            run += 8;
                        }
                        while run < rem && unsafe { *cur } == sym {
                            unsafe { *cur = write };
                            cur = unsafe { cur.sub(1) };
                            run += 1;
                        }
                    }
                    unsafe { *uses_ptr.add(idx) += run };
                    done += run;
                } else {
                    unsafe {
                        *uses_ptr.add(idx) += 1;
                        *cur = write;
                        cur = cur.offset(delta as isize);
                    }
                    soff = next_soff;
                    done += 1;
                }
            }
            self.head = unsafe { cur.offset_from(base_ptr) } as usize;
            self.steps += done;
            left -= done;
            if let Some(s) = stop {
                self.state = (soff / symbols) as u8;
                return s;
            }
        }
        self.state = (soff / symbols) as u8;
        Stop::Fuel
    }

    /// Bounds `[lo, hi)` in `tape` indices of the non-blank cells, widened to
    /// include the head; `lo == hi` only if the tape is blank and unvisited.
    pub fn span(&self) -> (usize, usize) {
        let lo = self.tape.iter().position(|&c| c != 0).unwrap_or(self.head);
        let hi = self
            .tape
            .iter()
            .rposition(|&c| c != 0)
            .map_or(self.head, |i| i + 1);
        (lo.min(self.head), hi.max(self.head + 1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::Outcome;
    use crate::reference;

    #[test]
    fn agrees_with_reference_on_known_machines() {
        let cases = [
            ("1RB1LB_1LA1RZ", 6u64),
            ("1RB1LB_1LA0LC_1RZ1LD_1RD0RA", 107),
            ("1RB2LA1RA1RA_1LB1LA3RB1RZ", 3_932_964),
        ];
        for (text, steps) in cases {
            let m = Machine::parse_standard(text).unwrap();
            let mut sim = Sim::new(&m, 0, &[], 0);
            assert_eq!(sim.run(10_000_000), Stop::Halted);
            assert_eq!(sim.steps, steps);
            let spec = reference::run(&m, 0, &[], 10_000_000);
            assert_eq!(spec.outcome, Outcome::Halt { steps });
            let cells: Vec<(i64, u8)> = sim
                .tape
                .iter()
                .enumerate()
                .filter(|(_, &c)| c != 0)
                .map(|(i, &c)| (i as i64 - sim.origin as i64, c))
                .collect();
            assert_eq!(cells, spec.nonzero_cells);
            assert_eq!(sim.head_pos(), spec.final_pos);
        }
    }

    #[test]
    fn fuel_and_checkpoints() {
        let m = Machine::parse_standard("1RB1LB_1LA0LC_1RZ1LD_1RD0RA").unwrap();
        let mut sim = Sim::new(&m, 0, &[], 0);
        assert_eq!(sim.run(50), Stop::Fuel);
        assert_eq!(sim.steps, 50);
        assert_eq!(sim.run(57), Stop::Halted);
        assert_eq!(sim.steps, 107);
        let mut sim = Sim::new(&m, 0, &[], 0);
        sim.flag(0, 0);
        assert_eq!(sim.run(1000), Stop::Checkpoint);
        assert_eq!(sim.steps, 1);
        assert_eq!(sim.uses.iter().sum::<u64>(), 1);
    }
}
