//! High-performance multi-tier Turing machine simulator, differential-tested
//! against `crate::reference`.
//!
//! Architecture:
//! - **Tier 1 (zero-alloc stack / chunked raw tape):** pre-packed 32-bit transition
//!   table (`write | dir_delta | next_row_offset`, with `0` as the halt sentinel),
//!   branchless pointer-stepping, and boundary-free inner chunks with zero per-step
//!   bounds checks or multiplications. Handles short runs directly on the stack.
//! - **Tier 2 (RLE macro-block zipper):** for longer runs, promotes the active
//!   tape window into a run-length-encoded zipper of `B`-cell blocks (`B` up to 12,
//!   so periods 1, 2, 3, 4, 6, 12 align cleanly) with a lazily-populated macro
//!   transition cache (sparse dirty-list reset), O(1) run-length glides across
//!   repeated/blank blocks, and O(period) exact resolution of in-block cycles via
//!   Brent's algorithm.

use std::cell::RefCell;
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicU64, Ordering};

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
    #[inline]
    pub fn halted(&self) -> bool {
        matches!(self.outcome, Outcome::Halt { .. })
    }

    #[inline]
    pub fn steps(&self) -> u64 {
        match self.outcome {
            Outcome::Halt { steps } | Outcome::Timeout { steps, .. } => steps,
        }
    }
}

/// Allocation-free run summary (omits materializing the full `nonzero_cells` list).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunSummary {
    pub outcome: Outcome,
    pub final_pos: i64,
    pub min_pos: i64,
    pub max_pos: i64,
    pub nonzero_count: u64,
}

impl RunSummary {
    #[inline]
    pub fn halted(&self) -> bool {
        matches!(self.outcome, Outcome::Halt { .. })
    }

    #[inline]
    pub fn steps(&self) -> u64 {
        match self.outcome {
            Outcome::Halt { steps } | Outcome::Timeout { steps, .. } => steps,
        }
    }
}

static NEXT_COMPILED_ID: AtomicU64 = AtomicU64::new(1);

/// Pre-compiled, immutable, `Send + Sync` transition table for fast repeated execution.
#[derive(Debug, Clone)]
pub struct CompiledMachine {
    id: u64,
    states: u8,
    symbols: u8,
    /// Packed transitions:
    /// - `0` => Halt
    /// - non-zero => `(next_row_offset << 16) | ((delta_i8 as u8) << 8) | write`
    ///   where `delta_i8` is `-1` (0xFF) or `+1` (0x01), so a Step is never `0`.
    table: Vec<u32>,
}

impl CompiledMachine {
    /// Compile a `Machine` into a packed branchless transition table.
    pub fn new(machine: &Machine) -> Self {
        let states = machine.states;
        let symbols = machine.symbols;
        assert!(states > 0 && symbols > 0, "states and symbols must be >= 1");
        let len = states as usize * symbols as usize;
        assert_eq!(machine.table.len(), len, "machine table length mismatch");
        let mut table = Vec::with_capacity(len);
        pack_actions_into(&machine.table, states, symbols, &mut table);
        Self {
            id: NEXT_COMPILED_ID.fetch_add(1, Ordering::Relaxed),
            states,
            symbols,
            table,
        }
    }

    #[inline]
    pub fn states(&self) -> u8 {
        self.states
    }

    #[inline]
    pub fn symbols(&self) -> u8 {
        self.symbols
    }

    /// Run this compiled machine from `start_state` on `input` for at most `max_steps`.
    pub fn run(&self, start_state: u8, input: &[u8], max_steps: u64) -> RunResult {
        with_tls_runner(|r| r.run(self, start_state, input, max_steps))
    }

    /// Run this compiled machine without allocating `nonzero_cells`.
    pub fn run_summary(&self, start_state: u8, input: &[u8], max_steps: u64) -> RunSummary {
        with_tls_runner(|r| r.run_summary(self, start_state, input, max_steps))
    }
}

/// Reusable per-thread execution workspace to avoid repeated heap allocations
/// when simulating many tapes or machines in a loop.
#[derive(Debug, Default)]
pub struct Runner {
    raw_tape: Vec<u8>,
    left: Vec<Run>,
    right: Vec<Run>,
    macro_table: Vec<u64>,
    dirty_indices: Vec<u32>,
    /// Cached table identity (`CompiledMachine::id` + `block_width`) so consecutive
    /// runs on the same `CompiledMachine` reuse lazily populated macro-block entries.
    cached_key: Option<(u64, usize)>,
}

impl Runner {
    pub fn new() -> Self {
        Self::default()
    }

    /// Clear any cached macro-block entries.
    pub fn clear_cache(&mut self) {
        self.reset_macro_table();
        self.cached_key = None;
    }

    #[inline]
    fn reset_macro_table(&mut self) {
        if self.dirty_indices.is_empty() {
            return;
        }
        if self.dirty_indices.len() * 4 >= self.macro_table.len() {
            self.macro_table.fill(0);
        } else {
            for &idx in &self.dirty_indices {
                self.macro_table[idx as usize] = 0;
            }
        }
        self.dirty_indices.clear();
    }

    /// Run `compiled` and return the complete `RunResult` (including `nonzero_cells`).
    pub fn run(
        &mut self,
        compiled: &CompiledMachine,
        start_state: u8,
        input: &[u8],
        max_steps: u64,
    ) -> RunResult {
        self.run_inner(
            &compiled.table,
            compiled.states,
            compiled.symbols,
            start_state,
            input,
            max_steps,
            Some(compiled.id),
            true,
        )
        .into_result()
    }

    /// Run `compiled` and return a lightweight `RunSummary` (no `nonzero_cells` allocation).
    pub fn run_summary(
        &mut self,
        compiled: &CompiledMachine,
        start_state: u8,
        input: &[u8],
        max_steps: u64,
    ) -> RunSummary {
        self.run_inner(
            &compiled.table,
            compiled.states,
            compiled.symbols,
            start_state,
            input,
            max_steps,
            Some(compiled.id),
            false,
        )
        .into_summary()
    }

    /// Run an uncompiled `Machine` reusing this runner's scratch buffers.
    pub fn run_machine(
        &mut self,
        machine: &Machine,
        start_state: u8,
        input: &[u8],
        max_steps: u64,
    ) -> RunResult {
        self.run_machine_inner(machine, start_state, input, max_steps, true)
            .into_result()
    }

    /// Run an uncompiled `Machine` without materializing `nonzero_cells`.
    pub fn run_machine_summary(
        &mut self,
        machine: &Machine,
        start_state: u8,
        input: &[u8],
        max_steps: u64,
    ) -> RunSummary {
        self.run_machine_inner(machine, start_state, input, max_steps, false)
            .into_summary()
    }

    fn run_machine_inner(
        &mut self,
        machine: &Machine,
        start_state: u8,
        input: &[u8],
        max_steps: u64,
        collect_cells: bool,
    ) -> RawOutput {
        let len = machine.states as usize * machine.symbols as usize;
        assert!(
            machine.states > 0 && machine.symbols > 0,
            "states and symbols must be >= 1"
        );
        assert_eq!(machine.table.len(), len, "machine table length mismatch");
        if len <= STACK_TABLE_MAX {
            let mut stack_table: [MaybeUninit<u32>; STACK_TABLE_MAX] =
                [const { MaybeUninit::uninit() }; STACK_TABLE_MAX];
            for (slot, &act) in stack_table[..len].iter_mut().zip(machine.table.iter()) {
                slot.write(pack_action(act, machine.states, machine.symbols));
            }
            // SAFETY: The first `len` elements were just initialized above.
            let table =
                unsafe { std::slice::from_raw_parts(stack_table.as_ptr().cast::<u32>(), len) };
            self.run_inner(
                table,
                machine.states,
                machine.symbols,
                start_state,
                input,
                max_steps,
                None,
                collect_cells,
            )
        } else {
            let mut heap_table = Vec::with_capacity(len);
            pack_actions_into(
                &machine.table,
                machine.states,
                machine.symbols,
                &mut heap_table,
            );
            self.run_inner(
                &heap_table,
                machine.states,
                machine.symbols,
                start_state,
                input,
                max_steps,
                None,
                collect_cells,
            )
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn run_inner(
        &mut self,
        table: &[u32],
        states: u8,
        symbols: u8,
        start_state: u8,
        input: &[u8],
        max_steps: u64,
        compiled_id: Option<u64>,
        collect_cells: bool,
    ) -> RawOutput {
        assert!(start_state < states, "start_state out of range");
        for &sym in input {
            assert!(sym < symbols, "input symbol out of range");
        }

        let init_max_pos = if input.is_empty() {
            0
        } else {
            (input.len() - 1) as i64
        };

        if max_steps == 0 {
            let (nonzero_cells, nonzero_count) = if collect_cells {
                collect_raw_nonzero(input, 0)
            } else {
                (Vec::new(), input.iter().filter(|&&s| s != 0).count() as u64)
            };
            return RawOutput {
                outcome: Outcome::Timeout {
                    steps: 0,
                    state: start_state,
                },
                final_pos: 0,
                min_pos: 0,
                max_pos: init_max_pos,
                nonzero_cells,
                nonzero_count,
            };
        }

        // Fast zero-allocation stack path for small inputs and short/warmup runs.
        let warmup_cap = if max_steps <= PROMOTE_THRESHOLD {
            max_steps
        } else {
            RAW_WARMUP_STEPS
        };

        if input.len() <= STACK_INPUT_MAX {
            let mut stack_tape = [0u8; STACK_TAPE_LEN];
            stack_tape[STACK_PAD_LEFT..STACK_PAD_LEFT + input.len()].copy_from_slice(input);
            let mut head = STACK_PAD_LEFT;
            let mut min_head = STACK_PAD_LEFT;
            let mut max_head = STACK_PAD_LEFT + init_max_pos as usize;
            let mut state_off = start_state as usize * symbols as usize;
            let origin = -(STACK_PAD_LEFT as i64);

            match step_raw_slice(
                &mut stack_tape,
                table,
                symbols,
                &mut head,
                &mut min_head,
                &mut max_head,
                &mut state_off,
                warmup_cap,
            ) {
                RawStepStop::Halted { steps_done } => {
                    return finish_raw_slice(
                        &stack_tape,
                        origin,
                        head,
                        min_head,
                        max_head,
                        Outcome::Halt { steps: steps_done },
                        collect_cells,
                    );
                }
                RawStepStop::Exhausted { steps_done } => {
                    let rem = max_steps - steps_done;
                    if rem == 0 {
                        let state = (state_off / symbols as usize) as u8;
                        return finish_raw_slice(
                            &stack_tape,
                            origin,
                            head,
                            min_head,
                            max_head,
                            Outcome::Timeout {
                                steps: max_steps,
                                state,
                            },
                            collect_cells,
                        );
                    }
                    // Promote to Tier 2 RLE macro-block engine.
                    return self.run_rle_from_slice(
                        &stack_tape,
                        origin,
                        head,
                        min_head,
                        max_head,
                        (state_off / symbols as usize) as u8,
                        steps_done,
                        rem,
                        max_steps,
                        table,
                        states,
                        symbols,
                        compiled_id,
                        collect_cells,
                    );
                }
                RawStepStop::HitBoundary { steps_done } => {
                    let rem = max_steps - steps_done;
                    if rem == 0 {
                        let state = (state_off / symbols as usize) as u8;
                        return finish_raw_slice(
                            &stack_tape,
                            origin,
                            head,
                            min_head,
                            max_head,
                            Outcome::Timeout {
                                steps: max_steps,
                                state,
                            },
                            collect_cells,
                        );
                    }
                    if rem >= PROMOTE_MIN_REM {
                        return self.run_rle_from_slice(
                            &stack_tape,
                            origin,
                            head,
                            min_head,
                            max_head,
                            (state_off / symbols as usize) as u8,
                            steps_done,
                            rem,
                            max_steps,
                            table,
                            states,
                            symbols,
                            compiled_id,
                            collect_cells,
                        );
                    }
                    // Small remainder after hitting stack boundary: finish on heap raw tape.
                    return self.finish_on_heap_raw(
                        &stack_tape[min_head..=max_head],
                        origin + min_head as i64,
                        head - min_head,
                        state_off,
                        steps_done,
                        rem,
                        max_steps,
                        table,
                        symbols,
                        collect_cells,
                    );
                }
            }
        }

        // Larger initial input (> STACK_INPUT_MAX): promote straight to RLE if long,
        // otherwise run on reusable heap raw tape.
        if max_steps >= PROMOTE_THRESHOLD {
            let max_head = init_max_pos as usize;
            return self.run_rle_from_slice(
                input,
                0,
                0,
                0,
                max_head,
                start_state,
                0,
                max_steps,
                max_steps,
                table,
                states,
                symbols,
                compiled_id,
                collect_cells,
            );
        }

        self.finish_on_heap_raw(
            input,
            0,
            0,
            start_state as usize * symbols as usize,
            0,
            max_steps,
            max_steps,
            table,
            symbols,
            collect_cells,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_on_heap_raw(
        &mut self,
        window: &[u8],
        window_origin: i64,
        rel_head: usize,
        mut state_off: usize,
        mut steps_done: u64,
        mut rem: u64,
        max_steps: u64,
        table: &[u32],
        symbols: u8,
        collect_cells: bool,
    ) -> RawOutput {
        let pad = 256usize;
        let needed = pad + window.len() + pad;
        self.raw_tape.clear();
        self.raw_tape.resize(needed, 0);
        self.raw_tape[pad..pad + window.len()].copy_from_slice(window);

        let mut origin = window_origin - pad as i64;
        let mut head = pad + rel_head;
        let mut min_head = pad;
        let mut max_head = pad + window.len().saturating_sub(1);

        loop {
            match step_raw_slice(
                &mut self.raw_tape,
                table,
                symbols,
                &mut head,
                &mut min_head,
                &mut max_head,
                &mut state_off,
                rem,
            ) {
                RawStepStop::Halted { steps_done: d } => {
                    return finish_raw_slice(
                        &self.raw_tape,
                        origin,
                        head,
                        min_head,
                        max_head,
                        Outcome::Halt {
                            steps: steps_done + d,
                        },
                        collect_cells,
                    );
                }
                RawStepStop::Exhausted { .. } => {
                    let state = (state_off / symbols as usize) as u8;
                    return finish_raw_slice(
                        &self.raw_tape,
                        origin,
                        head,
                        min_head,
                        max_head,
                        Outcome::Timeout {
                            steps: max_steps,
                            state,
                        },
                        collect_cells,
                    );
                }
                RawStepStop::HitBoundary { steps_done: d } => {
                    steps_done += d;
                    rem -= d;
                    if rem == 0 {
                        let state = (state_off / symbols as usize) as u8;
                        return finish_raw_slice(
                            &self.raw_tape,
                            origin,
                            head,
                            min_head,
                            max_head,
                            Outcome::Timeout {
                                steps: max_steps,
                                state,
                            },
                            collect_cells,
                        );
                    }
                    let old_len = self.raw_tape.len();
                    let grow = old_len.max(256);
                    if head == 0 {
                        self.raw_tape.resize(old_len + grow, 0);
                        self.raw_tape.copy_within(0..old_len, grow);
                        self.raw_tape[..grow].fill(0);
                        origin -= grow as i64;
                        head += grow;
                        min_head += grow;
                        max_head += grow;
                    } else {
                        self.raw_tape.resize(old_len + grow, 0);
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn run_rle_from_slice(
        &mut self,
        tape: &[u8],
        origin: i64,
        head: usize,
        min_head: usize,
        max_head: usize,
        mut state: u8,
        steps_already: u64,
        mut rem: u64,
        max_steps: u64,
        table: &[u32],
        states: u8,
        symbols: u8,
        compiled_id: Option<u64>,
        collect_cells: bool,
    ) -> RawOutput {
        let (b, num_blocks) = choose_block_geometry(states, symbols, rem);
        let total_entries = 2 * (states as usize) * num_blocks;

        let cache_hit = match (compiled_id, self.cached_key) {
            (Some(cid), Some((cached_cid, cached_b))) => cid == cached_cid && b == cached_b,
            _ => false,
        };
        if !cache_hit {
            self.reset_macro_table();
            if self.macro_table.len() < total_entries {
                self.macro_table.resize(total_entries, 0);
            }
            self.cached_key = compiled_id.map(|cid| (cid, b));
        }

        // Pack `[min_head..=max_head]` into RLE zipper aligned at `boundary_pos = head_pos`.
        let mut boundary_pos = origin + head as i64;
        let mut min_pos = origin + min_head as i64;
        let mut max_pos = origin + max_head as i64;

        self.left.clear();
        self.right.clear();

        // Pack right blocks: `[head ..= max_head]`, block 0 at top of `self.right`.
        let right_cells = max_head - head + 1;
        let nr = right_cells.div_ceil(b);
        for j in (0..nr).rev() {
            let base = head + j * b;
            let mut cells = [0u8; MAX_BLOCK_WIDTH];
            let avail = (max_head + 1).saturating_sub(base).min(b);
            cells[..avail].copy_from_slice(&tape[base..base + avail]);
            let blk = pack_block(&cells, b, symbols);
            push_run(&mut self.right, blk, 1);
        }

        // Pack left blocks: `[min_head .. head)`, block 0 (adjacent to head) at top of `self.left`.
        let left_cells = head - min_head;
        let nl = left_cells.div_ceil(b);
        for j in (0..nl).rev() {
            let base = head as isize - ((j + 1) * b) as isize;
            let mut cells = [0u8; MAX_BLOCK_WIDTH];
            for (c, slot) in cells.iter_mut().take(b).enumerate() {
                let idx = base + c as isize;
                if idx >= min_head as isize {
                    *slot = tape[idx as usize];
                }
            }
            let blk = pack_block(&cells, b, symbols);
            push_run(&mut self.left, blk, 1);
        }

        let mut side = Side::Left;
        let side_stride = (states as usize) * num_blocks;
        let b_i64 = b as i64;
        let max_safe_k_cap = (i64::MAX as u64) / (b as u64);
        let mut state_row = (state as usize) * num_blocks;

        let macro_ptr = self.macro_table.as_mut_ptr();

        // Hot RLE macro-block loop: stay inside the active side's inner loop
        // across consecutive sweeps instead of re-dispatching `side` each step.
        let exit_kind: u8 = 'outer: loop {
            // Side::Left loop (entering `self.right.last()` from its left edge).
            loop {
                if rem == 0 {
                    break 'outer EXIT_DONE;
                }
                let (blk, count_opt) = match self.right.last() {
                    Some(r) => (r.blk, Some(r.count)),
                    None => (0u16, None),
                };
                let idx = state_row + (blk as usize);
                // SAFETY: `state < states`, `blk < num_blocks`, `idx < side_stride < total_entries <= macro_table.len()`.
                let mut raw = unsafe { *macro_ptr.add(idx) };
                if raw == 0 {
                    raw = compute_macro_entry(table, symbols, b, Side::Left, state, blk);
                    unsafe { *macro_ptr.add(idx) = raw };
                    self.dirty_indices.push(idx as u32);
                }
                let steps = (raw as u32) as u64;
                let kind = ((raw >> 56) & 3) as u8;
                if kind >= KIND_HALT || rem < steps {
                    break 'outer kind;
                }
                let new_blk = (raw >> 32) as u16;
                let next_state = (raw >> 48) as u8;

                if kind == KIND_EXIT_RIGHT {
                    if next_state == state {
                        let k = match count_opt {
                            Some(c) => {
                                if c <= max_safe_k_cap && c.saturating_mul(steps) <= rem {
                                    self.right.pop();
                                    c
                                } else {
                                    let k = (rem / steps).min(max_safe_k_cap);
                                    pop_k(&mut self.right, k);
                                    k
                                }
                            }
                            None => (rem / steps).min(max_safe_k_cap),
                        };
                        push_run(&mut self.left, new_blk, k);
                        rem -= k * steps;
                        boundary_pos += (k as i64) * b_i64;
                        if boundary_pos > max_pos {
                            max_pos = boundary_pos;
                        }
                    } else {
                        if count_opt.is_some() {
                            pop_k(&mut self.right, 1);
                        }
                        push_run(&mut self.left, new_blk, 1);
                        rem -= steps;
                        boundary_pos += b_i64;
                        if boundary_pos > max_pos {
                            max_pos = boundary_pos;
                        }
                        state = next_state;
                        state_row = (state as usize) * num_blocks;
                    }
                } else {
                    // KIND_EXIT_LEFT: bounced back out left side of top of `right`.
                    let max_local = ((raw >> 58) & 63) as i64;
                    if new_blk != blk {
                        if count_opt.is_some() {
                            pop_k(&mut self.right, 1);
                        }
                        push_run(&mut self.right, new_blk, 1);
                    }
                    rem -= steps;
                    let reach_right = boundary_pos + max_local;
                    if reach_right > max_pos {
                        max_pos = reach_right;
                    }
                    let new_head = boundary_pos - 1;
                    if new_head < min_pos {
                        min_pos = new_head;
                    }
                    if next_state != state {
                        state = next_state;
                        state_row = (state as usize) * num_blocks;
                    }
                    side = Side::Right;
                    break;
                }
            }

            // Side::Right loop (entering `self.left.last()` from its right edge).
            loop {
                if rem == 0 {
                    break 'outer EXIT_DONE;
                }
                let (blk, count_opt) = match self.left.last() {
                    Some(r) => (r.blk, Some(r.count)),
                    None => (0u16, None),
                };
                let idx = side_stride + state_row + (blk as usize);
                // SAFETY: `state < states`, `blk < num_blocks`, `idx < total_entries <= macro_table.len()`.
                let mut raw = unsafe { *macro_ptr.add(idx) };
                if raw == 0 {
                    raw = compute_macro_entry(table, symbols, b, Side::Right, state, blk);
                    unsafe { *macro_ptr.add(idx) = raw };
                    self.dirty_indices.push(idx as u32);
                }
                let steps = (raw as u32) as u64;
                let kind = ((raw >> 56) & 3) as u8;
                if kind >= KIND_HALT || rem < steps {
                    break 'outer kind;
                }
                let new_blk = (raw >> 32) as u16;
                let next_state = (raw >> 48) as u8;

                if kind == KIND_EXIT_LEFT {
                    if next_state == state {
                        let k = match count_opt {
                            Some(c) => {
                                if c <= max_safe_k_cap && c.saturating_mul(steps) <= rem {
                                    self.left.pop();
                                    c
                                } else {
                                    let k = (rem / steps).min(max_safe_k_cap);
                                    pop_k(&mut self.left, k);
                                    k
                                }
                            }
                            None => (rem / steps).min(max_safe_k_cap),
                        };
                        push_run(&mut self.right, new_blk, k);
                        rem -= k * steps;
                        boundary_pos -= (k as i64) * b_i64;
                        let new_head = boundary_pos - 1;
                        if new_head < min_pos {
                            min_pos = new_head;
                        }
                    } else {
                        if count_opt.is_some() {
                            pop_k(&mut self.left, 1);
                        }
                        push_run(&mut self.right, new_blk, 1);
                        rem -= steps;
                        boundary_pos -= b_i64;
                        let new_head = boundary_pos - 1;
                        if new_head < min_pos {
                            min_pos = new_head;
                        }
                        state = next_state;
                        state_row = (state as usize) * num_blocks;
                    }
                } else {
                    // KIND_EXIT_RIGHT: bounced back out right side of top of `left`.
                    let min_local = ((raw >> 58) & 63) as i64;
                    if new_blk != blk {
                        if count_opt.is_some() {
                            pop_k(&mut self.left, 1);
                        }
                        push_run(&mut self.left, new_blk, 1);
                    }
                    rem -= steps;
                    let reach_left = boundary_pos - b_i64 + min_local;
                    if reach_left < min_pos {
                        min_pos = reach_left;
                    }
                    if boundary_pos > max_pos {
                        max_pos = boundary_pos;
                    }
                    if next_state != state {
                        state = next_state;
                        state_row = (state as usize) * num_blocks;
                    }
                    side = Side::Left;
                    break;
                }
            }
        };

        // Final block resolution (head is guaranteed never to leave the single active block).
        let (outcome, final_pos) = if exit_kind == EXIT_DONE {
            let pos = match side {
                Side::Left => boundary_pos,
                Side::Right => boundary_pos - 1,
            };
            (
                Outcome::Timeout {
                    steps: max_steps,
                    state,
                },
                pos,
            )
        } else {
            let (blk, stack_non_empty, block_origin, start_local) = match side {
                Side::Left => (
                    self.right.last().map_or(0, |r| r.blk),
                    !self.right.is_empty(),
                    boundary_pos,
                    0isize,
                ),
                Side::Right => (
                    self.left.last().map_or(0, |r| r.blk),
                    !self.left.is_empty(),
                    boundary_pos - b_i64,
                    (b - 1) as isize,
                ),
            };

            let mut cells = [0u8; MAX_BLOCK_WIDTH];
            unpack_block(blk, b, symbols, &mut cells);

            let (outcome, final_local) = if exit_kind == KIND_INTERNAL_LOOP {
                let (end_state, end_local) = resolve_internal_loop(
                    table,
                    symbols,
                    b,
                    &mut cells,
                    start_local,
                    state,
                    rem,
                    block_origin,
                    &mut min_pos,
                    &mut max_pos,
                );
                (
                    Outcome::Timeout {
                        steps: max_steps,
                        state: end_state,
                    },
                    end_local,
                )
            } else {
                // Either KIND_HALT or rem < steps: exact single-step inside `cells[0..b]`.
                let mut local = start_local;
                let mut state_off = state as usize * symbols as usize;
                let mut halted_at: Option<u64> = None;
                let base_steps = max_steps - rem;
                debug_assert!(base_steps >= steps_already);
                for s in 1..=rem {
                    debug_assert!(local >= 0 && local < b as isize);
                    let sym = cells[local as usize] as usize;
                    let entry = table[state_off + sym];
                    if entry == 0 {
                        halted_at = Some(base_steps + s);
                        break;
                    }
                    cells[local as usize] = entry as u8;
                    let delta = ((entry >> 8) as i8) as isize;
                    local += delta;
                    state_off = (entry >> 16) as usize;
                    let abs_pos = block_origin + local as i64;
                    if abs_pos < min_pos {
                        min_pos = abs_pos;
                    }
                    if abs_pos > max_pos {
                        max_pos = abs_pos;
                    }
                }
                match halted_at {
                    Some(steps) => (Outcome::Halt { steps }, local),
                    None => (
                        Outcome::Timeout {
                            steps: max_steps,
                            state: (state_off / symbols as usize) as u8,
                        },
                        local,
                    ),
                }
            };

            let final_blk = pack_block(&cells, b, symbols);
            if final_blk != blk {
                match side {
                    Side::Left => {
                        if stack_non_empty {
                            pop_k(&mut self.right, 1);
                        }
                        push_run(&mut self.right, final_blk, 1);
                    }
                    Side::Right => {
                        if stack_non_empty {
                            pop_k(&mut self.left, 1);
                        }
                        push_run(&mut self.left, final_blk, 1);
                    }
                }
            }

            (outcome, block_origin + final_local as i64)
        };

        let (nonzero_cells, nonzero_count) = collect_rle_nonzero(
            &self.left,
            &self.right,
            boundary_pos,
            b,
            symbols,
            collect_cells,
        );

        RawOutput {
            outcome,
            final_pos,
            min_pos,
            max_pos,
            nonzero_cells,
            nonzero_count,
        }
    }
}

thread_local! {
    static TLS_RUNNER: RefCell<Runner> = RefCell::new(Runner::new());
}

#[inline]
fn with_tls_runner<R>(f: impl FnOnce(&mut Runner) -> R) -> R {
    TLS_RUNNER.with(|cell| {
        if let Ok(mut guard) = cell.try_borrow_mut() {
            f(&mut guard)
        } else {
            let mut fallback = Runner::new();
            f(&mut fallback)
        }
    })
}

/// Run `machine` from `start_state` on finite `input` placed at `0..input.len()`,
/// head initially at `0`, for at most `max_steps` transitions.
pub fn run(machine: &Machine, start_state: u8, input: &[u8], max_steps: u64) -> RunResult {
    with_tls_runner(|r| r.run_machine(machine, start_state, input, max_steps))
}

/// Run `machine` without allocating `nonzero_cells` (faster for batch search/fuzzing).
pub fn run_summary(machine: &Machine, start_state: u8, input: &[u8], max_steps: u64) -> RunSummary {
    with_tls_runner(|r| r.run_machine_summary(machine, start_state, input, max_steps))
}

// ---------------------------------------------------------------------------
// Constants & internal helpers
// ---------------------------------------------------------------------------

const STACK_TABLE_MAX: usize = 256;
const STACK_TAPE_LEN: usize = 256;
const STACK_PAD_LEFT: usize = 64;
const STACK_INPUT_MAX: usize = 128;

/// Short runs stay purely in Tier 1 (zero heap allocation); longer runs warm up
/// briefly on the stack before promoting to Tier 2 RLE macro-blocks.
const RAW_WARMUP_STEPS: u64 = 256;
const PROMOTE_THRESHOLD: u64 = 1_024;
const PROMOTE_MIN_REM: u64 = 512;

const MAX_BLOCK_WIDTH: usize = 12;
const MAX_MACRO_ENTRIES: usize = 131_072; // 1 MiB max table (131,072 * 8 bytes)
const MACRO_FAST_LIMIT: u32 = 4_096;

const KIND_EXIT_LEFT: u8 = 0;
const KIND_EXIT_RIGHT: u8 = 1;
const KIND_HALT: u8 = 2;
const KIND_INTERNAL_LOOP: u8 = 3;
const EXIT_DONE: u8 = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Side {
    Left,
    Right,
}

#[derive(Debug, Clone, Copy)]
struct Run {
    blk: u16,
    count: u64,
}

struct RawOutput {
    outcome: Outcome,
    final_pos: i64,
    min_pos: i64,
    max_pos: i64,
    nonzero_cells: Vec<(i64, u8)>,
    nonzero_count: u64,
}

impl RawOutput {
    #[inline]
    fn into_result(self) -> RunResult {
        RunResult {
            outcome: self.outcome,
            final_pos: self.final_pos,
            min_pos: self.min_pos,
            max_pos: self.max_pos,
            nonzero_cells: self.nonzero_cells,
        }
    }

    #[inline]
    fn into_summary(self) -> RunSummary {
        RunSummary {
            outcome: self.outcome,
            final_pos: self.final_pos,
            min_pos: self.min_pos,
            max_pos: self.max_pos,
            nonzero_count: self.nonzero_count,
        }
    }
}

#[inline(always)]
fn pack_action(act: Action, states: u8, symbols: u8) -> u32 {
    match act {
        Action::Halt => 0,
        Action::Step { write, dir, next } => {
            assert!(write < symbols, "transition write symbol out of range");
            assert!(next < states, "transition next state out of range");
            let delta_byte: u8 = match dir {
                Dir::Left => 0xFF,
                Dir::Right => 0x01,
            };
            let next_off = (next as u32) * (symbols as u32);
            (next_off << 16) | ((delta_byte as u32) << 8) | (write as u32)
        }
    }
}

fn pack_actions_into(src: &[Action], states: u8, symbols: u8, dst: &mut Vec<u32>) {
    for &act in src {
        dst.push(pack_action(act, states, symbols));
    }
}

enum RawStepStop {
    Halted { steps_done: u64 },
    Exhausted { steps_done: u64 },
    HitBoundary { steps_done: u64 },
}

/// Boundary-free chunked raw step loop over a contiguous tape slice using
/// direct pointer stepping (`*cur`, `cur = cur.offset(delta)`).
///
/// Safety invariants maintained:
/// - `tape.len() >= 3`, `tape_ptr < cur < end_ptr` whenever entering a chunk.
/// - Every cell in `tape` is `< symbols`, every `next_off` in `table` is `< table.len()`,
///   so `state_off + sym < table.len()`.
#[inline]
#[allow(clippy::too_many_arguments)]
fn step_raw_slice(
    tape: &mut [u8],
    table: &[u32],
    symbols: u8,
    head: &mut usize,
    min_head: &mut usize,
    max_head: &mut usize,
    state_off: &mut usize,
    max_steps: u64,
) -> RawStepStop {
    let len = tape.len();
    debug_assert!(len >= 3);
    let base_ptr = tape.as_mut_ptr();
    let end_ptr = unsafe { base_ptr.add(len - 1) };
    let table_ptr = table.as_ptr();

    let mut cur = unsafe { base_ptr.add(*head) };
    let mut mn = unsafe { base_ptr.add(*min_head) };
    let mut mx = unsafe { base_ptr.add(*max_head) };
    let mut soff = *state_off;
    let mut done: u64 = 0;

    if cfg!(target_endian = "little") && symbols == 2 {
        // Binary fast path: load BOTH transitions for `soff` (sym=0 and sym=1)
        // in parallel with `*cur`, cutting the serial load-to-use dependency
        // chain from two dependent L1 loads down to one load + `csel`.
        while done < max_steps {
            if cur == base_ptr || cur == end_ptr {
                *head = unsafe { cur.offset_from(base_ptr) } as usize;
                *min_head = unsafe { mn.offset_from(base_ptr) } as usize;
                *max_head = unsafe { mx.offset_from(base_ptr) } as usize;
                *state_off = soff;
                return RawStepStop::HitBoundary { steps_done: done };
            }
            let rem = max_steps - done;
            let dist_l = unsafe { cur.offset_from(base_ptr) } as u64;
            let dist_r = unsafe { end_ptr.offset_from(cur) } as u64;
            let safe = rem.min(dist_l).min(dist_r);
            debug_assert!(safe >= 1);

            for i in 0..safe {
                // SAFETY: `soff` is even and `< table.len()`, so `soff..soff+2` (8 bytes)
                // is in-bounds; `base_ptr < cur < end_ptr`.
                let (sym, pair) = unsafe {
                    (
                        *cur as u32,
                        table_ptr.add(soff).cast::<u64>().read_unaligned(),
                    )
                };
                // Branchless select: `sym == 0` -> low 32 bits, `sym == 1` -> high 32 bits.
                let entry = (pair >> (sym << 5)) as u32;
                if entry == 0 {
                    *head = unsafe { cur.offset_from(base_ptr) } as usize;
                    *min_head = unsafe { mn.offset_from(base_ptr) } as usize;
                    *max_head = unsafe { mx.offset_from(base_ptr) } as usize;
                    *state_off = soff;
                    return RawStepStop::Halted {
                        steps_done: done + i + 1,
                    };
                }
                unsafe {
                    *cur = entry as u8;
                    let delta = ((entry >> 8) as i8) as isize;
                    cur = cur.offset(delta);
                }
                soff = (entry >> 16) as usize;
                if cur < mn {
                    mn = cur;
                }
                if cur > mx {
                    mx = cur;
                }
            }
            done += safe;
        }
    } else {
        while done < max_steps {
            if cur == base_ptr || cur == end_ptr {
                *head = unsafe { cur.offset_from(base_ptr) } as usize;
                *min_head = unsafe { mn.offset_from(base_ptr) } as usize;
                *max_head = unsafe { mx.offset_from(base_ptr) } as usize;
                *state_off = soff;
                return RawStepStop::HitBoundary { steps_done: done };
            }
            let rem = max_steps - done;
            let dist_l = unsafe { cur.offset_from(base_ptr) } as u64;
            let dist_r = unsafe { end_ptr.offset_from(cur) } as u64;
            let safe = rem.min(dist_l).min(dist_r);
            debug_assert!(safe >= 1);

            for i in 0..safe {
                // SAFETY: At iteration `i < safe <= min(dist_l, dist_r)`,
                // `base_ptr < cur < end_ptr`, so `*cur` is strictly in-bounds.
                let sym = unsafe { *cur } as usize;
                // SAFETY: `soff` is a validated state row offset and `sym < symbols`.
                let entry = unsafe { *table_ptr.add(soff + sym) };
                if entry == 0 {
                    *head = unsafe { cur.offset_from(base_ptr) } as usize;
                    *min_head = unsafe { mn.offset_from(base_ptr) } as usize;
                    *max_head = unsafe { mx.offset_from(base_ptr) } as usize;
                    *state_off = soff;
                    return RawStepStop::Halted {
                        steps_done: done + i + 1,
                    };
                }
                unsafe {
                    *cur = entry as u8;
                    let delta = ((entry >> 8) as i8) as isize;
                    cur = cur.offset(delta);
                }
                soff = (entry >> 16) as usize;
                if cur < mn {
                    mn = cur;
                }
                if cur > mx {
                    mx = cur;
                }
            }
            done += safe;
        }
    }

    *head = unsafe { cur.offset_from(base_ptr) } as usize;
    *min_head = unsafe { mn.offset_from(base_ptr) } as usize;
    *max_head = unsafe { mx.offset_from(base_ptr) } as usize;
    *state_off = soff;
    RawStepStop::Exhausted { steps_done: done }
}

#[inline]
fn collect_raw_nonzero(slice: &[u8], base_pos: i64) -> (Vec<(i64, u8)>, u64) {
    let mut count = 0usize;
    for &v in slice {
        count += usize::from(v != 0);
    }
    if count == 0 {
        return (Vec::new(), 0);
    }
    let mut out: Vec<(i64, u8)> = Vec::with_capacity(count);
    let mut dst = out.as_mut_ptr();
    for (i, &v) in slice.iter().enumerate() {
        if v != 0 {
            // SAFETY: Exact `count` elements are written into capacity `count`.
            unsafe {
                dst.write((base_pos + i as i64, v));
                dst = dst.add(1);
            }
        }
    }
    // SAFETY: Exactly `count` elements were initialized above.
    unsafe { out.set_len(count) };
    (out, count as u64)
}

fn finish_raw_slice(
    tape: &[u8],
    origin: i64,
    head: usize,
    min_head: usize,
    max_head: usize,
    outcome: Outcome,
    collect_cells: bool,
) -> RawOutput {
    let slice = &tape[min_head..=max_head];
    let base_pos = origin + min_head as i64;
    let (nonzero_cells, nonzero_count) = if collect_cells {
        collect_raw_nonzero(slice, base_pos)
    } else {
        let mut count = 0u64;
        for &v in slice {
            count += u64::from(v != 0);
        }
        (Vec::new(), count)
    };
    RawOutput {
        outcome,
        final_pos: origin + head as i64,
        min_pos: base_pos,
        max_pos: origin + max_head as i64,
        nonzero_cells,
        nonzero_count,
    }
}

/// Choose macro-block width `B` (`1..=12`) and `num_blocks = symbols^B` so that
/// periods 1, 2, 3, 4, 6, 12 divide `B` when possible and table size stays `<= 1 MiB`.
#[inline]
fn choose_block_geometry(states: u8, symbols: u8, rem: u64) -> (usize, usize) {
    let m = states as usize;
    let n = symbols as usize;
    if n <= 1 {
        return (1, 1);
    }
    let preferred_b: usize = match n {
        2 => {
            if rem >= 32_768 {
                12
            } else {
                6
            }
        }
        3 => {
            if rem >= 16_384 {
                6
            } else {
                4
            }
        }
        4 => {
            if rem >= 32_768 {
                6
            } else {
                4
            }
        }
        5 => {
            if rem >= 16_384 {
                4
            } else {
                3
            }
        }
        6 => {
            if rem >= 32_768 {
                4
            } else {
                3
            }
        }
        7..=12 => {
            if rem >= 32_768 {
                3
            } else {
                2
            }
        }
        13..=64 => 2,
        _ => 1,
    };

    let mut b = preferred_b;
    while b > 1 {
        if let Some(nb) = n.checked_pow(b as u32) {
            if nb <= 4096 && 2usize.saturating_mul(m).saturating_mul(nb) <= MAX_MACRO_ENTRIES {
                return (b, nb);
            }
        }
        b -= 1;
    }
    (1, n)
}

#[inline(always)]
fn pack_block(cells: &[u8; MAX_BLOCK_WIDTH], b: usize, symbols: u8) -> u16 {
    match symbols {
        2 => {
            let mut acc = 0u16;
            for (i, &c) in cells.iter().take(b).enumerate() {
                acc |= (c as u16) << i;
            }
            acc
        }
        4 => {
            let mut acc = 0u16;
            for (i, &c) in cells.iter().take(b).enumerate() {
                acc |= (c as u16) << (2 * i);
            }
            acc
        }
        _ => {
            let n = symbols as u16;
            let mut acc = 0u16;
            for &c in cells.iter().take(b).rev() {
                acc = acc * n + c as u16;
            }
            acc
        }
    }
}

#[inline(always)]
fn unpack_block(mut blk: u16, b: usize, symbols: u8, cells: &mut [u8; MAX_BLOCK_WIDTH]) {
    match symbols {
        2 => {
            for slot in cells.iter_mut().take(b) {
                *slot = (blk & 1) as u8;
                blk >>= 1;
            }
        }
        4 => {
            for slot in cells.iter_mut().take(b) {
                *slot = (blk & 3) as u8;
                blk >>= 2;
            }
        }
        _ => {
            let n = symbols as u16;
            for slot in cells.iter_mut().take(b) {
                *slot = (blk % n) as u8;
                blk /= n;
            }
        }
    }
}

#[inline(always)]
fn encode_macro_entry(
    steps: u32,
    new_blk: u16,
    next_state: u8,
    kind: u8,
    local_extreme: u8,
) -> u64 {
    debug_assert!(steps >= 1);
    (steps as u64)
        | ((new_blk as u64) << 32)
        | ((next_state as u64) << 48)
        | (((kind & 3) as u64) << 56)
        | (((local_extreme & 63) as u64) << 58)
}

/// Lazily simulate one `B`-cell block transition from `(side, state, blk)`.
/// Uses Brent's cycle detection if a block does not exit within `MACRO_FAST_LIMIT` steps.
#[cold]
fn compute_macro_entry(
    table: &[u32],
    symbols: u8,
    b: usize,
    side: Side,
    state: u8,
    blk: u16,
) -> u64 {
    let mut cells = [0u8; MAX_BLOCK_WIDTH];
    unpack_block(blk, b, symbols, &mut cells);

    let mut local: isize = match side {
        Side::Left => 0,
        Side::Right => (b - 1) as isize,
    };
    let mut min_local = local;
    let mut max_local = local;
    let mut state_off = state as usize * symbols as usize;
    let mut steps: u32 = 0;
    let b_isize = b as isize;
    let syms_usize = symbols as usize;

    // Fast path: 99.99% of exiting blocks finish in a handful of steps.
    for _ in 0..MACRO_FAST_LIMIT {
        let sym = cells[local as usize] as usize;
        let entry = table[state_off + sym];
        steps += 1;
        if entry == 0 {
            return encode_macro_entry(steps, 0, 0, KIND_HALT, 0);
        }
        cells[local as usize] = entry as u8;
        let delta = ((entry >> 8) as i8) as isize;
        local += delta;
        state_off = (entry >> 16) as usize;
        if local < 0 {
            let new_blk = pack_block(&cells, b, symbols);
            let next_state = (state_off / syms_usize) as u8;
            return encode_macro_entry(steps, new_blk, next_state, KIND_EXIT_LEFT, max_local as u8);
        }
        if local >= b_isize {
            let new_blk = pack_block(&cells, b, symbols);
            let next_state = (state_off / syms_usize) as u8;
            return encode_macro_entry(
                steps,
                new_blk,
                next_state,
                KIND_EXIT_RIGHT,
                min_local as u8,
            );
        }
        if local < min_local {
            min_local = local;
        }
        if local > max_local {
            max_local = local;
        }
    }

    // Slow path: Brent's cycle detection inside the finite block state space.
    let mut tortoise = (
        local as u8,
        state_off as u16,
        pack_block(&cells, b, symbols),
    );
    let mut power: u32 = 1;
    let mut lam: u32 = 0;

    loop {
        let sym = cells[local as usize] as usize;
        let entry = table[state_off + sym];
        steps += 1;
        if entry == 0 {
            return encode_macro_entry(steps, 0, 0, KIND_HALT, 0);
        }
        cells[local as usize] = entry as u8;
        let delta = ((entry >> 8) as i8) as isize;
        local += delta;
        state_off = (entry >> 16) as usize;
        if local < 0 {
            let new_blk = pack_block(&cells, b, symbols);
            let next_state = (state_off / syms_usize) as u8;
            return encode_macro_entry(steps, new_blk, next_state, KIND_EXIT_LEFT, max_local as u8);
        }
        if local >= b_isize {
            let new_blk = pack_block(&cells, b, symbols);
            let next_state = (state_off / syms_usize) as u8;
            return encode_macro_entry(
                steps,
                new_blk,
                next_state,
                KIND_EXIT_RIGHT,
                min_local as u8,
            );
        }
        if local < min_local {
            min_local = local;
        }
        if local > max_local {
            max_local = local;
        }
        lam += 1;
        let cur = (
            local as u8,
            state_off as u16,
            pack_block(&cells, b, symbols),
        );
        if cur == tortoise {
            return encode_macro_entry(1, 0, 0, KIND_INTERNAL_LOOP, 0);
        }
        if lam == power {
            tortoise = cur;
            power <<= 1;
            lam = 0;
        }
    }
}

/// Resolve an internal loop inside a single `B`-cell block in `O(preperiod + period)` time
/// for arbitrary `rem`, updating `cells`, `min_pos`, and `max_pos` with exact semantics.
#[cold]
#[allow(clippy::too_many_arguments)]
fn resolve_internal_loop(
    table: &[u32],
    symbols: u8,
    b: usize,
    cells: &mut [u8; MAX_BLOCK_WIDTH],
    start_local: isize,
    start_state: u8,
    rem: u64,
    block_origin: i64,
    min_pos: &mut i64,
    max_pos: &mut i64,
) -> (u8, isize) {
    let syms_usize = symbols as usize;
    let init_cells = *cells;
    let init_soff = start_state as usize * syms_usize;

    let step_one = |c: &mut [u8; MAX_BLOCK_WIDTH], loc: &mut isize, soff: &mut usize| {
        let sym = c[*loc as usize] as usize;
        let entry = table[*soff + sym];
        debug_assert!(entry != 0);
        c[*loc as usize] = entry as u8;
        *loc += ((entry >> 8) as i8) as isize;
        *soff = (entry >> 16) as usize;
        debug_assert!(*loc >= 0 && *loc < b as isize);
    };

    // 1. Find exact period via Brent's algorithm.
    let mut cur_cells = init_cells;
    let mut cur_loc = start_local;
    let mut cur_soff = init_soff;
    let mut tortoise = (
        cur_loc as u8,
        cur_soff as u16,
        pack_block(&cur_cells, b, symbols),
    );
    let mut power: u64 = 1;
    let mut period: u64 = 0;
    loop {
        step_one(&mut cur_cells, &mut cur_loc, &mut cur_soff);
        period += 1;
        let cur = (
            cur_loc as u8,
            cur_soff as u16,
            pack_block(&cur_cells, b, symbols),
        );
        if cur == tortoise {
            break;
        }
        if period == power {
            tortoise = cur;
            power <<= 1;
            period = 0;
        }
    }

    // 2. Find exact preperiod `mu`.
    let mut t_cells = init_cells;
    let mut t_loc = start_local;
    let mut t_soff = init_soff;
    let mut h_cells = init_cells;
    let mut h_loc = start_local;
    let mut h_soff = init_soff;
    for _ in 0..period {
        step_one(&mut h_cells, &mut h_loc, &mut h_soff);
    }
    let mut preperiod: u64 = 0;
    while (t_loc, t_soff, t_cells) != (h_loc, h_soff, h_cells) {
        step_one(&mut t_cells, &mut t_loc, &mut t_soff);
        step_one(&mut h_cells, &mut h_loc, &mut h_soff);
        preperiod += 1;
    }

    // 3. Replay exact minimal number of steps needed to capture full `min_pos`/`max_pos`
    //    and exact final state/tape at `rem`.
    let replay_steps = if rem <= preperiod {
        rem
    } else {
        let after = rem - preperiod;
        if after >= period {
            preperiod + period + ((after - period) % period)
        } else {
            rem
        }
    };

    let mut loc = start_local;
    let mut soff = init_soff;
    for _ in 0..replay_steps {
        step_one(cells, &mut loc, &mut soff);
        let abs_pos = block_origin + loc as i64;
        if abs_pos < *min_pos {
            *min_pos = abs_pos;
        }
        if abs_pos > *max_pos {
            *max_pos = abs_pos;
        }
    }

    ((soff / syms_usize) as u8, loc)
}

#[inline(always)]
fn push_run(stack: &mut Vec<Run>, blk: u16, count: u64) {
    if count == 0 {
        return;
    }
    if let Some(top) = stack.last_mut() {
        if top.blk == blk {
            top.count += count;
            return;
        }
    } else if blk == 0 {
        return;
    }
    stack.push(Run { blk, count });
}

#[inline(always)]
fn pop_k(stack: &mut Vec<Run>, k: u64) {
    if let Some(top) = stack.last_mut() {
        debug_assert!(top.count >= k);
        top.count -= k;
        if top.count == 0 {
            stack.pop();
        }
    }
}

#[inline]
fn block_nonzero_count(blk: u16, b: usize, symbols: u8) -> u64 {
    if blk == 0 {
        return 0;
    }
    if symbols == 2 {
        return blk.count_ones() as u64;
    }
    let mut cells = [0u8; MAX_BLOCK_WIDTH];
    unpack_block(blk, b, symbols, &mut cells);
    let mut c = 0u64;
    for &v in cells.iter().take(b) {
        c += u64::from(v != 0);
    }
    c
}

fn collect_rle_nonzero(
    left: &[Run],
    right: &[Run],
    boundary_pos: i64,
    b: usize,
    symbols: u8,
    collect_cells: bool,
) -> (Vec<(i64, u8)>, u64) {
    let mut total_nonzero: u64 = 0;
    let mut total_left_blocks: u64 = 0;
    for r in left {
        total_left_blocks += r.count;
        total_nonzero += r.count * block_nonzero_count(r.blk, b, symbols);
    }
    for r in right {
        total_nonzero += r.count * block_nonzero_count(r.blk, b, symbols);
    }
    if !collect_cells || total_nonzero == 0 {
        return (Vec::new(), total_nonzero);
    }

    let b_i64 = b as i64;
    let cap = total_nonzero as usize;
    let mut out: Vec<(i64, u8)> = Vec::with_capacity(cap);
    let mut dst = out.as_mut_ptr();
    let mut pos = boundary_pos - (total_left_blocks as i64) * b_i64;
    let mut cells = [0u8; MAX_BLOCK_WIDTH];
    let mut nz_offsets = [(0i64, 0u8); MAX_BLOCK_WIDTH];

    // SAFETY: We pre-computed `total_nonzero` identically across `left` and `right`,
    // so `dst` advances by exactly `cap` elements within `out`'s allocated buffer.
    let emit_run = |dst: &mut *mut (i64, u8),
                    pos: &mut i64,
                    r: Run,
                    cells: &mut [u8; MAX_BLOCK_WIDTH],
                    nz_offsets: &mut [(i64, u8); MAX_BLOCK_WIDTH]| {
        if r.blk == 0 {
            *pos += (r.count as i64) * b_i64;
            return;
        }
        unpack_block(r.blk, b, symbols, cells);
        let mut nz_len = 0usize;
        for (i, &v) in cells.iter().take(b).enumerate() {
            if v != 0 {
                nz_offsets[nz_len] = (i as i64, v);
                nz_len += 1;
            }
        }
        let mut p = *pos;
        let mut d = *dst;
        match nz_len {
            1 => {
                let (off, sym) = nz_offsets[0];
                for _ in 0..r.count {
                    unsafe {
                        d.write((p + off, sym));
                        d = d.add(1);
                    }
                    p += b_i64;
                }
            }
            2 => {
                let (o0, s0) = nz_offsets[0];
                let (o1, s1) = nz_offsets[1];
                for _ in 0..r.count {
                    unsafe {
                        d.write((p + o0, s0));
                        d.add(1).write((p + o1, s1));
                        d = d.add(2);
                    }
                    p += b_i64;
                }
            }
            3 => {
                let (o0, s0) = nz_offsets[0];
                let (o1, s1) = nz_offsets[1];
                let (o2, s2) = nz_offsets[2];
                for _ in 0..r.count {
                    unsafe {
                        d.write((p + o0, s0));
                        d.add(1).write((p + o1, s1));
                        d.add(2).write((p + o2, s2));
                        d = d.add(3);
                    }
                    p += b_i64;
                }
            }
            4 => {
                let (o0, s0) = nz_offsets[0];
                let (o1, s1) = nz_offsets[1];
                let (o2, s2) = nz_offsets[2];
                let (o3, s3) = nz_offsets[3];
                for _ in 0..r.count {
                    unsafe {
                        d.write((p + o0, s0));
                        d.add(1).write((p + o1, s1));
                        d.add(2).write((p + o2, s2));
                        d.add(3).write((p + o3, s3));
                        d = d.add(4);
                    }
                    p += b_i64;
                }
            }
            _ => {
                let pairs = &nz_offsets[..nz_len];
                for _ in 0..r.count {
                    for &(off, sym) in pairs {
                        unsafe {
                            d.write((p + off, sym));
                            d = d.add(1);
                        }
                    }
                    p += b_i64;
                }
            }
        }
        *dst = d;
        *pos = p;
    };

    for &r in left {
        emit_run(&mut dst, &mut pos, r, &mut cells, &mut nz_offsets);
    }
    debug_assert_eq!(pos, boundary_pos);
    for &r in right.iter().rev() {
        emit_run(&mut dst, &mut pos, r, &mut cells, &mut nz_offsets);
    }

    debug_assert_eq!(unsafe { dst.offset_from(out.as_ptr()) } as usize, cap);
    // SAFETY: Exactly `cap` elements were written sequentially starting at `out.as_mut_ptr()`.
    unsafe { out.set_len(cap) };
    (out, total_nonzero)
}
