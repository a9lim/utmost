# Lean lane for the `(4, 3)` unary `3x+1` machine

`1LD0RB0RZ_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB`, target
`lean/Decidability/Collatz/M4N3.lean`, namespace `Decidability.Collatz.M4N3`.
Started 2026-12-26. Account of the machine: `decidability/collatz-unary.md`,
section "`(4, 3)`".

## Log

- Read `AGENTS.md`, `collatz-unary.md`, `M7N2.lean`, `M5N3.lean`, `M2N8.lean`,
  `Ternary.lean`, `Utmost/TM.lean`, `Utmost/Sweep.lean`. Plan: import
  `Ternary` (which brings `M7N2`), reuse `ReachesPos`, the `step_at*_any_*`
  lemmas, `T`, `collatz`, `reaches_one_iff`, `halts_iff_of_rounds`. `Rep` as
  in `M2N8`: a form, or the value 1 and a halted configuration.
- Machine emitted with `cargo run --release -- lean '<spec>'` (the emitter
  prints the halting entry as `---`; the posted string has `0RZ` there, same
  action). Worked the rules again by hand with every cell of the tape
  written out (which cells are written zeros, which lie past the end) before
  writing Lean. Forms kept: `cS n zl zr` (the start) and
  `cQ z zl zr = 1 0^z [C] 0`; the `E` and `W` forms of `collatz-unary.md` are
  not forms of `Rep`, only intermediate tapes inside `Q_even` and `Q_odd`.
- First full draft of `lean/Decidability/Collatz/M4N3.lean` written in one
  pass: table lemmas, `sweepC`, `fill`, `fill_odd`, `turn_even`, `turn_odd`,
  `halve_step`, `halve`, `halve_end`, `halve_halt`, `triple_step`, `triple`,
  `triple_end`, `start_big`, `start_one`, forms, `Q_zero`, `Q_even`, `Q_odd`,
  `Rep`, `Q_next`, `halts_iff_of_rep`, `halts_iff`, `halts_iff_collatz`, and
  the kernel runs for `n = 1 … 9`.
- Build 1: one error, in `start_one` (`⟨1, step_atL_halt … _ _⟩` could not
  infer the lists through `run machine 1`); gave them explicitly.
- Build 2: `lake build Decidability.Collatz.M4N3` succeeds. Left: axiom
  audit, a check for warnings, a second read of the statements.
- Audit (scratch file outside the repo, `lake env lean`):
  `#print axioms halts_iff_collatz` gives `[propext, Quot.sound]`; no
  `sorry`, no `native_decide`, no `Classical.choice`, no warnings. The
  machine literal in the file is byte-identical to the emitter's output.
  `decide +kernel` checks the halting step for `n = 1 … 9`
  (4, 8, 119, 21, 106, 145, 1805, 64, 2059); a negative test in the scratch
  file (`haltsAt 3 118`, `haltsAt 3 120`) fails as it should. For the record,
  `#eval` gives 170, 1722, 234 for `n = 10, 11, 12` (not pinned in the file,
  not cross-checked against the Python).
- Module doc reworded (the two forms, and that `cS n` goes to `cQ (n - 2)`
  holding the same value). Rebuilt: clean. 460 lines.

## State: done

`lean/Decidability/Collatz/M4N3.lean` builds with
`cd lean && lake build Decidability.Collatz.M4N3`. Headline:

    theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
        HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔
          ∃ k, iter collatz k n = 1

Not done, on purpose (the brief): the module is not imported from
`lean/Decidability.lean`, and `README.md`, `docs/STATUS.md` and
`collatz-unary.md` are untouched. Nothing committed.

## How the proof is cut

- Imports `Decidability.Collatz.Ternary` (and with it `M7N2`). Reused:
  `ReachesPos`, `step_atR_any_left`, `step_atR_any_right`,
  `step_atL_any_right`, `T`, `collatz`, `reaches_one_iff` from `M7N2`;
  `halts_iff_of_rounds` from `Ternary`. Nothing needed from `M5N3`.
- Pieces: `sweepC` (`C` erases ones rightward), `fill` / `fill_odd` (`A`, `D`
  write ones leftward over erased cells; `A` arrives on an even run, `D` on
  an odd one).
- Rules, each for arbitrary lists with a `headD = 0` hypothesis where a cell
  must read blank: `turn_even`, `turn_odd` (rule 3 of `collatz-unary.md`),
  `halve_step` + `halve` (rule 4), `halve_end` (rule 5), `halve_halt`
  (rule 6), `triple_step` + `triple` (rule 7), `triple_end` (rule 8),
  `start_big` (rule 2), `start_one` (rule 1).
- Forms: `cS n zl zr`, `cQ z zl zr`. `Q_zero`, `Q_even`, `Q_odd` are rule 9.
  `E(j, r)` and `W(k, r)` are not forms of `Rep`; they are the tapes between
  `turn_*` and `halve_end` / `triple_end`.
- `Rep v c`: `v = 1` and `c` halted, or `c = cS v zl zr` with `v ≥ 1`, or
  `c = cQ z zl zr` with `v = z + 2`. The round from the value 2 ends in a
  halted configuration (as in `M2N8`); `cS v` for `v ≥ 2` first goes to
  `cQ (v - 2)`, same value, and then takes the round from there.

## What the proof says about `collatz-unary.md`, section "`(4, 3)`"

Nothing in rules 1 to 9 was wrong: every rule went through as written, with
the counts as written (`j - 1` erased, `j - 2` filled; `k`, `k - 1`, then
`k - 2`, `k - 3` twice; `r + 2` after the kept one in rule 8). All twelve
entries of the table are used by the proof, as the file says.

Three things the file leaves implicit and Lean made explicit:

1. `Q(z)` and `W(k, r)` need the cell left of the lone 1 (left of `B`) to
   read blank: `turn_odd` puts `B` there, and each round of rule 7 uses one
   more cell to the left (`triple_step` takes `Lc.headD = 0` and returns
   `Lc.tail`). "A lone 1" covers it in words. In Lean the cell may be a
   written zero or past the end of the written tape, so there is no
   side condition on the padding, only truncated subtraction in the counts
   (`zl - j - 1`).
2. The `z` cells that are the number are always written zeros (ones that
   `C` erased: in rule 2, rule 5 and rule 8). Only the head's own cell and
   the cells left of the lone 1 can be cells never touched. So the worry
   that the number is partly "cells never touched" does not arise.
3. `S(v)` for `v ≥ 2` and `Q(v - 2)` hold the same value, so the start is
   not a round; `Rep` has the start as a form of its own and the first
   round is taken from `Q(v - 2)`.

In rule 7, third sweep, "D reaches the kept one" means the one `B` kept in
that sweep (the cell that was the left 2), not the one kept in the second
sweep, which `C` has just erased. Right as written, easy to misread.
