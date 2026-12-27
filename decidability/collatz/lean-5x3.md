# Lean lane for the `(5, 3)` `3x+1` machine

Notes of the proof lane of 2026-12-26 (Claude). Target:
`lean/Decidability/Collatz/M5N3.lean`, headline `halts_iff_collatz` for

    ---0LC0LA_0RE1LB2LC_2RE2LB1LD_1LC1LC2LD_0LA1RE2RE

Template: `M7N2.lean`. Appended as the work goes; newest at the bottom.

## Plan (before any Lean)

- Symbols `Z` (blank), `d0`, `d1` (binary digits 0 and 1). `bits m` is the
  digit list of `m`, lowest digit first, empty for 0, defined with fuel so
  that the kernel can evaluate it. One unfolding lemma:
  `bits m = dig (m % 2) :: bits (m / 2)` for `m > 0`.
- One form per value: `F m zl zr` = state `A` at
  `Tape.atL (bits m ++ Z^zl) (Z^zr)`. `Tape.atL` stores the left list nearest
  cell first, so the left list is the number lowest digit first, which is the
  order the carry sweep reads it in.
- Carry sweep, one strong induction on `k`, machine and arithmetic together:
  from carry state `c ∈ {B, C, D}` at `atL (bits k ++ Z^zl) (W ++ R)`, with
  `W` the digits already written (highest first), the machine reaches `E` at
  `atR (W.reverse ++ bits (3k + c) ++ Z^zl') R`. `E`'s walk right is inside
  the lemma, because at the top `C` writes its digit and is already right of
  it.
- Rounds: `m` odd is one step to `F (m / 2)`; `m = 2k ≥ 2` is erase, sweep
  with carry 1, `E` steps left at the blank: `F (3k + 1)`. `F 0` halts in one
  step.
- `Rep (m + 1) (F m zl zr)`, then `halts_iff_of_simulation` as in `M7N2`,
  then `reaches_one_iff` of `M7N2` for `T` against `collatz`.
- `startTape n := Tape.atL (bits (n - 1)) []`.

## Log

- Start. Read `M7N2.lean`, `Sweep.lean`, `Simulation.lean`, `TM.lean`,
  `collatz-small.md`. Nothing written in Lean yet.
- **First version builds.** `lean/Decidability/Collatz/M5N3.lean`, written to
  the plan above in one pass, `lake build Decidability.Collatz.M5N3` clean,
  no warnings. `#print axioms halts_iff_collatz`: `propext`, `Quot.sound`.
  Pieces, in file order: `machine` (emitted by `utmost lean`), `carry_trans`
  (the six carry entries, by `decide`), `step_atL_any_left` and
  `step_atL_any_halt` (the two generic steps `M7N2` did not have),
  `bitsFuel`/`bits`/`bits_pos`, `value_bits`, `bits_digits`, `bits_last`,
  `walkE`, `carry_sweep`, `F`, `F_odd`, `F_even`, `F_zero`, `Rep`,
  `rep_step`, `halts_iff_of_rep`, `startTape`, `halts_iff`,
  `halts_iff_collatz`, and two `decide +kernel` examples (the start tape for
  27; the ten step counts 1, 2, 18, 3, 11, 19, 56, 4, 66 and 795, each as
  "not halted after `s - 1` steps, halted after `s`"). Wrong counts (794,
  796 for 27; 17 for 3) fail in the kernel, checked in a scratch file.
- **Finding: `(B, blank)` is never read.** The design note says all 15
  entries are used. In the proof the case "carry 0 arrives at the blank left
  of the number" cannot come up from a numeral without leading zeros: the
  top digit is 1, so the carry out of it is `(3 + c) / 2 ≥ 1`, and `A` hands
  the rest of the number to `C` (carry 1), never to `B`. A probe agrees: over
  the runs for every `n < 3000` the entries read are all but `(B, 0)`
  (scratch `#eval`, a second or so). So the entry `0RE` at `(B, blank)` is
  free, the machine has 13 working entries and one halt, and the first
  version's `carry_sweep` proves a case (`k = 0`, `c = 0`) that no run uses.
- Next: restate the development for any table that agrees with `machine`
  off `(B, blank)`, so that the free entry is a theorem and not a remark.
  The first version is complete without it; if this step is not finished the
  file as built already has the headline.
- **Second version builds; this is the file as it stands.** Everything about
  the machine is now proved for any `M : TM 5 3` with `Agrees M`
  (`M.trans q s = machine.trans q s` unless `q = B` and `s` is the blank).
  `carry_sweep` has the extra hypothesis `0 < k + c` and two base cases
  (`C` and `D` at the blank) in place of three; the induction keeps the
  hypothesis because from `k = 1` the next carry is `(3 + c) / 2 ≥ 1`.
  `halts_iff_collatz_of_agrees` is the theorem for the family and
  `halts_iff_collatz` is its instance at `machine` (`agrees_machine`, by
  `rfl`). The statement of the headline is unchanged. A scratch check that
  the family is not empty beyond `machine`: the table with a halt at
  `(B, blank)` satisfies `Agrees`.
- State: done. `lake build Decidability.Collatz.M5N3` clean, no warnings,
  under a second. 508 lines. Zero `sorry`, no `native_decide`, no axiom
  declared. `#print axioms` on `halts_iff_collatz` and on
  `halts_iff_collatz_of_agrees`: `propext`, `Quot.sound`. `startTape` is
  computable (`#eval startTape 27` gives left `[2, 1, 2, 2]`, head `1`).
  The copy of the first version is not kept in the repository.
- Left for whoever wires it in: the import in `lean/Decidability.lean`, the
  table and `docs/STATUS.md`. In `decidability/collatz-small.md` the line
  "All 15 entries are used, one of them the halt" for candidate 3 is wrong
  by one entry, and "`B` turns right in `E`" at the left blank describes an
  entry no run reads.

## What the proof says about the design notes

- Right as written: the two cases of a round, the three carries, the form
  `F(m)`, the halt at `(A, blank)` exactly at `m = 0`, no leading zero ever
  written, the step counts.
- Wrong: "all 15 entries are used". `(B, blank)` is free (above).
- Not said in the notes and needed in the proof: `E`'s walk has to be part
  of the sweep lemma, since at the top `C` writes its digit and steps right
  past it, so there is no moment with a carry state left of a finished
  number; and the blanks on both sides are written cells in general (`A`
  leaves one per erased digit on the right), which the forms carry as
  `Z^zl` and `Z^zr`.
