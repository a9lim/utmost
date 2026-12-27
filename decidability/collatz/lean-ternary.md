# Lean for the ternary `3x+1` machines: lane notes

Lane notes of 2026-12-26 (Claude), appended as the work goes; newest at the
bottom. Task: kernel proofs that `(4, 4)`, `(2, 8)` and `(3, 7)` of
`decidability/collatz-small.md` halt exactly when the `3x+1` orbit reaches 1.
Files: `lean/Decidability/Collatz/Ternary.lean` (shared), `M4N4.lean`,
`M2N8.lean`, `M3N7.lean`. Template: `M7N2.lean`.

## Plan (before any Lean)

Shared, in `Ternary.lean` (imports `M7N2` for `T`, `collatz`, `ReachesPos`,
the `step_at*_any_*` lemmas):

- Digits are `Fin 3`, a number is a `List (Fin 3)`, most significant first.
  `valAcc a ds` folds `a ↦ 3a + d`; `val = valAcc 0`.
- Halving transducer with the remainder as `Fin 2`:
  `hd r d = (3r + d) / 2`, `hr r d = (3r + d) % 2`, `halve r ds`, `rem r ds`.
  Key identity: `2 * valAcc a (halve r ds) + rem r ds = valAcc (2a + r) ds`.
  With `a = 0, r = 0` it is halving; with `a = 0, r = 1` it is
  `val (1 :: ds) = 2 * val (halve 1 ds) + rem 1 ds`, the erased leading 1.
- `sweep`: for any machine with `trans (st r) (sym d) = step (out (hd r d)) R
  (st (hr r d))`, a right sweep over `ds.map sym` leaves
  `(halve r ds).reverse.map out` on the left and ends in `st (rem r ds)`.
- `walkL`: one state walking left over `ds.reverse.map src`, leaving
  `ds.map dst`.
- `digits m` (fuel-bounded division, structural, so the kernel evaluates it),
  `val (digits m) = m`, no leading zero.
- `T` arithmetic: if `val ds = 2h + r` then `r = 0` gives
  `T (val ds + 1) = (3h + 1) + 1` and `r = 1` gives `T (val ds + 1) = h + 1`.
- `halts_iff_of_rounds`: the `halts_iff_of_simulation` boilerplate once, for
  any `Rep : Nat → Config → Prop` with "Rep 1 halts", "a halted config is only
  Rep 1" and "Rep v, v ≠ 1 reaches Rep (T v) in ≥ 1 step".

Per machine: a form, a round lemma per parity, `Rep`, the headline, and
`decide +kernel` runs for pinned step counts.

- `(4, 4)`: form `[A] digits` between written zeros (`zl`, `zr`), no leading
  zero. Leading 2 is `B`'s own entry; leading 1 is erased and the sweep
  starts with remainder 1.
- `(2, 8)`: form `L, [A] marker, digits (≥ 1), zeros`. `Rep` must also hold
  `1` at a halted configuration, since the machine halts inside the round
  from 2 (it never shows a form for 1 after 2).
- `(3, 7)`: form `L, [A] wall, digits, zeros`, no leading zero, `L` arbitrary
  (the head never goes left of the last wall).

## Log

- Machines emitted with `cargo run --release -- lean '<spec>'` (all three
  parse; 4×4, 2×8, 3×7).
- `Ternary.lean` written and built (`lake build Decidability.Collatz.Ternary`,
  under a second). It has everything in the plan plus `allZero` with
  `val ds = 0 ↔ allZero ds` (two lemmas, for `(2, 8)`), `next r H` (the digits
  after a round) with `val_next : v = 2 * val H + r → val (next r H) + 1 =
  T (v + 1)`, `val_one_cons`, `val_two_cons`, `noLead_halve_one`. Axioms of
  every lemma checked: `propext`, `Quot.sound` only. `decide` over
  `∀ r : Fin 2, ∀ d : Fin 3` works, which is how each machine's transducer
  hypothesis is discharged. `digits 26 = [2, 2, 2]` by `#eval`.
- Next: `M4N4.lean`. Shape: `F ds zl zr` (digits between written zeros),
  `back` (end of sweep, walk left, into `A`), `round` (sweep + back with a
  prefix `P` of output already written), `lead_one`, `lead_two`, `Rep` as an
  existential, `halts_iff_of_rep` through `halts_iff_of_rounds`.
- **`(4, 4)` done.** `lean/Decidability/Collatz/M4N4.lean`, 249 lines, builds
  (`lake build Decidability.Collatz.M4N4`, under a second). Headline
  `halts_iff_collatz (n) (h : 1 ≤ n) : HaltsFrom machine qA (startTape n) ↔
  ∃ k, iter collatz k n = 1`, `startTape n = Tape.ofList ((digits (n - 1)).map
  sym)`. `#print axioms`: `propext`, `Quot.sound`. Kernel runs
  (`decide +kernel`): halting step for `n = 1 … 9` is `1, 4, 24, 9, 20, 29,
  70, 15, 83` and `843` for 27 (each as "running after k - 1, halted after
  k"); a wrong count (`842`, or `25` for `n = 3`) is rejected, so the kernel
  does evaluate them. One error on the way: `decide` on a goal with a free
  variable (`NoLead (1 :: halve 0 ds)`) needs `show (1 : Fin 3) ≠ 0` first.
- Next: `M2N8.lean`. Finding while planning: the proof does not need "at
  least one digit". With the marker alone the machine writes a digit 1 and
  returns, which is the even round on the empty list. So `Rep` takes any
  digit list; only `startTape` follows the design's convention (`[0]` for
  `n = 1`). `Rep` gets a second disjunct "v = 1 and c is halted", since from
  2 the machine halts inside the round.
- **`(2, 8)` done.** `lean/Decidability/Collatz/M2N8.lean`, 302 lines, builds
  (`lake build Decidability.Collatz.M2N8`, 1.2 s), compiled on the first
  run. Headline `halts_iff_collatz (n) (h : 1 ≤ n) : HaltsFrom machine qA
  (startTape n) ↔ ∃ k, iter collatz k n = 1` with `startTape n = Tape.ofList
  (Mk :: (startDigits n).map sym)`, `startDigits n = if n ≤ 1 then [0] else
  digits (n - 1)`. Also `halts_iff_digits (ds)`: the same for any digit list
  after the marker (leading zeros, or empty), with `val ds + 1` for `n`.
  Axioms of both: `propext`, `Quot.sound`. Kernel runs: halting step for
  `n = 1 … 9` is `11, 5, 35, 13, 31, 51, 139, 19, 175`, and `3857` for 27;
  `haltsAt 27 3856 = false` also checks.
  Pieces: `to_end` (off the marker + `sweep`), `round_even`, `walkB` (the
  zero-seeking walk, state `zst (allZero ds)`), `odd_walk`, `round_odd`,
  `round_halt`, `halts_of_val_one`, `halts_of_val_zero`.
- Next: `M3N7.lean`. Same shape as `M4N4` with `L` arbitrary left of the wall
  and output coding `out` (0 plain, 1 and 2 primed); `A` arriving at the wall
  after the walk back is already the form.
- **`(3, 7)` done.** `lean/Decidability/Collatz/M3N7.lean`, 269 lines, builds
  (`lake build Decidability.Collatz.M3N7`, half a second). Headline
  `halts_iff_collatz (n) (h : 1 ≤ n) : HaltsFrom machine qA (startTape n) ↔
  ∃ k, iter collatz k n = 1`, `startTape n = Tape.ofList (W :: (digits (n -
  1)).map sym)`; also `halts_iff_digits (ds) (hnl : NoLead ds)`. Axioms:
  `propext`, `Quot.sound`. Kernel runs: `2, 5, 25, 10, 21, 30, 71, 16, 84` for
  `n = 1 … 9`, `844` for 27. One error on the way: an `_` for the existential
  witness `L'` could not be filled from a later goal; given explicitly
  (`W :: L` after a leading 1, `L` after a leading 2).
- Tidying after all three: `M4N4` got `halts_iff_digits` too (the headline is
  now derived from it, as in the other two); `halve_ne_nil` and `next_ne_nil`
  removed from `Ternary.lean` as unused. Final line counts: `Ternary` 340,
  `M4N4` 256, `M2N8` 302, `M3N7` 269. All four modules rebuilt together, no
  warnings; axioms of the five headline theorems re-printed after the edit,
  all `propext`, `Quot.sound`.

## State at the end

All three machines proved. Nothing left in this lane. Not done here, by the
brief: imports in `lean/Decidability.lean`, the table in `README.md`,
`docs/STATUS.md`, any commit.

## What the proofs say about the design notes

- `(2, 8)`: "at least one digit" is not needed. On the marker alone the
  machine writes a digit 1 and comes back (two steps), which is the even
  round on the empty digit list; `halts_iff_digits` holds for every digit
  list, empty included. Only the start convention (and so the step count 11
  for `n = 1`; it is 7 from the bare marker, by `#eval`) depends on it.
- `(2, 8)`: the machine has no form for the value 1 after the value 2: it
  halts inside that round. The notes say this; in the proof it shows up as a
  second disjunct in `Rep` ("`v = 1` and the configuration is halted").
- `(3, 7)`: "`j` walls, then `[A]` on one more wall" is more than the proof
  uses. Nothing left of the wall under the head is ever read, so the form
  takes an arbitrary list there.
- `(4, 4)`: the proof uses 15 entries and never `(A, digit 0)`, so the same
  proof holds for candidate 1's original string with `---` there. Proved
  here only for the `0RA` string of the summary table.
- `(3, 7)`: the proof uses 15 entries; the six `---` of `B` and `C` are not
  needed as halts. All 16 entries of `(2, 8)` are used.
- Step counts in the notes all agree with the kernel.
