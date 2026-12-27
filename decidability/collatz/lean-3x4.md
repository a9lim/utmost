# Lean lane: the `(3, 4)` unary `3x+1` machine

    0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA0RZ

Target: `lean/Decidability/Collatz/M3N4.lean`, headline

    theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
        HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter collatz k n = 1

Started 2026-12-26. Notes appended as the work goes.

## Plan (before any Lean)

Symbols `O I II III` = 0, 1, 2, 3. Imports `Decidability.Collatz.Ternary`
(for `halts_iff_of_rounds`; it imports `M7N2`) and `M5N3` is not needed
unless a left-step onto a maybe-unwritten cell turns up.

Everything is proved for any table `M` with `Agrees M` (the table of
`machine` except perhaps at `(B, 3)`), as `M5N3` does for its unread entry.

Forms, each with counts of written zeros on both sides:

- `cS n zl zr` = `A` at `atR (zeros zl) (1^n ++ zeros zr)`: value `n`.
- `cR m zl zr` = `C` at `atR (2^m ++ zeros zl) (O :: zeros zr)`: value
  `m + 1`. The gap under the head is written out as a zero. This costs
  nothing: `Tape.atR L [] = Tape.atR L [O]` by `rfl`, so
  `atR L (zeros zr) = atR L (O :: zeros (zr - 1))`.

Pieces (generic `L`, `R`; `hL : L.headD (blank 4) = O` where the left blank
is read):

- `sweepC k`: `C` over `1^k` rightward leaves `2^k`.
- `walk k`, `walk_odd k`: `A`, `B` in turn over `2^(2k)` / `2^(2k+1)`
  leftward leave ones; `A` resp. `B` arrives.
- `turn`: `2 [C0] R → [A·] 0 1 R` (C fills the gap, erases the last 2).
- `odd_step i`: `2^(2i+3) [C0] R → 0 0 2^(2i+1) [C0] 1 R`.
- `odd_end`: `0 2 [C0] R → 0 0 0 [A] 1 R`.
- `odd_loop k`: `2^(2k+1) [C0] R → [A] 1^(k+1) R` (some zero padding).
- `even_step i`: `0 2^(2i+4) [C0] R → 2^(2i+2) [C0] 1 1 1 R`, one cell left.
- `even_end`: `0 2 2 [C0] R → 2 [C] 1 1 1 R` (C on the first of the ones).
- `even_loop k`: `2^(2k+2) [C0] R → 2 [C] 1^(3k+3) R`.

Rules on forms:

- `S_one`: `cS 1` halts (4 steps).
- `S_start`: `cS (v+2) → cR (v+1)`.
- `R_odd`: `cR (2k+1) → cS (k+1)`.
- `R_even`: `cR (2k+2) → cR (3k+4)`.

`Rep n (cS n ..)` for `n ≥ 1`, `Rep (m+1) (cR m ..)` for `m ≥ 1`; then
`Ternary.halts_iff_of_rounds` and `M7N2.reaches_one_iff`.

## Log

- **First build passes** (whole plan as written above, one file, 0.9 s).
  Only error on the way: in `cases h with | S …` on `Rep v c` inside the
  `Agrees` section, the constructor's `n` takes the first name and is then
  unified with `v`, so the pattern is `| S _ zl zr h`, not `| S zl zr h` as
  in `M7N2`. Left to do: axiom audit, a negative test of the kernel runs,
  re-read against `collatz-unary.md`.
- **Done.** `lake build Decidability.Collatz.M3N4` clean, no warnings,
  478 lines, zero `sorry`, no `native_decide`.
  `#print axioms halts_iff_collatz` and `halts_iff_collatz_of_agrees`:
  `propext`, `Quot.sound`. No `Classical.choice`.
- Kernel runs (`decide +kernel`, one `example`): for `n = 1 … 9` not halted
  after `s - 1` steps and halted after `s`, with
  `s = 4, 10, 115, 25, 104, 143, 1693, 70, 1929`. Negative test in a scratch
  file: `haltsAtStep 7 1692` and `7 1694` are rejected, `7 1693` accepted.
  `n = 27` takes 67,751,980 steps (python), so it is not pinned.
- Not imported from `lean/Decidability.lean` (left to the caller).

## What the proof changed in `collatz-unary.md`

Nothing in the `(3, 4)` rules was wrong: forms, rules 1 to 4 and the step
counts all hold as written. What the proof had to say more exactly:

- **The form `S(v)`.** The file lets `S(v)` be `A` on a blank with blanks
  between it and the block. In Lean `cS` is `A` on the first cell only, and
  the walk over the two blank cells (the cell left of the block and the
  erased two) is the end of `odd_end`. After the last odd sweep `A` stops on
  the one that fills the old gap; the old gap is not one of the blanks it
  crosses.
- **The block drifts left in a tripling.** Each `even_step` takes the cell
  left of the block into the block (blank, 3, 1, 2), so `2^j` becomes
  `2^(j-2)` one cell further left. A halving round does the opposite: the
  block's left end moves one cell right (the erased first one), and the
  blank that `A` read is now a written zero. The file's pictures show it but its
  forms do not carry positions; in Lean it is `L.tail` in `even_step` and
  the padding `∃ zl'` in `odd_loop` and `even_loop`.
- **`(B, 3)` never read** is a theorem here and not only a count over runs:
  `halts_iff_collatz_of_agrees` holds for every table that agrees with the
  machine off that entry.
- **"The halt is an entry that already has a job, meeting an empty
  block"** ("What they share") is loose for this machine. The entries with
  another job are `(B, 0)` (the 3 at the left end of a tripling) and
  `(C, 0)` (filling the gap): from `S(1)` the block runs out, `B` writes its
  3 on the blank, `C` fills the "gap" and steps back onto that 3. The entry
  `(C, 3)` itself is read only there (`tC3` is used once, in `S_one`).
