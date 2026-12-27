# Lean lane for `(2, 7)`: notes as the work goes

Target: `lean/Decidability/Collatz/M2N7.lean`, headline
`halts_iff_collatz (n) (h : 1 ≤ n) : HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter collatz k n = 1`
for `5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB`.

Started 2026-12-26. Source of the rules: `decidability/collatz-unary.md`,
section "`(2, 7)`" (by hand, checked against runs only).

## Log

- (start) Notes file created; reading `M7N2.lean`, `M5N3.lean`, `Ternary.lean`
  and the tape model before writing anything.
- (first build) `lean/Decidability/Collatz/M2N7.lean` written and
  `lake build Decidability.Collatz.M2N7` succeeds: the headline
  `halts_iff_collatz` is proved, zero `sorry`. Still to do: `#print axioms`,
  the kernel-evaluated runs for `n = 1 … 9`, the module doc.

## Design, as built

- Imports `M5N3` (for `step_atL_any_left`) and `Ternary`
  (`halts_iff_of_rounds`); from `M7N2`: `ReachesPos`, `step_atR_any_left`,
  `step_atL_any_right`, `T`, `collatz`, `reaches_one_iff`.
- Symbols `O I s2 s3 s4 s5 s6`, states `qA qB`.
- Everything is proved for any table `M` with `Agrees M` (the table of
  `machine` except perhaps at `(A, 6)`), as `M5N3` does for its free entry.
  So "`(A, 6)` is never read" is a theorem: `halts_iff_collatz_of_agrees`.
  This is why the halt is by rules and not by a concrete run.
- `Sep S`: the first cell of `S` reads blank or is a 4. `B` does the same on
  both (`1LA`), so one bounce lemma covers the blank end and the 4.
- One form, `cS v zl zr = [A] 1^v` with `zl`, `zr` written zeros.
  `Rep v c` is `c = cS v zl zr` with `1 ≤ v`.
- Lemmas, in order: `sweepOut`, `sweepBack`, `bounce`; `halve_step`,
  `halve_end`, `halve` (even block), `halve_odd` (odd block, ends on the
  mark 2); `triple_start`, `on5_step`, `on5_end`, `on_blank`, `triple_loop`;
  `S_even`, `S_three`, `S_odd`; `halts_stray`, `halts_one`; `rep_step`,
  `halts_iff_of_rep`.
- The halt: `halts_one` takes `cS 1` to `5 [A] 1 1 1` (rules with a generic
  left list), and `halts_stray (L)` says `5 :: L` left of a block of three
  halts, for every `L`: the cell left of the stray 5 is never read because
  no rule in the chain asks anything of `L`.

## Done (2026-12-26)

`lean/Decidability/Collatz/M2N7.lean`, 541 lines, builds with
`cd lean && lake build Decidability.Collatz.M2N7`, no warnings, zero `sorry`,
no `native_decide`. The headline, as asked:

    theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
        HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter collatz k n = 1

with `collatz` of `M7N2` and `I : Fin 7 := 1`. `#print axioms` on it and on
`halts_iff_collatz_of_agrees`: `[propext, Quot.sound]`. The `machine` def is
the emitter's output verbatim (diffed); the emitter prints the string with
`0RZ` normalized to `---`, and the module header pins the string as posted.

Not imported from `lean/Decidability.lean` (the brief said not to edit it),
so it is not yet in the default `lake build`.

Runs the kernel evaluates (`decide +kernel`):

- `haltsAtStep n s` for `n = 1 … 9` with `s = 86, 92, 233, 107, 207, 261,
  1888, 152, 2151`: still running after `s - 1` steps, halted after `s`. All
  nine counts of `collatz-unary.md` hold.
- From the start `1`: step 10 is `5 [A] 1 1 1`, step 36 is `5 [A] 1^5`,
  step 84 is `5 [B] 0 4 1^5`, step 86 is halted on the 5 with tape
  `[5] 1 4 1^5`.

## Against `collatz-unary.md`

The first build of the proof went through with the rules as written there:
bounce, the three cases of the halving, the tripling start, the two rules
"on a 5" and "on a blank", their composite `S(p + 3a + 3)`, and the halt by
the stray 5. No rule or form had to be changed. What the proof makes
sharper:

- "All else blank" is, in the tape model, written zeros on the left (erased
  marks and separators), so `cS v zl zr` carries pad counts and `Rep` holds
  for all of them. Only the left pad is ever nonzero in a run from the
  start: the machine writes 0 only at `(B, 2)` and `(A, 4)`, both left of
  the block. `zr` is there for symmetry with `M7N2` and costs nothing. (The
  "only left" remark is by reading the table, not a Lean statement.)
- The bounce's separator is "a 4, or the blank at the end of the tape with
  `r = 0`" in the file. The proof needs less: any list whose first cell
  reads blank or is a 4 (`Sep`), and nothing about what follows it.
- "On a blank ... with a blank to its left": two cells are read as blank,
  the one `B` is on and the one `A` steps onto. The composite uses
  `2a + 2` blank cells and the block ends that many cells further left; for
  `r ≥ 2` that is past the `r` cells the halving erased, into cells never
  written. `triple_loop` is stated with `replicate k O` on the left and
  truncated subtraction, so both kinds of blank are covered.
- The tripling start needs a blank left of the mark 2. For `v ≥ 3` it is an
  erased cell; for `v = 1` it is the cell left of the start. The file does
  not say so, and it is true.
- The halt, in terms of the rules: `halts_one` is `halve_odd 0`,
  `triple_start 0`, `on5_end` with the second 5 as the head of the left
  list, which gives `5 [A] 1 1 1`; `halts_stray` is then `halve_odd 1`,
  `triple_start 1`, `on5_step`, `on5_end` (block of five, 5 still there),
  `halve_odd 2`, `triple_start 2`, `on5_step`, `on5_step`, and then the
  first step of "on a blank" (`B` writes a one and steps left) lands `A` on
  the 5. So the halt is "on a blank" finding a 5 where it needs a blank.
  `halts_stray` is for every list left of the 5, which is "nothing left of
  the stray 5 is read" as a theorem.
- "`(A, 6)` never read" is a theorem: everything is proved for any table
  that agrees with `machine` off `(A, 6)` (`halts_iff_collatz_of_agrees`).
  The other twelve instructions and the halt are each used by some lemma.

One mistake of mine on the way, caught by the kernel: I wrote an example
claiming `5 [A] 1 1 1` at step 13 without tracing it. It is step 10. The
example now has the traced step numbers.

## Left

Nothing in the proof. For whoever integrates: add
`import Decidability.Collatz.M2N7` to `lean/Decidability.lean`, and the cell
and status edits in `README.md` and `docs/STATUS.md`, which this lane was
told not to touch.
