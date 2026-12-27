# A `3x+1` machine with seven states

Notes of 2026-12-26, on a machine a9 pointed at:

`1LE0RB_1RF1RC_1LD0RC_0LE0RA_1LA1LB_0RZ1RG_1LC0RG`

Seven states, two symbols, one halting entry `(F, 0)`.

## Where it comes from

Posted on X by Madison (@madis_sins) on 2026-12-17 as "collatz is in 7
states", found by Gemini with an SMT solver from their own nine-state
machine. The post gives no encoding, start state or proof. The nine-state
post it quotes says what is meant: a machine that halts on every tape
`0^ω 1^n 0^ω` exactly when the Collatz conjecture is true. A first
transcription was wrong and was deleted; John (@haskallcurry) reported that
it loops and posted `1LE1LB_1RF1RC_1LD0RC_0LA0RE_1LA0RB_---1RG_1LC0RG` as one
that works, which is the corrected string with the names `A` and `E`
exchanged. The posts were read through Grok on 2026-12-26 and not opened
here; nothing below depends on them.

## What it does

Start in state `A` on the leftmost cell of a block of `n ≥ 1` ones on a
blank tape. Write `T(v) = v / 2` for even `v` and `(3v + 1) / 2` for odd `v`.

**The machine halts exactly when the `T`-orbit of `n` reaches 1.** It passes
through a configuration for every value of the orbit, in one of three forms,
and halts at the form for 1.

### Pieces

- `C` and `G` on a 1 erase it and move right. At the first 0, `C` writes a 1
  and turns back in `D`; `G` writes a 1, steps left onto the last cell it
  erased, and there `C` writes a second 1 and turns back in `D`.
- `D` on a 0 leaves it and goes left in `E`. `E` and `A` on a 0 write a 1 and
  go left, alternating. So a run of erased cells is filled again from the
  right, all but its last cell, and the state that arrives at the first 1 on
  the left is the parity of the run.
- Arriving in `A` on a 1: erase it, step right in `B`. Arriving in `E` on a
  1: leave it, step left in `B`.
- `B` on a 1 passes right and starts a `C` sweep. `B` on a 0 writes a 1,
  steps right in `F`; `F` on a 1 passes right and starts a `G` sweep, and
  `F` on a 0 halts.

### Three forms

With `z` for zeros that were written, the head in brackets:

- `S(n)`: `[A]1^n`, the block alone.
- `Aₑ(u)` for even `u`: `[A]1 1^(u-3) 0 1`.
- `Eₒ(v)` for odd `v ≥ 3`: `0 [E]1 1^(v-3) 0 1`, with a blank on the left of
  the head's cell.

In each the value is the left block plus twice the right block.

### Rules (each checked by hand below, and the whole by the test)

1. `[A] 1 1^(2j+3) 0 R → 0 [A] 1 1^(2j+1) 0 1 R`. The left block loses two,
   the right block gains one. One `C` sweep.
2. `[A] 1 1 0 R → 0 0 [A] 1 R`. The end of the halving.
3. So `S(2k) → S(k)` and `Aₑ(u) → S(u / 2)`.
4. `[A] 1 1^(2j+2) 0 R → 0 [E] 1 1^(2j) 0 1 R`: an odd value goes over to
   the `E` form with the same value. So `S(2k+1) → Eₒ(2k+1)` for `k ≥ 1`.
5. `0 [E] 1 1^(2j+2) 0 R → [E] 1 1^(2j) 0 1 1 1 R`, one cell further left:
   the left block loses two and the right block gains three. Two sweeps,
   the first `G` (after `B` has written a 1 on the blank at the left) and
   the second `C` (after `B` has found that 1).
6. `0 [E] 1 0 1^b` followed by blanks: `G` finds the separator at once,
   fills it, and `C` then erases everything, the head's own cell included,
   and writes one 1 past the end. The fill gives `[E] 1 1^(b+1) 0 1` for odd
   `b` and `[A] 1 1^(b+1) 0 1` for even `b`, again one cell further left.
7. So from `Eₒ(2k+1)`, with left block `2k - 2` and right block 1: rule 5
   `k - 1` times gives right block `3k - 2`, rule 6 gives left block
   `3k - 1` and right block 1, value `3k + 2 = T(2k+1)`, as `Eₒ` if that is
   odd and as `Aₑ` if it is even.
8. `S(1)`: `A` erases the 1, `B` on the blank writes a 1, `F` reads a blank
   and halts. `F` reads a 0 nowhere else: it is entered only from `B` on a
   0, and in rules 5 and 6 the cell to the right of that is the head's 1.

`T` reaches 1 only from 2, by a halving, and every halving ends in an `S`,
so an orbit that reaches 1 reaches `S(1)`. No rule leaves anything behind on
the tape but zeros.

## Tests

- `scratchpad/c7/chk.c` (not kept): for every `n ≤ 400`, a plain run from
  `[A]1^n`, recording each moment the tape is a single block with `A` on its
  first cell. Every such moment is the predicted next one (`S(2k) → S(k)`;
  `S(2k+1) →` iterate `T` while odd, then halve), and every run halts at
  `S(1)`. 7.2 × 10⁹ steps in all, 14 s.
- By hand on `n = 3`, the 86 steps: `3 → Eₒ(3) → Eₒ(5) → Aₑ(8) → S(4) → S(2)
  → S(1)`.

## Lean

`lean/Decidability/Collatz/M7N2.lean`, in the default
`lake build`. The headline:

    theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
        HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔
          ∃ k, iter collatz k n = 1

with `collatz v = v / 2` for even `v` and `3 v + 1` for odd `v`. Axioms
`propext` and `Quot.sound`.

The proof follows the rules above. The three forms are `cS`, `cE` and `cA`,
each with a count of written zeros on either side (`zl`, `zr`), since the
machine leaves zeros behind and the tape type does not tell them from
blanks. The step lemmas are stated for any list whose head, or the blank if
it is empty, is a 0, so one lemma covers a written zero and the blank tape
past the end. `S_even`, `S_odd`, `A_halve`, `E_odd` and `E_even` are rules
3, 4 and 7, each in at least one step (`ReachesPos`); `S_one` is rule 8.
`Rep v c` says that `c` is one of the forms for the value `v`, `rep_step`
takes it to a form for `T v`, and `halts_iff_of_simulation` turns that into
`halts_iff`: the machine halts if and only if the `T`-orbit reaches 1.
`reaches_one_iff` passes from `T` to the usual map.

The kernel also runs the machine on `1^3`: not halted after 85 steps, halted
after 86. A fresh clone at commit `1f4d48e` on jobe (x86-64 Linux) builds
from scratch and prints the same axioms.

One thing the proof cost that the hand argument did not: `omega` closing a
goal that is not arithmetic (a case that cannot happen) brings in
`Classical.choice`. Three such calls are `absurd … (by decide)` instead.

## What it changes

The table's `C!` (an exact `3x+1` machine that halts on reaching the loop)
had its binary entry at `(13, 2)` (Michel 2014, numbers in binary). This
machine puts it at `(7, 2)`, with numbers in unary. `(7, 2)`, `(8, 2)` and
`(9, 2)` go from `c` to `C!`, and `(10, 2)`, `(11, 2)` and `(12, 2)` from
`C` to `C!`. No cell leaves the gap: the flags say which open cells hold a
machine whose halting problem is the `3x+1` problem, and that is now every
binary cell from seven states up.

`(5, 2)` and `(6, 2)` keep `c`. State `F` is there only to test for the
halt and pass the head on to `G`; without the halt it is still needed as
written, since `B` on a 1 goes to `C` and not to `G`. So this table does not
give a six-state machine that never halts by dropping a state.
