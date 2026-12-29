# Small exact `3x+1` machines with a halt: design notes

Lane notes of 2026-12-26 (Claude). Goal: machines below the `C!` antichain
`(7, 2)`, `(6, 3)`, `(5, 4)` whose halting on a family of starts indexed by
`n ≥ 1` is exactly "the `3x+1` orbit of `n` reaches 1". Scripts are in
`decidability/collatz/`. Appended as the work goes; newest at the bottom.

## Log

- Start. Read `collatz-7x2.md`. Setting up a simulator (`collatz/sim.py`),
  first check is the seven-state machine's step counts on `1^n`.
- `collatz/sim.py` reproduces the seven-state step counts
  `3, 7, 86, 18, 79, 108, 1336, 55, 1524`. No `z3` in `~/.venv`; none used.

## The idea everything below uses (by hand, then tested)

Michel's never-halting `(3, 4)` machine is, I believe, ternary halving: in
base 3 a left-to-right sweep with the remainder in the state (`H0`, `H1`)
halves the number, and "odd" then costs one appended digit, since
`(3n + 1) / 2 = 3 · (n - 1) / 2 + 2`. A third state walks back. (Reconstructed,
not looked up.)

The halt comes from storing `m = n - 1` instead of `n`:

    m odd  (n even):  m' = (m - 1) / 2            (halve, drop remainder)
    m even (n odd):   m' = 3 · (m / 2) + 1        (halve, append digit 1)

so `n = 1` is `m = 0`, the number with no nonzero digit, and it is produced
only by halving `m = 1` (that is, `2 → 1`). "The halved number is zero" is a
structural event a small machine can see.

## Candidate 1: `(4, 4)`, tested

`------0RC2RB_2LD1RB1RC2RB_0LD2RC3RB3RC_0RA1LD2LD3LD`

Symbols: `0` blank, `1 2 3` the ternary digits 0 1 2. Start: state `A` on
the leftmost digit of `n - 1` in ternary without leading zeros (blank tape
for `n = 1`).

- `A` (at the leading digit): digit 2 → write digit 1, right, `B`;
  digit 1 → erase, right, `C` (so no leading zero is ever written: after an
  erased leading 1 the next output digit is `(3 + d) / 2 ≥ 1`);
  blank → **halt** (the number is empty, `m = 0`); digit 0 unused (`---`).
- `B` = remainder 0: digit `d` → write `d / 2`, go to remainder `d mod 2`;
  blank → write digit 1, left, `D`.
- `C` = remainder 1: digit `d` → write `(3 + d) / 2`, remainder
  `(3 + d) mod 2`; blank → leave, left, `D`.
- `D`: walk left over digits; blank → right, `A`.

Milestones: `A` on the leftmost digit with a tape of digits only (or blank
tape); value `m + 1`. Test (`collatz/d44.py`): for every `n ≤ 2000` the
milestone values are exactly `n, T(n), …, 1` and the run halts at entry
`(A, blank)` right after the milestone for 1. 1,066,966 steps in all.
15 entries used, one spare. **This is below `(5, 4)`.**

## Candidate 2: `(2, 8)`, tested

`3LA1RA5RA5RB6RA2LA3LA4LA_0LB---6RB7RA7RB2LB3LA4LA`

Symbols: `0` blank, `1` a left marker `^` that never moves, `2 3 4` the
digits 0 1 2, `5 6 7` the same digits primed. Start: state `A` on the marker,
followed by `n - 1` in ternary (at least one digit, so `^0` for `n = 1`;
leading zeros are allowed and do accumulate).

- Right sweep on plain digits, `A` = remainder 0 and `B` = remainder 1,
  writing the halved digit **primed**.
- At the blank on the right: `A` (m even) writes a plain digit 1 and turns
  left in `A`; `B` (m odd) leaves the blank and turns left in `B`.
- Left sweep on primed digits, unpriming: `B` means "every digit so far is
  0" (`0'` keeps `B`, `1'` and `2'` go to `A`); `A` means "some digit is
  not 0".
- At the marker: `A` steps right and starts the next sweep; `B` **halts**
  (the halved number is zero, so `m` was 1, `n` was 2 and the orbit is at 1).

All 16 entries are used, one of them the halt. The orbit reaches 1 exactly
when it reaches 2 (`1 → 2 → 1`), so a start at `n = 1` halts after one round.
Milestones: `A` on the marker with plain digits only to its right; value
`m + 1`. Test (`collatz/d28.py`): for every `n ≤ 2000` the milestone values
are exactly `n, T(n), …` up to the first 2, and the run halts at entry
`(B, ^)` after it. 4,469,978 steps in all.
**This puts `C!` at Michel's `C` cell `(2, 8)`.** `utmost parse` accepts both
tables.

## Candidate 3: `(5, 3)`, tested

`---0LC0LA_0RE1LB2LC_2RE2LB1LD_1LC1LC2LD_0LA1RE2RE`

Symbols: `0` blank, `1 2` the binary digits 0 1. Start: state `A` on the
**last** (lowest) digit of `n - 1` in binary without leading zeros (blank
tape for `n = 1`). The same `m = n - 1` idea in base 2, where the work is at
the low end and tripling is the sweep:

- `A` on digit 1 (m odd): erase it, step left, stay `A`. That is
  `m' = (m - 1) / 2`, a whole `3x+1` step with no sweep.
- `A` on digit 0 (m even): erase it, step left in `C` (carry 1): the rest is
  `k = m / 2` and the sweep computes `3k + 1`.
- `B`, `C`, `D` = carry 0, 1, 2 moving left: digit `d` → write
  `(3d + c) mod 2`, carry `(3d + c) / 2`. At the blank on the left: `B`
  turns right in `E`; `C` writes digit 1 and turns right in `E`; `D` writes
  digit 0 and continues in `C`.
- `E` walks right over digits; at the blank steps left in `A`.
- `A` on a blank: **halt**. The number is empty, `m = 0`. This is the entry
  the never-halting version of this machine does not use.

14 of the 15 entries are used, one of them the halt (the lane wrote "all
15"; the proof found that `(B, blank)` is never read, since the carry out of
a leading 1 is at least 1). No leading zero is ever written (the top is only
extended by a carry). Milestones: `A` on the last
digit of a tape of digits only, leading digit 1 (or blank tape); value
`m + 1`. Test (`collatz/d53.py`): for every `n ≤ 2000` the milestone values
are exactly `n, T(n), …, 1` and the run halts at `(A, blank)`. 884,821 steps.
**This is below `(6, 3)`** and sits on Michel's `C` cell `(5, 3)`.

## After three candidates: where the table stands if these hold

`C!` antichain would be `(7, 2)`, `(5, 3)`, `(4, 4)`, `(2, 8)`. Cells that
still have `C` without `!`: `(3, 4)` to `(3, 7)`. Cells with `c`:
`(2, 4)` to `(2, 7)`, `(3, 3)`, `(4, 3)`, `(5, 2)`, `(6, 2)`.

## Thinking about three states (by hand, nothing found yet)

Michel-style `(3, 4)` is `H0`, `H1`, `L` on `blank 0 1 2`, 12 entries all
used. What a halt needs is one more bit somewhere:

- Erasing design (candidate 1) needs the state `A` at the leading digit,
  which differs from `H0` (erase a leading 1; halt on blank). Marking the
  leading digit instead does not help: after an erased leading 1 the next
  output digit is the new leading digit and is written by `H1`, which does
  not know it.
- Zero-detecting left sweep (candidate 2) needs its sweeper to read an
  alphabet disjoint from the input digits whenever the sweeper is also `H0`
  or `H1` (all halving entries move right), and it needs the two ends of the
  number to be different symbols, since `H1` meets both. With `L` as a third
  state that still comes to 8 symbols, no gain.

## Candidate 4: `(3, 7)`, tested

`---1RA2LA1RC5RB3LA4LA_3LA---2RB2RC5RB------_0LA---5RC6RB6RC------`

Symbols: `0` blank, `1` wall `M`, `2 3 4` digits 0 1 2, `5 6` the digits 1 2
primed. Start: state `A` on a wall cell followed by `n - 1` in ternary
without leading zeros (the wall alone for `n = 1`).

Candidate 1 with its walk-back state folded into its leading-digit state:

- `A` going left: output digits `0`, `1'`, `2'` → write plain, left, `A`.
  Only nonzero outputs are primed; `A` has no other use for a plain 0.
- `A` on the wall: step right, stay `A`, now on the plain leading digit.
- `A` on plain 2: write `1'`, right, `B`. `A` on plain 1: write **wall**,
  right, `C` (the erased leading 1 becomes the new wall, so the cell left
  of the number is never blank). `A` on blank: **halt** (wall, then nothing).
- `B`, `C` = remainder 0, 1 on plain digits, writing `0`, `1'`, `2'`.
  At the blank: `B` writes plain digit 1, `C` nothing; both step left in `A`.

15 entries used, 6 spare (`B`, `C` on wall and primes). Milestones: `A` on
the rightmost wall with plain digits (no leading zero) to its right; value
`m + 1`. Test (`collatz/d37.py`): every `n ≤ 2000`, milestone values exactly
`n, T(n), …, 1`, halt at `(A, blank)`. 1,068,966 steps.
**`(3, 7)` is a `C` cell; this gives it `C!`.** Not below `(2, 8)` or
`(4, 4)` in the order, so the antichain would be
`(7, 2)`, `(5, 3)`, `(4, 4)`, `(3, 7)`, `(2, 8)`.

## Why `(3, 6)` and below resist (by hand; no machine)

In the family of candidate 4 the state `A` has seven distinct jobs, each on
its own symbol: bounce at the wall, halt on blank, leading 1, leading 2, and
walking left over three kinds of output digit. Things tried to drop one:

- Wall = blank: then "blank" is both the bounce and the halt. Moving the
  halt to a right-end marker written by `C` costs the symbol back.
- Bounce into `B` instead of `A` (leading 2 is then `B`'s own entry): a
  leading 1 becomes a written 0, not a wall; leading zeros pile up and the
  empty number is no longer visible.
- Marked leading digit (so `A` stops on it and needs no wall or primes):
  after an erased leading 1 the new leading digit is written by `C`, which
  cannot know it is first. Every variant came back to this. Fusing the
  leading 1 with the next digit needs a fourth state; a larger leading
  alphabet does not close under halving.
- Zero-free digits `{1, 2, 3}` (so that any 0 is a wall): halving is not a
  two-state transducer there (`r' = 3r + d - 2e` has no closed pair of
  remainders; `{1, 2}` fails at `r = 2, d = 3`). Balanced ternary needs a
  one-digit lookahead.
- In the family of candidate 2 with a third state: the sweeper that looks
  for a nonzero digit is `A`, `B` or the new state. If it is `A` or `B`, the
  outputs it reads must avoid the three input symbols; if it is the new
  state, the plain walk-back falls to `A` or `B` with the same cost. With
  the two end symbols that is 8 again.

`(3, 5)` has exactly 15 entries and the count of distinct jobs is 14 or 15,
with the state structure forced; I do not see it in either family. `(3, 4)`
would need an idea beyond Michel's machine, whose 12 entries are all used.

## More dead ends (by hand), after candidate 4

- **`(3, 6)` in candidate 4's family, wall = blank.** Swap which alphabet is
  marked: inputs marked (`x`, `y` for 1, 2), outputs plain, and `A`'s walk
  left converts. Then `A` needs exactly six symbols (bounce on blank, lead
  on `x` and `y`, walk over `0 1 2`) and the machine is a correct
  never-halting simulator on 6 symbols, but when the number becomes empty the
  whole tape is blank and `A` runs right for ever: no halt. A right-end
  marker written by `C` has to be a seventh symbol, because any of the six
  is something `A` already acts on (a marker `1'` gives a loop that never
  halts, `2'` turns the empty number into 2). Bouncing by writing a mark on
  the wall cell changes the value or loops. So this family stops one entry
  short at `(3, 6)`.
- **`(3, 6)` in candidate 2's family** fails on a count: the zero-seeking
  walk needs four entries off the input symbols (zero, two nonzero digits,
  left end) and the plain walk four more; with six symbols `A` and `B` have
  two spare entries each and the third state six.
- **`(2, 7)`.** Candidate 2 has 16 distinct jobs and `(2, 7)` has 14
  entries. Making the blank double as an output digit forces both parities
  to append the same digit (`N → 3⌊N/2⌋ + d`), which is not `3x+1` under any
  affine change of variable.
- **`(4, 3)`.** Binary needs three carry states, an eraser and a walk back.
  The eraser has the same moves and next states as carry 2 (`m` even is
  `(3m + 2) / 2`, and a trailing 1 under carry 2 stays carry 2), and differs
  only in what it writes. Using carry 2 for it leaves the low bits `0 1^j`
  in place; the 1s are harmless (pending halvings of the same orbit) but the
  0 is not, and telling the low-end 0 from an inner one needs a symbol or a
  state. A version that never erases (`N → 3N + lowbit(N)` in terms of
  `n`, halting when the tape is all ones in terms of `m`) is again five
  states. Bijective binary `{1, 2}` needs carries `2, 3, 4` and a fourth at
  the top. No four-state table found.
- **Three states in binary**: the three carries use every entry on the two
  digits, so the eraser and the walk back have to live on other symbols and
  the low digit would have to be marked; same obstacle as the leading digit
  in ternary.
- **`(6, 2)`, `(5, 2)`**: thought about only. Ternary and binary need a
  blank distinct from the digits, so two symbols means unary and transport,
  and I have no scheme simpler than the seven-state one (pairs to singles or
  triples with the parity from the refill). Nothing run.
- **Wider halting sets.** "Reaches 1" is the same as "reaches a power of
  two", so a machine may halt on any provable family. In binary that family
  is regular (all ones in the `m` form) and gives the non-erasing variant
  above; in ternary it has no usable shape. No gain found.

## Summary of machines (all tested; proved since, see the end)

One round of each machine is one step of `T` on `m = n - 1`
(`m` odd → `(m - 1) / 2`, `m` even → `3m/2 + 1`), which is the template of
`M7N2.lean` with a single form per value instead of three.

| cell | table | start for `n` | halts at |
|---|---|---|---|
| `(5, 3)` | `---0LC0LA_0RE1LB2LC_2RE2LB1LD_1LC1LC2LD_0LA1RE2RE` | `A` on the last digit of `n - 1` in binary (digits `1 2` = 0 1); blank tape for `n = 1` | `(A, blank)`, number empty |
| `(4, 4)` | `---0RA0RC2RB_2LD1RB1RC2RB_0LD2RC3RB3RC_0RA1LD2LD3LD` | `A` on the first digit of `n - 1` in ternary (digits `1 2 3` = 0 1 2); blank tape for `n = 1` | `(A, blank)`, number empty |
| `(3, 7)` | `---1RA2LA1RC5RB3LA4LA_3LA---2RB2RC5RB------_0LA---5RC6RB6RC------` | `A` on a wall `1`, then `n - 1` in ternary (digits `2 3 4`), no leading zeros | `(A, blank)` after the wall |
| `(2, 8)` | `3LA1RA5RA5RB6RA2LA3LA4LA_0LB---6RB7RA7RB2LB3LA4LA` | `A` on a marker `1`, then `n - 1` in ternary (digits `2 3 4`), at least one digit | `(B, marker)`, halved number is zero |

The `(4, 4)` string here is candidate 1 with its unused entry `(A, digit 0)`
set to `0RA` (erase a leading zero and go on), so that the table has a
single halting entry; it behaves identically on the stated starts.

**Earlier tables of this kind.** On 2025-08-04, u/WeCanDoItGuys posted two
halting `3x+1` machines on r/Collatz: a ternary `(4, 4)`,
`0LD1RA1RB2RA_3LD2RB3RA3RB_0RA1LC2LC3LC_0RZ1LD2LC3LC` in this repository's
numbering, and a binary `(6, 3)`.
- The ternary `(4, 4)` is Michel's 2014 `M1` (a ternary `(3, 4)` with no
  halt) with a zero-test state added. It is a different table from the one
  above, and was posted sixteen months earlier.
- Mira-Cult's `evaluator12`, a binary `(12, 2)`, also halts.
- All three run through the `T`-orbit and halt right after it, for n up to
  1000 (`collatz-positional/prior.py`; rerun by main to 300).
- Madison's `(3, 4)` dominates `(4, 4)`, so the table mark doesn't change.
  This is the credit line ([`collatz-positional.md`](collatz-positional.md)).

Forms, with the head in brackets:

- `(5, 3)`: `F(m)` = digits of `m`, `[A]` on the last one; `F(0)` is the
  blank tape. `m` odd: one step to `F((m-1)/2)`. `m` even, `m ≥ 2`: erase,
  carry sweep left, walk right, `F(3m/2 + 1)`. `F(0)` halts in one step.
- `(4, 4)`: `F(m)` = `[A]` on the first digit of `m`. One sweep right and a
  walk back give `F(m')`, starting one cell further right when the leading
  digit was 1. `F(0)` halts in one step.
- `(3, 7)`: `F(j, m)` = `j` walls, then `[A]` on one more wall, then the
  digits of `m`. One round gives `F(j', m')` with `j' = j + 1` when the
  leading digit was 1. `F(j, 0)` halts in two steps.
- `(2, 8)`: `G(k, m)` = `[A]` on the marker, then `k ≥ 1` digits of value
  `m`. `m` even: `G(k + 1, 3m/2 + 1)`. `m` odd, `m ≥ 3`: `G(k, (m-1)/2)`.
  `m = 1`: halt at the marker in `B`. So `G(k, 0) → G(k + 1, 1) →` halt.

Tests (`collatz/all.py N`, which runs `check.py` on each): for every
`n ≤ 3000` and for `6171, 77031, 837799, 8400511, 63728127, 2^40 + 1,
3^30 + 2`, the sequence of milestone values of the run equals the `T`-orbit
of `n` up to the stopping value (1, or 2 for `(2, 8)`), the run halts right
after it, and it halts at the stated entry. About 1.5 to 7.5 million steps
per machine. `utmost parse` accepts all four strings, and `utmost run`
agrees with `sim.py` on the step counts of three spot checks (141, 86, 37).

What is by hand only: the reading of Michel's machines, every "does not
fit" argument above, and the claim that these cells are new (not checked
against the literature; my recollection is that Michel's halting machines
are `13×2`, `6×3`, `5×4`, `4×6`, `3×10`).

## What I would try next

1. Lean for the four machines; `(5, 3)` and `(4, 4)` first since they change
   the antichain together with `(2, 8)`. Each needs one form and one round
   lemma per parity, plus the digit-sweep lemmas (halving a ternary list
   with a remainder; tripling a binary list with a carry).
2. `(3, 6)`: one entry short. The missing piece is a non-blank landmark that
   `A` meets only when the number is empty and that costs no symbol.
3. `(4, 3)`: a way to tell the low-end 0 from an inner 0 under carry 2
   without a symbol, or a walk back that does the erasing.
4. `(6, 2)`: a solver query on a skeleton of the seven-state scheme, with
   `m = n - 1` as the stored value so that the halt is an unused entry.

Step counts on the stated starts, for pinning in a kernel check
(`n = 1 … 9`, then `n = 27`):

- `(5, 3)`: 1, 2, 18, 3, 11, 19, 56, 4, 66; 795
- `(4, 4)`: 1, 4, 24, 9, 20, 29, 70, 15, 83; 843
- `(3, 7)`: 2, 5, 25, 10, 21, 30, 71, 16, 84; 844
- `(2, 8)`: 11, 5, 35, 13, 31, 51, 139, 19, 175; 3857

## Proved (coordinator, 2026-12-26)

All four are theorems now: `halts_iff_collatz` in
`lean/Decidability/Collatz/M5N3.lean`, `M4N4.lean`, `M3N7.lean` and
`M2N8.lean`, axioms `propext` and `Quot.sound`, in the default build. The
notes of the two proof lanes are `collatz/lean-5x3.md` and
`collatz/lean-ternary.md`. What the proofs corrected in the above:

- `(5, 3)`: `(B, blank)` is never read, so the machine has 13 working
  entries, the halt and one free entry.
- `(2, 8)`: "at least one digit" is only a convention for the start; on the
  bare marker the machine writes a digit 1 and goes on correctly.
- `(3, 7)`: nothing left of the wall under the head is ever read, so the
  form needs no count of walls.

A second test, written from the table strings alone before the proofs:
every `n ≤ 1500` and five large starts, the rest configurations of each run
equal to the orbit of `n` in order, the halt right after the last and at the
stated entry, and the step counts above for `n = 1 … 9` and 27.

## Superseded the same day (coordinator, 2026-12-26)

Madison's machines at `(4, 3)`, `(3, 4)` and `(2, 7)` (`collatz-unary.md`)
lie below all four of the above. The dead ends recorded here for those
three cells are reasons about machines that write the number in binary or
ternary; hers are unary, and the cells are not empty. The four machines and
their proofs stand; they are no longer the lowest.
