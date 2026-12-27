# Three unary `3x+1` machines: `(4, 3)`, `(3, 4)`, `(2, 7)`

Madison (@madis_sins) posted on X on 2026-12-26 that she had halting `3x+1`
machines at `(4, 3)`, `(3, 4)` and `(2, 7)`; a9 relayed the post and the
three tables the same day. The post gave no encoding, start or proof. (The
third was labelled `(7,2)`; its string has two rows of seven entries.)

    (4, 3)   1LD0RB0RZ_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB
    (3, 4)   0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA0RZ
    (2, 7)   5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB

What follows was worked out here by running them and then by hand from the
tables. Marks: **[ran]** seen in a run, **[hand]** derived from the table.
All three are proved since (last section).

## What they share

- **The start is hers from the `(7, 2)`**: state `A` on the first cell of a
  block of `v` ones on a blank tape. Found by trying every state, symbol
  and end on blocks `1 … 12`; only this start has halting times that go up
  and down like stopping times. **[ran]**
- **Unary.** `T(v) = v / 2` or `(3v + 1) / 2`. In unary both branches are
  one loop: take two cells off the left, put one (halving) or three
  (tripling) on the right. The four machines found here that morning
  (`collatz-small.md`) write `v - 1` in binary or ternary and need digit
  symbols and carry states for it.
- **Parity costs nothing.** A sweep over the block alternates between two
  states (or bounces with a separator that moves one cell a round), and
  which state, or which symbol, is met at the end is the parity.
- **The count to three sits in a symbol at the left end**, not in states:
  blank, `3`, `1`, back to `2` in `(3, 4)`; blank, `2`, `1 1`, `1` in
  `(4, 3)`; the `5`s in `(2, 7)`.
- **The halt is an entry that already has a job, meeting an empty block.**
  `(3, 4)` holds `v - 1` and `(4, 3)` holds `v - 2`, so the value 1 (or 2)
  is the block running out. `(2, 7)` holds `v` and halts another way.

Step counts to the halt from blocks of `1 … 9`, the halting step included
**[ran]**:

    (4, 3)   4, 8, 119, 21, 106, 145, 1805, 64, 2059
    (3, 4)   4, 10, 115, 25, 104, 143, 1693, 70, 1929
    (2, 7)   86, 92, 233, 107, 207, 261, 1888, 152, 2151

`collatz/unary3.py` reruns the forms below against the orbit for small `n`
(`n ≤ 26` in 0.04 s). It is a check of this reading, not of the machines.

Notation: `[C0]` is the head, in state `C` on a blank; `1^k` is `k` ones.

## `(3, 4)`: `v - 1` as a block of twos

    A: 0 -> 0RA   1 -> 0RB   2 -> 1LB   3 -> 1RC
    B: 0 -> 3RC   1 -> 2RC   2 -> 1LA   3 -> ---  (never read)
    C: 0 -> 1LC   1 -> 2RC   2 -> 0LA   3 -> halt

Forms **[hand, and ran]**:

- `S(v)`, `v ≥ 1`: `A` on the first cell of `1^v`, or on a blank with only
  blanks between it and the block (`A` walks right over blanks). Nothing
  else on the tape.
- `G(j, r)`: `2^j [C0] 1^r`. `C` stands on a blank, the gap, with `j` twos
  to its left and `r` ones to its right.
- `R(m) = G(m, 0)`, `m ≥ 1`. It stands for the value `m + 1`.

Rules:

1. `S(1)` halts in 4 steps: `A` erases the one, `B` on the blank writes 3
   and steps right, `C` on the blank writes 1 and steps left, `C` on 3
   halts.
2. `S(v)`, `v ≥ 2`, goes to `R(v - 1)`: `A` erases the first one, `B` makes
   the second a 2, `C` makes the rest twos.
3. One sweep from `G(j, r)`, `j ≥ 1`: `C` fills the gap with a 1, steps
   left onto the last 2 and erases it (the new gap), and `A`, `B` in turn
   make the other `j - 1` twos ones, leftward.
   - `j` odd: `A` reaches the blank on the left, walks right, erases the
     first one; `B` makes the next a 2 and `C` the rest, up to the gap.
     For `j ≥ 3` this is `G(j - 2, r + 1)`. For `j = 1` there is no one
     left of the gap, and `A` on the left blank is `S(r + 1)`.
   - `j` even: `B` reaches the blank on the left and writes 3 there. Three
     sweeps follow each other:
     `2^j [C0] 1^r`, then `3 2^(j-1) [C0] 1^(r+1)`, then (`A` reaches the 3
     and makes it 1) `1 2^(j-2) [C0] 1^(r+2)`, then (`B` reaches the 1 and
     makes it 2) `2^(j-2) [C0] 1^(r+3)`. So `G(j, r)` goes to
     `G(j - 2, r + 3)` for `j ≥ 4`. For `j = 2` the third sweep is short:
     from `1 [C0] 1^(r+2)`, `C` fills the gap, steps left onto the 1 and
     turns the whole block to twos: `R(r + 4)`.
4. So `R(m)` with `m` odd goes to `S((m + 1) / 2)`, and with `m` even to
   `R(3 (m / 2) + 1)`. On values: `v` even to `v / 2`, `v` odd to
   `(3v + 1) / 2`.

The halt is reached only from `S(1)`, which comes only from `R(1)`, the
value 2. Ten instructions, the halt and one entry never read.

## `(4, 3)`: `v - 2` as blanks between a lone 1 and the head

    A: 0 -> 1LD   1 -> 0RB   2 -> halt
    B: 0 -> 2RC   1 -> 1RC   2 -> 0RB
    C: 0 -> 2LA   1 -> 0RC   2 -> 1LC
    D: 0 -> 1LA   1 -> 1LB   2 -> 1RB

Forms **[hand, and ran]**:

- `S(v)`: `A` on the first cell of `1^v`.
- `Q(z)`: `1 0^z [C0]`, a lone 1, `z` blanks, and `C` on the next blank.
  It stands for the value `z + 2`. The number is held in cells that are
  blank.
- `E(j, r)`, `j` even: `[A1] 1^j 2 1^r`, `A` on the first of `j + 1` ones,
  then a 2, then `r` ones.
- `W(k, r)`, `k` even, `k ≥ 2`: `[B0] 1^k 2 1^r`, `B` on the blank left of
  `k` ones, then a 2, then `r` ones.

Rules:

1. `S(1)` halts in 4 steps: `A` erases, `B` on the blank writes 2 and
   steps right, `C` on the blank writes 2 and steps left, `A` on 2 halts.
2. `S(v)`, `v ≥ 2`, goes to `Q(v - 2)`: `A` erases the first one, `B`
   keeps the second, `C` erases the rest.
3. From `Q(z)`: `C` writes 2 and steps left; `A` and `D` in turn write ones
   over the `z` blanks, leftward. `z` even: `A` reaches the lone 1, which
   is `E(z, 0)`. `z` odd: `D` reaches it and steps left in `B`, which is
   `W(z + 1, 0)`.
4. `E(j, r)`, `j ≥ 2`, goes to `E(j - 2, r + 1)`: `A` erases, `B` keeps the
   next one, `C` erases `j - 1` ones, makes the 2 a 1 and steps left,
   writes 2 on the blank there, and `A`, `D` write ones over the `j - 2`
   blanks back to the kept one.
5. `E(0, r)`, `r ≥ 1`, goes to `Q(r - 1)`: `A` erases the one, `B` erases
   the 2 and keeps the next one, `C` erases the other `r - 1`.
6. `E(0, 0)` halts in 5 steps: `A` erases, `B` erases the 2, `B` on the
   blank writes 2, `C` on the blank writes 2 and steps left, `A` on 2
   halts.
7. `W(k, r)`, `k ≥ 4`, goes to `W(k - 2, r + 3)` in three sweeps, the block
   moving one cell left:
   - `B` writes 2 on its blank; `C` erases the `k` ones, makes the 2 a 1,
     writes 2 one cell left; `A`, `D` write ones over `k - 1` blanks; `D`
     reaches the 2 on the left, makes it 1 and steps right in `B`.
   - `B` keeps the next one; `C` erases `k - 2`, moves the 2 as before;
     `A`, `D` write ones over `k - 3` blanks; `D` reaches the kept one and
     steps left in `B`, onto the 1 that was the left 2.
   - `B` keeps that one; `C` erases `k - 2` and moves the 2; `A`, `D` write
     ones over `k - 3` blanks; `D` reaches the kept one and steps left in
     `B`, onto a blank.
8. `W(2, r)` goes to `Q(r + 3)`: the first sweep as above; then `B` keeps
   the next one and `C` is on the 2 at once, makes it 1, steps left onto
   the kept one and erases it and all `r + 2` ones after it.
9. So `Q(z)`: `z = 0` halts; `z` even, `z ≥ 2`, goes to `Q(z / 2 - 1)`; `z`
   odd goes to `Q((3z + 3) / 2)`. On values `z + 2`: the value 2 halts,
   `v` even goes to `v / 2`, `v` odd to `(3v + 1) / 2`.

It halts on arriving at 1 from 2 and from the start at 1. All twelve
entries are read.

## `(2, 7)`: `v` as a block of ones, and a halt by a stray 5

    A: 0 -> 5RB   1 -> 2RB   2 -> 6LA   3 -> 4LB   4 -> 0RA   5 -> halt   6 -> --- (never read)
    B: 0 -> 1LA   1 -> 3RB   2 -> 0RA   3 -> 1LB   4 -> 1LA   5 -> 1RB    6 -> 5RB

The one form is `S(v)`: `A` on the first cell of `1^v`, all else blank. Every
value of the orbit appears as `S(v)` **[ran]**.

The bounce **[hand]**. `B` on a 1 followed by `1^a`, a separator and `1^r`,
where the separator is a 4, or the blank at the end of the tape with
`r = 0`: `B` makes the ones threes rightward, makes the separator a 1 and
steps left; `A` makes the last 3 a 4; `B` makes the threes ones leftward.
Result: `B` on the cell to the left of where it began, followed by
`1^a 4 1^(r+1)`. One cell has crossed the separator.

Halving **[hand]**. `A` on the first of `j + 1` ones, a separator, `1^r`:

- `j ≥ 2`: `A` makes the first one a 2; a bounce; `B` on the 2 erases it;
  `A` is on the first of `j - 1` ones, with `r + 1` after the separator.
- `j = 1`: the same, but after the erased 2 `A` is on the 4, erases it, and
  is on the first of `1^(r+1)`: `S(r + 1)`.
- `j = 0`: `A` makes the one a 2, `B` on the separator makes it 1 and steps
  left: `A` on a 2 followed by `1^(r+1)`. The block was odd.

So `S(2a)` goes to `S(a)`, and `S(2r + 1)` to `[A2] 1^(r+1)`.

Tripling **[hand]**. From `[A2] 1^(r+1)`: `A` writes 6 and steps left, on
the blank writes 5 and steps right, `B` makes the 6 a 5: `5 5 [B1] 1^r`. A
bounce at the blank end gives `5 [B5] 1^r 4 1`. Then two rules:

- **On a 5**, followed by `1^a 4 1^p`. `a ≥ 1`: `B` makes the 5 a 1 and
  steps right; a bounce; `B` is on the new 1; another bounce. Result: `B`
  on the cell left of it, followed by `1^(a-1) 4 1^(p+2)`. `a = 0`: `B`
  makes the 5 a 1, makes the 4 a 1 and steps left: `A` on the first of
  `1^(p+2)`, which is `S(p + 2)` if all else is blank.
- **On a blank**, followed by `1^a 4 1^p`, with a blank to its left: `B`
  writes 1 and steps left, `A` writes 5 and steps right, a bounce. Result:
  `B` on the new 5 followed by `1^a 4 1^(p+1)`.

Together: `B` on a blank followed by `1^a 4 1^p`, with blanks to the left,
goes to `S(p + 3a + 3)` (induction on `a`). From `5 [B5] 1^r 4 1`: for
`r = 1` the two 5s give `S(5)`; for `r ≥ 2` they give `B` on a blank
followed by `1^(r-2) 4 1^5`, and so `S(3r + 2)`. And `3r + 2` is
`(3v + 1) / 2` for `v = 2r + 1`.

The halt **[ran, and by hand from the rules]**. For `v = 1`, `r = 0`: the
first rule on a 5 fires with `a = 0` while the other 5 is still there. The
result is a block of 3 with a 5 against its left end. That 5 is never
cleared: the block of 3 becomes a block of 5 with the 5 still on its left
(the new 5s are written to the right of it), and when the block of 5
triples and grows leftward, `A` steps onto the stray 5 and halts. 86 steps
from `S(1)`. Nothing left of the stray 5 is read. In a run from `v ≥ 2` no
5 is ever left behind, since the first rule on a 5 has `a = r ≥ 1`.

Twelve instructions, the halt, and `(A, 6)` never read.

## What this corrects

`collatz-small.md` says of `(3, 4)`, `(4, 3)` and `(2, 7)` that the lane
found nothing there, with reasons by hand. Those reasons are about
machines that write the number in binary or ternary. These three are
unary, and the cells are not empty.

## Not known here

How she found them. Her post on the `(7, 2)` said Gemini with an SMT
solver; nothing was said about these three.

## Proved (2026-12-26)

All three are theorems: `halts_iff_collatz` in
`lean/Decidability/Collatz/M4N3.lean`, `M3N4.lean` and `M2N7.lean`, from
`Tape.ofList (replicate n I)` in state `A`, axioms `propext` and
`Quot.sound`, in the default build. Lane notes: `collatz/lean-4x3.md`,
`collatz/lean-3x4.md`, `collatz/lean-2x7.md`. The rules above went through
as written. What the proofs sharpen:

- `(3, 4)`: the block drifts, one cell left a tripling round and one right
  a halving round. `(B, 3)` is never read, as a theorem.
- `(4, 3)`: the cell left of the lone 1 must read blank, and each tripling
  round uses one more. The `z` cells of the number are always cells that
  `C` erased. All twelve entries are read.
- `(2, 7)`: the tripling start needs a blank left of the mark 2 (an erased
  cell for `v ≥ 3`, the cell left of the start for `v = 1`). The composite
  rule uses `2a + 2` blank cells and runs past the erased ones into cells
  never written. The halt is "on a blank" finding a 5 where it needs a
  blank. `(A, 6)` is never read, as a theorem.

## A probe below `(2, 7)` [ran]

`collatz/near27.py`: her `(2, 7)` table without the symbol 6, with `(A, 2)`
(which wrote the 6) free and up to two more instruction entries free, every
value tried: 24, 5,760 and 622,080 tables. None takes each block
`v = 2 … 9` to the block `T(v)` as the first plain block it returns to. 8
seconds. It covers six-symbol tables within three entries of hers that
show every value as a plain block, and nothing else.
