# Rule 110 with the `eventD` detector at `(12, 2)` and `(2, 12)`

Started 2026-12-28 (the "rule110 ends" lane). Question: do `R110D63`'s pass,
walk home and `eventD` read fit in 24 entries at two symbols or at two
states? If so, `Universal eventD` moves `(6, 3)`, `(3, 6)`, `(12, 2)` and
`(2, 12)` at once.

Background: [`rule110-engine.md`](rule110-engine.md) §3–4 (`R110D63`,
`R110D36`), [`rule110-passes.md`](rule110-passes.md) (the event is a suffix;
minimal sweep transducers), `lean/Universality/R110D63.lean` (`eventD`,
`front00`, the pad). Scripts: [`scripts/rule110/ends/`](scripts/rule110/ends/).

Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Summary (end of lane)

- **`(12, 2)`: yes.** `R110D122 =
  1LK1RB_0RA1RE_1RA1RG_1RA0RF_1RA1RC_1RA1RD_1RH1RD_1LI1LJ_0LH1LI_---1LK_0LL1LK_0RB1LK`,
  24 entries with one halt, halts on `eventD` from the padded row coded as
  `1 b` pairs (§1 [ran], §3 [lean], `lean/Universality/R110D122.lean`,
  `[propext, Quot.sound]`). One `Universal eventD` now moves `(6, 3)`,
  `(3, 6)` and `(12, 2)`.
- **`(2, 12)`: no, for `eventD` (§2 [hand]).** Rule 110 alone fits at
  `(2, 8)` in 16 entries ([ran]), but every entry on the cells of the new
  row's trailing run is forced by the simulation, so the flag that `eventD`'s
  read has to carry across that run has nowhere to ride. Bounded reads
  (`run6`, `E5`, `E3`) need pre-wall symbols at about six entries per cell
  of depth.
- Open: a `(2, 12)` round with a third sweep or another way to bring the
  context, and history-based wall detectors (a different `Universal E`).

## Log (appended as work proceeds)

### 1. `(12, 2)`: a 24-entry table, `R110D122` **[ran]**

    1LK1RB_0RA1RE_1RA1RG_1RA0RF_1RA1RC_1RA1RD_1RH1RD_1LI1LJ_0LH1LI_---1LK_0LL1LK_0RB1LK

Code: a cell is `1 b` (a marker `1`, then its value); a pad cell (value
`0`) on the left as in `R110D63`, so the tape is `1 0 1 x_0 ... 1 x_{n-1}`,
head on the pad's marker in `A`. Since every marker is `1`, `0 0` occurs
only left of the row, and the walk home is the two-state walk over ones and
single zeros (`K L`, turn `L0 = 0RB`). The jobs, entry by entry:

| entries | job |
|---|---|
| `B C D` (6) | value phase of `R110F`'s pass (`V_a V_b V_c`), writes the new value of the cell to the left |
| `A1 E1 F1 G1` | marker phase (`M_a M_b M_c`, and `G` = `M_c` entered from `C1`, so "the last three cells were `0 1 1`") |
| `E0 = F0 = 1RA`, `A0 = 1LK` | the normal right turn: write the new wall `1 1` past the end, walk home |
| `G0 = 1RH`, `H0 = 1LI` | the `eventD` turn (row ended `0 1 1`): the same new wall, then `I` |
| `I1 = 1LI`, `I0 = 0LH` | walk left over the new row's trailing run of `1`s (markers and values are all `1` there); stop at the first `0` value, or the pad |
| `H1 = 1LJ` | skip that `0`'s marker |
| `J0 = ---`, `J1 = 1LK` | a `0` (a cell or the blank left of the pad) halts; a `1` walks home |
| `K0 K1 L1 L0` | walk home, turn |

Why it fits: the split `M_c` / `M_c'` costs one state, and that is all the
`ends 0 1 1` test costs, because the marker comes before the value, so the
pass sees the end of the row one cell after the wall. The skip `H1` and the
new-wall writer `H0` share a state (with the pad, `H` never reads a `0` at a
marker). One halt, every entry read.

`d122.py` (own simulator; `r110sim.py` has `eventD` and `front00` exactly as
in Lean): every valid row of 3 to 14 cells, bare and behind 84 ether cells,
60 rounds: the decoded tape is `next^k x` at every round, and the machine
halts exactly in the first round whose row satisfies `eventD` (12,416 +
6,308 halts, 3,964 + 1,884 that run 60 rounds clean). `rand122.py`: 300
random rows of 3 to 80 cells, 200 rounds, no disagreement. All 24 entries
are read.

### 2. `(2, 12)`: the base fits in 16, the read does not fit at all **[hand]**

**A 16-entry Rule 110 at `(2, 8)`, no halt [ran].**
With two states the pass can carry one bit, so the context has to come from
the walk home. Unshifted rows (cell `i` stays at tape cell `i`, the row
grows one cell left a round, the wall is fixed):

- rest forms `r(x_i, x_{i+1})` (4 symbols), written forms `w(y)` (2), a
  fixed wall symbol `W` (the wall's rest form, always `(1, 0)`), blank;
- pass, state = `x_{i-1}`: `(s, r(c, r)) = w(rule(s, c, r)) R c` (8 entries);
- walk home, state = `y_{i+1}`: `(β, w(v)) = r(v, β) L v` (4);
- left end, state = the new row's first cell `v`: `(v, 0) = w(v) R A`,
  which is also the next pass's first step (`rule(0, 0, v) = v`) (2);
- wall: `(s, W) = W L B` (2): `W`'s value never changes and the walk
  starts with `β = 1`.

That is the whole budget of `(2, 8)`:
`5RA5RA6RA6RB6RB1LA3LB7LB_6RA5RA6RA6RB5RB2LA4LB7LB` (symbols `1..4` =
`r00 r01 r10 r11`, `5 6` = `w0 w1`, `7` = `W`; the tape is a blank, then the
padded row, head on the blank in `A`). `base28.py`: every valid row of 3 to
12 cells, 30 rounds, matches Rule 110 at every round (4,092 of 4,092). So
the simulation is cheap at two states; what fails is the read.

**Why `eventD` can't be read on this base, at any `n`.** Every entry on a
written form is forced by the simulation: `(A, w1) = r10 L B`,
`(B, w1) = r11 L B`, `(A, w0) = r00 L A`, `(B, w0) = r01 L A`. A head that
reads a `w` cell does what the walk does and moves left; so from the wall
to the left end the walk is forced, and so is the pass on rest forms
(both states read `r11`). The `eventD` read has to carry a flag ("the old
row ended `0 1 1`") leftward over the new row's trailing run of `1`s, which
is unboundedly long, to the `0` that ends it and one cell past it. Inside
that run both states already have fixed meanings on `w1` (and on `r11` in the
next pass), and the walk's state there is `β = 1`. The flag can't ride in
the state, and it can't ride in a mark either: marks are written by the
pass from local context (`x_{i-1} x_i x_{i+1}`), and "this cell is in the
trailing run of the new row" is not local. The same holds in the mirrored
base (computing right to left, carrying left to right) and in a shifted
base where the pass gets `x_{i-2}` by a bounce back onto the cell it just
wrote: there the bounce uses `B` on the written forms and the walk home uses
`A`, so again both states are used on the run's symbols. A detector needs a
symbol on the run's cells that one of the two states doesn't already read,
and the pass that writes those cells can't know which cells form the run.

Marks don't rescue it. Suppose the pass writes variant written forms
from what it knows, `x_{i-1} x_i x_{i+1}`. A flag could then ride in `A`
over a run cell only if the normal walk never reads that cell's variant in
`A`, which means the pass would have to certify `y_{i+1} = 1`. From the
left it can certify that only when `x_i x_{i+1} = 0 1`, because
`rule(0, 1, r) = 1`. A run cell such as `x_{i-1} x_i x_{i+1} = 0 1 1` has
`y_i = 1`, but its right neighbour `y_{i+1} = rule(1, 1, x_{i+2})` depends on
a cell the pass hasn't read. Riding in `B` uses the normal walk's own entry
on the run, which erases the flag.

So **[dead]** at `(2, 12)` for `eventD` with a one-sweep-each-way round,
argued by hand. This is not a proof over all `(2, 12)` tables. A design that
breaks it would need a third sweep, or a base whose walk home reads its
cells in one state only, with the context brought by some other route. I
didn't find one that costs less than it saves. Bounded reads (`run6`, `E5`,
`E3`, depth 5–6) avoid the unbounded flag. But near the wall they need
"pre-wall" cell symbols (two rest forms, two written forms and about six
entries for each cell of depth), which is about 30 entries for depth 5.

### 3. `R110D122` in Lean **[lean]**

`lean/Universality/R110D122.lean` (imported by `Universality.lean`):
`halts_iff (x) (hx : Valid x) : HaltsFrom machine qA (Tape.ofList (code
(false :: x))) ↔ ∃ k, eventD (iter next k x) = true` and `witness :
Universal eventD → UniformUTMWitness machine`, on `[propext, Quot.sound]`
(`#print axioms`). The statement is `R110D63.halts_iff`'s, with `code`
(marker `1`, then the value) in place of `map sym`. Its pieces: `pass` (the
pass over pairs, with `Mk`/`V` and the pair `pfin` of state and last
value), `walk` and `home` (the two-state walk and the turn at `0 0`; the
round starts on the pad's marker with nothing or two blanks stored),
`walkI` (`I H J` read `front00` on the new row's values nearest first,
ending with the pad), `turn_n`, `turn_c`, `round`, `round_halt`. The module
checks in under a second; `lake build Universality` is 126 jobs, all
cached except this one.
