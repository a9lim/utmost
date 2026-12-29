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
