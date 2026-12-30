# `Depth` for #21 and #29 (heavy-depth lane, 2026-12-29)

The claim (`lean/Decidability/M4N2/Heavy/H21.lean`, `H29.lean`, `Depth`): from every state a right
move enters, on any tape, until the run halts or steps left of its start, the head stays within
`p + t.right.length + 4` (#21) or `+ 12` (#29). Both modules work on the reflected table
(frontier on the right). Background in §9 of `4x2-steppot.md`. Scratch scripts for this lane are
under `../docket4x2/depth/`.

## 1. #21 as passes [hand]

Reflected #21 (`---0RB_1LC0RD_1LB0LB_0RA1RB`). Moving right: `A1 → 0, B`; `B1 → 0, D`; `D0 → 0, A`;
`D1 → 1, B`; `A0` halts; `B0` writes 1 and turns left in `C`. Moving left: `C` complements the
cell and becomes `B`; `B0` writes 1 and becomes `C`; `B1` writes 0 and turns right in `D`.
Past the word the cells are fresh 0s, so a rightward pass reaching them in `A` or `D` halts
(within 2 cells), and one reaching them in `B` writes a 1 and turns: the frontier moves one cell
per `B` arrival.

## 2. The crossing sequence into the fresh zone is one of seven [ran]

At the boundary between the word's last 1 (cell `L`) and the first fresh cell, over every entry
state and every word to 13 cells, the crossing sequence (right crossings `A/B/D`, left crossings
`B/C`) is one of `ε`, `D`, `BC`, `BCB`, `BCDB`, `BCABD`, `BCDBBC`; the deepest is `BCABD`
(halts at `L+4`). One cell further left there are 11. So `Depth` for #21 is a claim about which
crossing sequences the left part can send into the zone.

## 3. Exact crossing-sequence fixpoints are not regular [ran, dead]

Crossing sequences at a boundary compose cell by cell (a rational relation per cell value). Two
exact fixpoints, both with free responses from the right (any word can stand there):
- **Forward** (what the left part can send): `C = C0 ∪ τ(C)` from the wall's `X`, `X y`. The
  minimal DFA of the iterates doubles every round (6, 10, 14, 23, ... 224,655 states at round 17).
  Truncated to sequences of length ≤ 15 it saturates, and its zone-consistent members are exactly
  the seven of §2 plus `A` — but the cap hides `BCDBBCD` (seen in real runs, halts at `L+4`), so
  the truncation is evidence, not a proof.
- **Backward** (what can lead into danger at `L+5`): `Bad = Bad0 ∪ τ⁻¹(Bad)`. No wall sequence `X`
  ever enters it (consistent with `Depth`), but the DFA grows 29, 75, 148, ... 653,131 states by
  round 9.
So a certificate needs an abstraction between the two, not either exact set. Scripts:
`clang.py`, `cfix.py`, `bfix.py` (scratch, to be copied to `docket4x2/depth/`).

## 4. The tape around the head has a fixed shape [hand, ran]

During any #21 excursion (reflected table), every cell left of the head was last written by a
right move and every visited cell right of it by a left move. Right moves write `A1 → 0`,
`B1 → 0`, `D0 → 0`, `D1 → 1`, and `D` is entered only after `B1 → 0`, so **the left part has no
`11`**. Left moves strictly alternate `C, B, C, B, …` from a turn `B0 → 1`, and every `B` cell
passed is written 1, so **the visited right part has no `00`**. Checked on 112,000
configurations of random excursions (`ps21.py`): no exception. The return wave in these terms:
leftward from the head in state `y`, a 0 is written 1 and toggles the state, a 1 met in `C` is
written 0 and passes in `B`, a 1 met in `B` is written 0 and turns the head right in `D`. So with
the left part `0^{a0} 1 0^{a1} 1 … 1 0^{ak}`, the wave passes `1_k` iff `y ⊕ ak = C` and any
earlier `1_i` iff `ai` is odd, and complements what it passes.

## 5. The virtual tape: #21 with the right part complemented [hand]

Read cells left of the head as they are and cells right of it complemented (a step at a cell
the head entered from the left reads the complement). Then #21's steps become:
- moving right: `A→` passes a 0 (into `B→`) and halts on a 1; `B→` passes a 0 (into `D→`) and on
  a 1 clears it and turns into `C←`; `D→` toggles: 0 → 1 into `B→`, 1 → 0 into `A→`;
- moving left: `C←` passes anything (into `B←`); `B←` passes a 0 (into `C←`) and on a 1 clears
  it and turns into `D→`.
Only `D→` ever writes a 1. The start is `NOT(word)` followed by a sea of 1s (the fresh blanks),
so the frontier is the first uncleared 1 of the sea and moves one cell per `B→` that reaches
it. The visited region has no `11` (§4 on both sides). The leftward pass skips every other
cell and turns at the first 1 in a `B←` slot.
