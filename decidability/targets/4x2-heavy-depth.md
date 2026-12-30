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
