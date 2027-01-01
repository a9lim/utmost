# `Depth` for #21 and #29 (heavy-depth lane, 2026-12-29)

**Update.** #29 is decided by a direct right scan on the original table
([`4x2-steppot.md`](4x2-steppot.md) §13). The bounds below concern the earlier approach.

The original claim (`lean/Decidability/M4N2/Heavy/H21.lean`, `H29.lean`, `Depth`): from every state a right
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

## 6. Both `Depth` claims are false: the depth grows [ran]

`../docket4x2/depth/depthscan.c` (`cc -O2 -o depthscan depthscan.c`, then
`./depthscan TABLE L0 L1`) runs every entry state on every word of length `L` ending in 1 and
records the farthest cell of a **non-halting** configuration past the word's end, which is what
`Depth` bounds. The table is the reflected one, as in `H21.lean` and `H29.lean`.

| L | 1-3 | 4 | 5 | 6-9 | 10-20 | 21 | 22-26 | 27-29 |
|---|---|---|---|---|---|---|---|---|
| #21 (`+4` claimed) | 1 | 2 | 2 | 3 | 3 | **5** | 5 | 5 |
| #29 (`+12` claimed) | 2 | 3 | 7 | 7 | 12 | 12 | **13** | |

Counterexamples, checked again by a plain Python simulation of the same tables. Both start
with the head at `p` = cell 1 and `t.right` = the rest of the word, so the bound is `L + 4` or
`L + 12`.
- **#21:** `111101110111011110101` (21 cells), entered in `D`. It reaches `L+5` in `D`, which is
  not halting, and halts at `L+6` after 426 steps.
- **#29:** `0111101011110000101001` (22 cells), entered in `D`. It reaches `L+13` and halts after
  353 steps.

`decided_of_depth` in both modules is therefore vacuous. The earlier "flat" reading (§9.4 of
`4x2-steppot.md`) came from exhaustive runs to 16 cells and from random words, and those miss
the rare words that push further. The jumps fall at about 5, 10 and 22 cells for #29 and at 21
for #21. That looks like a counter whose digit count grows with the word, so a proof has to
bound the depth by a function of the tape rather than by a constant. `Depth.exc_of_depth`
already accepts any bound per configuration, which reduces the question back to "every
excursion stays bounded".

Consequences for §2 to §5: the seven crossing sequences of §2 were exact only to 13 cells.
The suffix pattern `00100` from first-arrival analysis was a 12-cell artefact too: from 18 cells
on there are dangerous left parts without it (`arrive.py`).

**Longer scans.**
- #29 stays at 13 from 22 to 31 cells.
- #21 stays at 5 from 21 to 32 cells.

**#7 is in the same position (coordinator's question).** The scan was `tmw.c`
(`../docket4x2/depth/wallscan.c`) on the unreflected table `---0LB_1LB0LC_1LA0RD_1RD1RC`, with
these settings:
- every no-`000` word ending in 1, entered in `C` or `D` on cell 1 with the wall at cell 0;
- the `D` glider (`D` on a blank with only blanks to its right) is detected exactly and left out.

Results:
- **Depth over the runs that halt or come back:** 1 to 9 cells, then 2 from 10 to 27, then
  **3 from 28 to 30** (53.8M words at 30).
- **The first counterexample:** `0011110011011011110011011111`, entered in `D`, reaches 3 cells
  past the word's last 1. It then halts inside the word after 367 steps; Python confirms it.

This refutes the depth-2 tail invariant that heavy5's route to `Wall000` used. It does not
refute `Wall000`.

**The Lean change.** `Depth` in `H21.lean` and `H29.lean` now asks for some bound per start,
`∃ z, … ≤ z`, which is what `Depth.exc_of_depth` takes. The constant is gone and the docstrings
say why. `decided_of_depth` keeps its name and shape.

(2026-12-31: the `Depth` routes, `decided_of_depth` and `Heavy/Depth.lean` were removed. #29 is
decided by scans, #21 is reduced by scans to `H21/Rounds.lean`; git history has the old route.)

## 7. Where this leaves #21 and #29 [synthesis]

`Depth`, in its `∃ z` form, now says just that every excursion stays bounded. With the frontier
potential, that amounts to "every excursion halts or comes back", the whole problem. The depth
grows by a cell or a few at word lengths that roughly double: #29 at 4, 5, 10 and 22 cells; #21
at 4, 6 and 21. That pattern looks like the digit count of a counter whose value grows with the
word. A proof therefore needs a counter reading, as #44 had (§8.3-8.4 of `4x2-steppot.md`), not
a fence.

What this lane ruled out for #21, all in §3-§5:
- exact crossing-sequence fixpoints, forward and backward;
- pushdown `post*` with an exact right stack and a `k`-suffix left DFA, which is in danger for
  every `k` up to 12, and fake danger now looks expected, since real danger exists past 20 cells;
- linear value readings of the calls: a least-squares fit over all 9-cell words leaves only the
  trivial solution, so no weights make a call's effect constant (`sem.py`, `fitw.py`, scratch).

Leads:
- **#29.** In the pair picture of §9.5 in `4x2-steppot.md`, the `111` shifts come in rightward
  cascades three cells apart (`p29rot.py` on the 22-cell counterexample: shifts at 2, 9, 12,
  ..., 20, then 5, 8, ..., 23, then 10, 13, ..., 25). Each cascade is a carry that ends by
  extending the frontier. Counting cascades against the word's 1s would be the natural measure.
- **#21.** The tape shape of §4 (no `11` left of the head, no `00` in the visited right part)
  holds on every excursion and is the obvious frame for a counter.
