# (4, 2): the N bouncers and translated cyclers that windows don't reach (2026-12-28)

The 44 N holes of `../data/4x2-holes-left.tsv` (138 left after `SweepBatch`)
that the bouncers lane (`4x2-bouncers.md`) left as bouncers or translated
cyclers: by its survey (`../data/4x2-bouncers-survey.tsv`) 8 clean bouncers
(B), 16 bouncers with translated cyclers (BT), 20 translated cyclers only (T).
The 6 that halt from everywhere are the defects lane's, the 2 counters the
counters lane's.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch under the session scratchpad `guess/`.

## Log

### 1. Two machines by hand: the "translated cyclers" here are bouncers [ran, hand]

`0LA1LB_1RC0LC_1LA0RD_1RB---` (T; 17 transitions left over its 4 x 1 closed
set). Its only non-halting fate is `A` running left into the blank, so
"translated cycler" in the survey means that glider. Its slowest random
starts are bouncers: a long left sweep `A1 B1 C0` turns the stretch next to
the head into `(10)*`, eats a cell or so of the left garbage, and a rightward
zigzag (turns every 1 to 5 steps) turns it back into `(0110)*`/`(1100)*`
up to the right end, where it turns. The 17 left are four local cycles in the
catch-all class (left state 2, right state 0): `B0 C1 D0` right over `010`,
`B1 C1 D0` right over a run of 1s, `A1 B1 C0` left over `110`, and `A0`.
For a level `sum_left f_L(x) + sum_right f_R(x)` + class term the four give
`e < c < a` from three of them and `a < e` from the fourth, so no such level is
strict anywhere; the four are told apart only by what lies ahead, which a
one-state right automaton does not see.

`1LB---_1LC0RD_1LA1LD_1RB0RB` (T; 5 left with the sweep search). A one-sided
bouncer: `G 0^k` with the head at the right end, a left sweep `A0 B0 C0`
writes `1^k`, meets the last 1 of `G` in phase `k mod 3` (`A` halts, `B`
clears it, `C` moves it one cell left), a right sweep `B1 D1` writes `0^k`
back, and a dance of about 12 steps at the right end grows the stretch by 3.
A garbage level that is weak at every step but one [hand]: cells up to the
nearest 1 on the left plus cells up to the nearest 0 on the right (the clean
run next to the head is `0*` on the left and `1*` on the right, whichever way
the sweep goes). The one step it fails is `D0 -> 1RB`, which plants a 1 next
to the head and moves "the nearest 1" over the whole clean stretch; in the
dance that 1 is temporary. Written in a basis where the inequality
`upto_1 <= extent` is a coefficient (cells up to the nearest 1, cells after
it), the exact check passes everything but those `D0` steps
(`scratch guess/hand_m*.py`).

(Both, and `---0LB_1LC1RB_0RC1LD_0RB1LA`, were since ranked by the defects
lane with its alignment patterns O3+Z3 through `--sweep`; `DefectBatch` on its
branch. Dropped from this slice: 41 left.)

### 2. Levels by linear programming over fixed features, again [ran, dead]

`docket4x2/lplevels.py`: the closed set and partial levels that `utmost rank`
now writes with `UTMOST_RANK_PARTIAL=FILE` (a diagnostic in `rank_cmd.rs`),
then levels by LP with the side weighted automata fixed (constant, seen,
extent, symbol counts, side-state counts and events, moments, pair and triple
counts with the automaton's own memory, and partitions of the support at the
nearest one or two `y`s). This is the everywhere lane's `evlp.py` idea with
more features. On the two machines of section 1 it finds nothing after the
SAT levels, and from scratch it stops where SAT goes on: SAT's levels let
coordinate 0 grow (doubling), which fixed features with a constant coordinate
can't. Kept for the record, not pursued.

### 3. Side automata from a run and its boundary [ran]

`docket4x2/gsides.py y,p,w y',p',w'`: per side, an automaton that knows the
length of the run of `y` next to the head (exactly below `p`, then mod `p`)
and the `w` cells before that run, however far away, or that the far part is
blank. `UTMOST_RANK_SIDES=FILE` (`rank_cmd.rs`) refines the closed set by it
as `--refine` does by a pattern. On `1LB---_1LC0RD_1LA1LD_1RB0RB`, `0,3,2`
left and `1,2,1` right: 7 left with `--sweep` (37 x 12 and 19 x 8 states),
against 5 to 30 with windows. Superseded there by the defects lane's ranks.

### 4. Guessing automata and the alignment patterns on the rest [ran] [open]

`gsides.py` has two more side automata. `alt,p,w` follows the alternating
stretch next to the head: its length (exact below `p`, then mod `p`), the
symbol nearest the head, and the `w` cells of the wall before it. `blk,u,p,w`
is the subset construction of the automaton that guesses the phase of a
block `u` (the nondeterministic guess of section 1 of the brief, made
deterministic). It keeps the phases of `u` the stretch next to the head is
consistent with, the stretch's length, and the wall. Both feed
`UTMOST_RANK_SIDES` and combine with `--refine` patterns (the product).

- **`alt` on the 8 clean bouncers, `--sweep`, 30 s each.** No ranks. With
  `alt,2,1`, between 161 left (`1LB---_0RC1LD_0LA1RB_1LC0RC`) and 6508. With
  `alt,2,2` and `alt,4,2` it is worse, because the class sets get large
  (up to 40,880 classes). By comparison, the one-cell window leaves 100 to
  3,045 on these machines.
- **The defect count in `0LB---_0LC0RD_1LD1LB_1RB1LA` [ran, hand].** Count
  the walls (adjacent equal cells inside the support). Some potential on
  (state, window of radius 1) makes walls plus that potential
  non-increasing on every interior step. In the window graph, whose edges
  carry the change in walls, no cycle has positive weight (`wallpot.py`;
  this holds at radius 1, 2 and 3). The level is strict on 18 of the 56
  radius-1 edges. So the defects really are a Lyapunov function up to a
  local correction, and the LP of section 2 with pair counts finds it as
  its first level (strict on 1,432 of 3,166 transitions). After that it
  finds nothing, even with pair counts by distance parity (`ppairs`,
  feature dimension 7). The 1,734 left are made of left sweeps over `(10)*`
  (two-step class cycles), the four-step zigzag `A0 B0 C0 D1`, and short
  cycles at the ends. What the rank lacks is the second level: how far a
  wall still has to travel, measured on a tape that grows at both ends.
- **Alignment patterns (O3+Z3, `--sweep`) on the 12 machines that the
  bouncers lane's windows left at 100 or fewer.** No ranks: 42 to 1,344
  left at 25 s. At 100 s nothing changes, because the search spends its
  conflict budget before the time runs out. Adding the one-cell window
  (O3+W1, Z3+W1, O3+Z3+W1) to the six nearest still gives no ranks:
  - `0LA1LB_1RC1LA_1RD0RB_1LB---` and `..._1RA---`: 16 left with O3+W1,
    against 14 with W1 alone;
  - `0LA1LB_1RC0LA_0LA0RD_1RB---`: 33 left;
  - `0LA1LB_1RC0LC_0LA0RD_1RB---`: 23 left with Z3+W1.
- **`0LA1LB_1RC0LC_0LA0RD_1RB---` [ran, hand].** This is the sibling of
  the O3+Z3 machine, differing in `C0 = 0LA`. Its slowest halts grow as
  about `3L^2`: 196k steps at `L = 256`, with no doubling. The frame is
  period 3 (`(101)*` at the left end, growing; `(100)*` with moving
  defects to the right). With O3+Z3 there are 42 left. They are one
  zigzag, `D0 -> 1RB`, `B1 -> 0LC`, `C1 -> 0RD`, which crosses a run of 1s
  on the right without changing it. In those transitions the right side
  state (30 states) lumps the run together with the garbage beyond it, so
  one source class goes to 3 to 6 targets. Right-run automata on top of
  O3+Z3 (`- 1,3,3`, `- 1,6,3`, `blk,011,3,1 1,3,3`) leave 37 to 142.
- **`0LA1LB_1RC1LA_1RD0RB_1LB---` (14 left with W1) [ran].** Its 14 are
  all next to the far ends. The minimized left automaton's state 0 is the
  blank together with words that read as blank (`11`, `100`), so `A1`
  moves into a "blank" left side that isn't one. This is lumping in the
  closed set, not a missing level.

No Collatz-like behaviour turned up in any of these. The slow halts are
quadratic bouncers, and none is a residue map.
