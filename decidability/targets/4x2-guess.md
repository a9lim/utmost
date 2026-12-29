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
