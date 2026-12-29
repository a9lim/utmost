# (4, 2): the easiest `hE` holes by hand (2026-12-29)

The easy lane. Targets from the narrow survey (`4x2-narrow.md` §4,
`../data/4x2-narrow-exempt.tsv`): #2 `1LB---_1RC0LD_1LD0RD_1LA0RC`, then #6
`1LA0LB_0LC---_0RA1RD_0RD0RC`, then #3 `---1LB_0RC1RD_1RB1RC_1LA0LD`. #2 is an emitted
exempt rank plus a hand proof of `hE`; #6 turned out to need none (§4). Modules under `lean/Decidability/M4N2/Narrow/`, batch
root `lean/NarrowBatch.lean`, rows in `../data/4x2-narrow-proved.tsv`. Scratch scripts are in
the lane's scratchpad (`sim.py`, `sym.py`: a simulator on Lean's zipper with symbolic tails,
which prints the exact tape each `rfl` run lemma has to state).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing seen. #2 is a finite composition of passes, with no counter in it. #6 cuts long runs
into 1-gaps and #3 is a binary increment on a thin language; neither has an arithmetic map
like `3x+1`.

## Log

### 1. #2 `1LB---_1RC0LD_1LD0RD_1LA0RC`: three rounds and no measure [hand, ran]

`A`: 0 → 1LB, 1 halts. `B`: 0 → 1RC, 1 → 0LD. `C`: 0 → 1LD, 1 → 0RD. `D`: 0 → 1LA,
1 → 0RC. Closed set: evtc's nine patterns, the orbit of the left-end cycler `D:[0]0.*`.

**Exemption.** `C:.*[0] D:.*1[0]` ranks in 12 levels, 6.2 KB, 0.2 s, 8 classes;
`C:.*[0] D:.*[0]` in 8 levels, 4.6 KB; `C:.*[0]` alone doesn't rank; the regrown
`C:.*000100[0] D:.*0^18 1[0]` takes 11 levels but 17 KB, and the hand proof would be the same.
`D:.*1[0]` halts in 2 steps (`D0` then `A1`). So `hE` is: `C` on a blank at the right end of the
tape, with any word `w` on the left, settles (`F w`).

**The round.** Read `w` nearest first. Writing `P x v Y` for `D` reading `x` with left `v` and
right `0 Y`:

- Prefix: `F (1 u)` comes back after 8 steps as `F (0 0 1 u)`; `F (0 1 u)` halts (3 steps),
  `F (0 0 0 u)` halts (18 steps); `F (0 0 1 x u)` is `P x u 111` after 4 steps.
- Pass: `D` walks left over 3-cell blocks (nearest first). `000` and `101` put `111` in front
  of `Y`, `001` puts `110` (9, 5 and 3 steps). `01·` halts (2 steps), `11·` halts (4 steps),
  the left end is the cycler (closed). `100` (8 steps) starts a right sweep, with left
  `0 0 0 1 v`. So `Y` is always `(111 | 110)* 111`.
- Sweep: `C` and `D` alternate right over `Y`, erasing, every cell flips the phase, so block `j`
  of `Y` is read in phase `D` for even `j` and `C` for odd `j`. A `111` block leaves `000`; the
  `0` of a `110` block bounces once and leaves a mark, two cells back when `D` reads it and
  three when `C` does. Grouped as the next pass will read it (cell `3j` and the two before
  it), block `j` of `Y` becomes `000` (for `111`), `100` (`110`, even `j`) or `010` (`110`, odd
  `j`). After the last block (`111`): in phase `C` the head is at `F (0 0 0 …)`, which halts; in
  phase `D` it takes 5 more steps to `F (0 0 1 G_{k-1} … G_0 0 1 v)`, the `G_j` being those
  regrouped blocks.

**Three rounds.** Round 2 starts from `F (0 0 1 · gs · 0 1 v)` with `gs` over `{000, 100, 010}`.
Its pass walks the `000`s, halts at `010` or at the closing `0 1`, and at a `100` sweeps a `Y`
of `111`s only. That sweep leaves only `000`s, so round 3 is
`F (0 0 1 · 0^(3m) · 0 1 v')`, whose pass walks the zeros and halts at `0 1`. The unread rest
`v` of the original word is never read again after round 1. Parity never has to be tracked:
both ends of every sweep settle, one by halting and one by the next round. Hence at most three
sweeps, matching the narrow lane's count of 3 visits that holds still to 18 cells.

Plan for Lean: run lemmas by `rfl` for each block and phase, a pass lemma by strong induction
on the length of the left word, a sweep lemma by induction on the block list of `Y` with the
phase as a `Bool`, then rounds 3, 2 and 1 in that order. No measure beyond list length.

### 2. #2 closed in Lean [lean]

`lean/Decidability/M4N2/Narrow/N2.lean` (`NarrowBatch`), about 500 lines, of which the emitted
certificate is 50. `decided` on `[propext, Quot.sound]`, `code_eq` (4,125,080,097) by
`decide +kernel`. The module checks in about 2 s; `lake build NarrowBatch` on the Mac, 17 jobs
(the rest cached), 0.74 GB peak. The emitted block reproduces from the command in its doc
comment (checked by diff).

The proof is the plan of §1 with nothing added: `run_*` lemmas by `rfl` (after `cases` on the
one list the last step moves onto), `pass1` by structural recursion three cells at a time
with the 8-way case split in the non-recursive `step1`, `sweep` by recursion on the block list
of `Y`, then `round3`, `pass2`/`round2`, `case100`. The one snag: a `cases` on `flatY ys`
inside a run lemma doesn't rewrite the `flatY (b :: ys)` on the left, so the sweep's run
lemmas take the rest `r` as a plain list (`sw_t`, `sw_s`) and `sw_step` matches the blocks.
No `Classical.choice` turned up, so no helper shuffling was needed.

### 3. #6 `1LA0LB_0LC---_0RA1RD_0RD0RC`: visits grow, but a gap potential falls [ran, hand]

`A`: 0 → 1LA, 1 → 0LB. `B`: 0 → 0LC, 1 halts. `C`: 0 → 0RA, 1 → 1RD. `D`: 0 → 0RD,
1 → 0RC. Closed set: evtc's two patterns, `D:.*[0]` (D runs right over blanks) and `A:[0].*`
(A runs left over blanks). `A:.*[0]` ranks (6 levels, 2.3 KB); so does the survey's
`A:.*00[0]` (8 levels), with the same `hE` underneath.

**Visits are not bounded.** Over all words of L cells (C, `v6.c` in the scratchpad), the most
returns to `A:.*[0]` are 3 at 8-10 cells, 4 at 12-18, 5 at 20-22: the word
`1010100001010000101000010100` (nearest first) makes 6, one more per `0000101` unit. So `hE`
needs a measure.

**Gap form.** Write the left word nearest first as gaps `g_1, g_2, …` (the 0s before each 1).
- The sweep: `A` turns 0s into 1s going left; at a 1 it looks at the next gap: `0` halts,
  `≥ 2` lets it pass (the 1 and the two 0s after it become `0 1 1`), `1` starts a right walk.
  No 1 left: the cycler `A:[0].*`.
- What the sweep leaves on its right is `1^{g_j} 0 1^{g_{j-1}} 0 … 0 1^{g_1+1}`: the gaps
  again, as runs of 1s.
- The walk (`D`/`C` right) flips its phase at every 1 and erases every other one; a block of
  even length is crossed in phase `D` and the separator passed; after an odd block, `C` meets
  the separator and turns, and a zigzag follows (a short left sweep that restarts the walk
  one cell on, or for a block of 3 carries on left). At the right end: phase `D` is the
  cycler `D:.*[0]`, phase `C` is the next visit, two cells right of the last.
- The visit map, tabulated (`gmap6.py`): for a prefix of even gaps `g_i = 2m_i` before the
  first 1-gap, `[p, 1, X] → [2, 1^{m_1-1}, …, 2, 1^{m_j-1}, 3, X]`; odd gaps pair up through
  the zigzags (`[g_1 odd, g_2 odd ≥ 5]` visits, `[even, odd]` closes). `X` is not untouched
  in general: a block of 3 sends a sweep back past the walk's start into `X`.

**A potential over visits (LP, then checked).** `lp6b.py`: nonnegative weights on the gap
values for which every observed visit lowers `Φ = W₁(g_1) + Σ_{i≥2} W(g_i)`. The least such,
doubled: `W(0) = 0, W(1) = 2, W(2) = W(3) = 0`, `W(g) = g - 2` for even `g ≥ 4`, `g - 4` for
odd `g ≥ 5`; for the first gap `W₁(0) = 2, W₁(1) = 0`, otherwise the same. `Φ` falls on every
visit over all words of 16 cells (19,970 visits) and on 20,000 periodic words with chains up
to 10 visits (25,040 visits), none failing (`pot6.py`, `pot6b.py`).

**The macro step, in closed form [ran].** The unit that makes a clean induction is not the
visit but the *sweep start*: `A` right after `D` read a 1 and `C` a 0 (the walk turning). A
visit is the sweep start with nothing to its right. At a sweep start write the cells from the
head leftward as gaps `g_1, g_2, …` (head included) and the right side as runs of 1s
`b_1, b_2, …` separated by single 0s (a run of 0 is two 0s in a row). Then (`macro6.py`):
- the sweep passes `g_2, …, g_j ≥ 2` and halts at a 0-gap, ends in the cycler past the last 1,
  or at the first 1-gap `g_{j+1} = 1` turns into a walk over the runs
  `B = [g_j, …, g_2, g_1 + b_1, b_2, …]`;
- the walk crosses even runs; no odd run is the cycler `D:.*[0]`; at the first odd run
  `c = B_i` the next sweep starts, with right side `[B_{i+1} - 1, B_{i+2}, …]` (head on the 1
  that begins `B_{i+1}`), or `[B_{i+2}, …]` (head on a 0) when `B_{i+1}` is 0 or absent;
- the new left word is `h 0 0 (10)^{(c-1)/2} 0 (10)^{B_{i-1}/2} … 0 (10)^{B_1/2} 0 0 1`
  followed by `g_{j+2}, …`: every run before `c` becomes a string of 1-gaps.

This matches the simulator on all 44,890 sweep starts from words of up to 14 cells and on
9,189 more from random gap words, none failing. Over these steps an additive potential (one
weight per gap value, the first gap's apart, one per run value, the first run's apart) exists
on every sample tried (MILP `milpm.py`: about twice the length, with corrections for the
small values and for parity), but no simple one: `W = V` with the first weights tied too is
infeasible. A hand proof would be this step as list lemmas plus that potential, about three
times #2's size.

### 4. #6 closed in Lean, by an ordinary rank over run-parsing sides [ran, lean]

The macro step says what a rank needs to read: the lengths of the 0-runs on the left and of
the 1-runs on the right, by class (0, 1, 2, 3, even `≥ 4`, odd `≥ 5`), each relative to the
head. Side automata that parse exactly that (left, from the far end: blank so far, or the
0-run since the last 1 by class, 7 states; right: blank so far, one 0 or more after a run, or
the 1-run in progress by class, 8 states), given to `utmost rank --sweep` through
`UTMOST_RANK_SIDES` with evtc's closed set and nothing exempt: **19 levels, 754 class
transitions, 3.2 s, 35 MB, 10.5 KB of Lean.** No exemption and no hand proof. (Run-length
sides on both sides, as in the first try, leave 569 transitions after the LP; the right side
has to parse runs of 1s.) The emitted block reproduces byte for byte from the command in the
module's header.

- Module `lean/Decidability/M4N2/Narrow/N6.lean`: the emitted block, `decider` =
  `Rank.decide machineClosed machineRank machine`, `code_eq : machine.code = 3745612098` by
  `decide +kernel`, `decided` for `TM.ofCode 4 2 3745612098`.
- `NarrowBatch` imports it; row in `../data/4x2-narrow-proved.tsv`.
- `lockf -k .git/heavy-build.lock lake build NarrowBatch`: 18 jobs, 3.7 s wall, 1.27 GB peak
  resident; `N2.decided` and `N6.decided` both on `[propext, Quot.sound]`.

The lesson may carry: when the exempt rank's `hE` turns out to need a measure over run
lengths, side automata that parse those runs may let the sweep find the whole rank, as H5's
counter parse did (`4x2-frontier.md` §5). Here it took no LP at all.

### 5. #3 closed the same way [ran, lean]

`---1LB_0RC1RD_1RB1RC_1LA0LD` (code 252,724,299), the binary increment whose visits grow
(`4x2-narrow.md` §4). The same parse, with the run classes chosen per side and symbol, over
evtc's closed set (`B:.*[0]`, `C:.*[0]`) and nothing exempt. A grid of 25 side pairs
(`0=K.P` per symbol, K exact lengths then the tail mod P; `../docket4x2/runsides.py`):

- left 1-runs `1, 2, 3, even, odd` and 0-runs `1, ≥ 2` (`--L 0=1.1,1=3.2`), right 0-runs
  `1..4, even, odd` and 1-runs `1, ≥ 2` (`--R 0=4.2,1=1.1`): **13 levels, 8 × 9 sides, 1.3 s,
  36 MB, 10.2 KB of Lean**; the module's choice.
- also ranking: `L 1=3.2` with `R 1=3.2` (13 levels, 4.5 s); `L 0=3.2,1=3.2` with
  `R 0=4.2` or `R 1=3.2`; `L 0=4.2` with `R 0=3.2,1=3.2` (14 levels).
- the other 19 pairs leave 7 to 178 class transitions.

So the carry runs (1s on the left, where `D` increments) and the 0-runs on the right are what
the rank reads. Module `lean/Decidability/M4N2/Narrow/N3.lean`, in `NarrowBatch`; row in
`../data/4x2-narrow-proved.tsv`. `lake build NarrowBatch` (N2, N3, N6): 19 jobs, 3.2 s wall,
1.30 GB peak resident, all three `decided` on `[propext, Quot.sound]`.

`../docket4x2/runsides.py MACHINE` with `--L`/`--R` is the tool: it builds the parse, takes
evtc's closed set, and runs the sweep; with `--lean` it prints the emitted block, which for
#3 and #6 is byte for byte the modules'.

### 6. Survey of run-parse ranks over the open holes, first pass [ran]

Main's `../data/4x2-holes-left.tsv` (88, less #2, #3, #6: 85 holes), the two side pairs that
ranked #6 (`n6`: `--L 0=3.2,1=0.1 --R 0=1.1,1=3.2`) and #3 (`n3`: `--L 0=1.1,1=3.2
--R 0=4.2,1=1.1`), evtc's closed set, 5 s a try, two threads at nice 12, on the Mac
(`../docket4x2/runsides_survey.py`; rows in `../data/4x2-runsides-survey.tsv`). 837 CPU-s in
all.

- **No rank.** Of the 156 tries with a closed set, 153 hit the 5 s limit before the search
  ended and 3 ran out of levels (`n6` on `---0LB_1RC0LD_0RB1RB_1LB0LA`,
  `---0LB_1RC0LD_1RB0RB_0LA1LB`, `---1LB_0LA1RC_1RD0LC_0RC1LA`: 7, 9, 26 class
  transitions left).
- evtc finds no closed set for 7 (`no-evtc` rows: six N, one T); these would need the noclosed
  lane's hand sets.
- #6 ranked in 3.2 s and #3 in 1.3 s, so the pass rules out ranks this cheap for these two
  pairs and says nothing about slower ones: the 153 timeouts are open.

The full grid for jobe: the 25 pairs of five specs a side, with a longer limit (85 × 25 tries;
at 30 s, up to about 18 CPU-hours, 2-3 hours on 8 threads):

```bash
S='0=3.2,1=0.1 0=1.1,1=3.2 0=3.2,1=3.2 0=4.2,1=1.1 0=1.1,1=4.2'
C=(); i=0; for l in ${=S}; do for r in ${=S}; do C+=("g$i:$l:$r"); i=$((i+1)); done; done
RUNSIDES_CLOSED=~/scratch/runsides-closed python3 decidability/docket4x2/runsides_survey.py \
  decidability/data/4x2-runsides-survey.tsv 30 65000 8 "${C[@]}"
```

(zsh; in bash `for l in $S`.) The driver skips tries already in the TSV, so it resumes, and
the `n6` and `n3` rows above are not the same names as `g0`..`g24`, which will re-run those
pairs at the longer limit. A hit's Lean comes from `runsides.py --L … --R … --lean -- MACHINE`.
