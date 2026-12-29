# (4, 2): the easiest `hE` holes by hand (2026-12-29)

The easy lane. Targets from the narrow survey (`4x2-narrow.md` §4,
`../data/4x2-narrow-exempt.tsv`): #2 `1LB---_1RC0LD_1LD0RD_1LA0RC`, then #6
`1LA0LB_0LC---_0RA1RD_0RD0RC`, then #3 `---1LB_0RC1RD_1RB1RC_1LA0LD`. Each is an emitted
exempt rank plus a hand proof of `hE`. Modules under `lean/Decidability/M4N2/Narrow/`, batch
root `lean/NarrowBatch.lean`, rows in `../data/4x2-narrow-proved.tsv`. Scratch scripts are in
the lane's scratchpad (`sim.py`, `sym.py`: a simulator on Lean's zipper with symbolic tails,
which prints the exact tape each `rfl` run lemma has to state).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing seen. #2 is a finite composition of passes, with no counter in it.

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
- The visit map, tabulated (`gmap6.py`): `[p, 1, X] → [p', 3, X]` with `X` untouched, where
  for even gaps `g_i = 2m_i` the image is `[2, 1^{m_1-1}, 2, 1^{m_2-1}, …, 2, 1^{m_j-1}]`; odd
  gaps pair up through the zigzags (`[g_1 odd, g_2 odd ≥ 5]` visits, `[even, odd]` closes,
  a gap of 3 sends the sweep on into `X`).

**A potential (LP, then checked).** `lp6b.py`: nonnegative weights on the gap values for which
every observed visit lowers `Φ = W₁(g_1) + Σ_{i≥2} W(g_i)`. The least such, doubled:
`W(0) = 0, W(1) = 2, W(2) = W(3) = 0`, `W(g) = g - 2` for even `g ≥ 4`, `g - 4` for odd
`g ≥ 5`; for the first gap `W₁(0) = 2, W₁(1) = 0`, otherwise the same. `Φ` falls on every
visit over all words of 16 cells (19,970 visits) and on 20,000 periodic words with chains
up to 10 visits (25,040 visits), none failing (`pot6.py`, `pot6b.py`). In the even case the
drop is exact: the `1 → 3` at the end pays 2, and each `2m → 2, 1^{m-1}` trades `2m - 2`
for `2(m-1)`.

So `hE` for #6 is an induction on `Φ` over the visit map. What a Lean proof needs is the
visit map itself with its zigzags, which is the bulk; §4 has where that went.
