# (4, 2): seas, third lane, S2's right half and S3 (2026-12-29)

The last two mark-in-a-sea bouncers. S1 and S4 are closed in `SeasBatch` (`4x2-seas.md` §1,
`4x2-seas2.md` §1-§2). S2 is reduced in Lean to `RightHalf` (`4x2-seas2.md` §3,
`lean/Decidability/M4N2/Seas/S2.lean`); S3 is open (`4x2-seas.md` §4). Scripts in
`../docket4x2/seas/` (new ones prefixed `s2c`, `s3c`).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing yet.

## Log

### 1. S2's right half as a launch-level system [hand, ran]

`A`: 0 → 1LB, 1 halts. `B`: 0 → 0RC, 1 → 0LD. `C`: 0 → 1RB, 1 → 1RA. `D`: 0 → 0LB, 1 → 0LC.

**Launch states.** Every non-settled run of the right half passes through *launches*, `B` on a 0
entered moving left. Describe a launch by its cell `x`, the word `U` left of `x` (nearest first,
blank beyond) and the marks `M`, the 1s right of `x` (isolated, `x + 1 ∉ M`, zeros between).

**Right sweep** from `x`: `B`/`C` write `0 1 0 1 …`; at the nearest mark `d`:
- `d − x` odd (`C` reads it): *turn*. `A` checks `d + 1`: a 1 halts; else the mark moves to
  `d + 1`, and the left sweep (`B` erasing the `C` cells, `D` passing the `B` cells) clears
  `x..d` and enters `U` in phase `B` at `x − 1`. When `d = max M` this turn is the right-end
  `A` visit, with left word `(1 0)^((d−x+1)/2) U`.
- `d − x` even (`B` reads it): *flip*. `B` erases it, `D` on the `C` cell before it erases that
  and `C` writes 1 one further left, then `B`, `C` go on: a relaunch at `d − 1` with left word
  `1 (1 0)^((d−x−2)/2) U` and marks `M \ {d}` (the cell `d` gets the sweep's 1 again).
- no mark: the right cycler (`BC:.*[0]`, closed).

**Left sweep** through `U` (phase `B` first), a transducer that reads leftward:
- `B` on 1: erase, phase `D`. `B` on 0: *B-launch* there, new `U` = the rest.
- `D` on 0: phase `B`. `D` on `1 1`: a *stray*: the first stays as a new mark, the second is
  erased, phase `D` again. `D` on `1 0`: *D-launch* at the 1 (erased), new `U` = `1 ::` rest
  (the 0 becomes 1: `D`→`C` on 0 writes it, then `B` on the erased cell launches).

**Exits:** `U` blank with the nearest mark at odd offset is `left_settles` (any `w` beyond);
no marks is the cycler; a turn onto `d + 1` next to a mark halts. Model `s2abs.py`, checked
against the machine on every `L` up to 14 cells (32,767 words, outcomes identical: 23,475
cycler, 7,732 left half, 1,560 halt) [ran].

Parities: all `D` cells of one left sweep share a parity (a stray consumes two cells), so strays
sit at `D` parity; after a turn at `d` the moved mark `d + 1` is at the new sweep's `D` parity.
A right sweep reading marks `m_1 < m_2 < …` flips while they alternate in parity starting with
the wrong one, and turns at the first mark at even distance from the previous (or at odd offset
from the launch, for the first).

### 2. S2: the left word is a stack of defects on untouched junk [ran, hand]

At every launch the left word is `U = P ++ S`, `S` a suffix of the original word (untouched)
and `P ∈ (1 (1 0)*)*`, a stack of *defects* `D_j = 1 (1 0)^j` [ran: every launch from every
`L` to 12 cells and 30,000 random `L` to 80 cells]. Flips push defects (`j = (d − x − 2)/2`,
or `(gap − 1)/2` for a later flip in the same sweep); a D-launch writes `D_0 = 1`.

**The left sweep on the stack** has two phases, β (`B`, or `D` on a defect whose leading 1 a
stray already erased) and δ (`D`):
- β on `D_j`, `j ≥ 1`: D-launch at its second cell; the top becomes `D_(j−1)`.
- β on `D_0`: pop, no stray, go δ.
- δ on any `D_j`: pop it with one stray (its leading 1), go β. (`D_0` in δ erases the next
  defect's leading 1, which is why that one is entered in β with its 1 gone.)
- reaching `S`: the junk transducer of §1 takes over, and consumes at least one cell of `S`.

Every launch inside the stack is a D-launch, at a `D` cell, and every stray and the walking mark
are at `D` parity, so the right sweep's first mark is always flipped: at least one flip.

**A measure** [hand]: `(|S|, K + N, N)` lexicographic, `K` the number of defects, `N` the
number of marks. A flip trades a mark for a defect (`K + N` unchanged, `N` down). A sweep that
stops in the stack at depth `i` pops `k − i` defects and makes `(k − i)/2` strays, so `K + N`
falls by `(k − i)/2`; one that stops at the top (`i = k`) pops nothing and still flips, so `N`
falls. A sweep that reaches `S` shortens it. The one case that neither pops nor shortens: `S`
blank and the sweep reaching the bottom `D_0` in δ, which D-launches one cell further out; it
popped `k ≥ 2` defects for `k/2 − 1` strays, so `K + N` falls. Reaching blank `S` otherwise is
a B-launch on a blank left word, with every mark at odd offset: the left half.


The stack model (`s2c_stack.py`) agrees with `s2c_abs.py` on every outcome, and the measure
falls strictly at every launch-to-launch step, on every `L` to 14 cells and 30,000 random `L`
of 5-80 cells (39,937 cycler, 17,532 left half, 5,298 halt; 0 mismatches, 0 failures) [ran].

### 3. S2 closed in Lean [lean]

`rightHalf : RightHalf` in `lean/Decidability/M4N2/Seas/S2.lean`, so the module now states
`decided : MachineDecidedBy (TM.ofCode 4 2 4113732389) decider`, as S4 does, and has a row in
`4x2-seas-proved.tsv`. `lake build SeasBatch` under the heavy-build lock: S2 built in 5.3 s
(whole batch 5.6 s wall, peak RSS 1.5 GB), axioms `[propext, Quot.sound]` for S1, S2, S4.

The proof is §2 made exact, with no positions:
- A launch is `B ⟨stk P S, 0, R⟩`, `stk` the defects on the junk; the left sweep's phases are
  `beta`/`delta`, `B`/`D` reading `stk P S` through `atL` (head on its first cell, blank if
  empty). Seven step lemmas, all `rfl` (some after `cases` on the left list): `B` on 1, `D` on
  0, `D` on `1 1` (4 steps, a stray), `D` on `1 0` (2 steps, a launch), `B` on `1 0`, `B` on a
  defect `1 1 0` (3 steps, a launch), the flip (5 steps).
- Parity replaces positions: in phase `B` the right half-tape is `0^(2k) 1 …` (`BPar`), in
  phase `D` it is `0^(2k+1) 1 …` (`DPar`); `Inv`: a launch with an empty stack has `BPar`, one
  with a stack has `DPar` (so it flips).
- The measure is carried as two hypotheses: `Good s t u` (every launch `≤lex (s, t, u)` with
  `Inv` settles) for phase `B`, `GoodT s t` (every launch with `|S| < s`, or `|S| = s` and
  `K + N ≤ t`) for phase `D`, since a `D`-pop trades a defect for a stray and raises `N`.
  `Claims P S` (both phases settle, given those) is proved by one induction on `|stk P S|`
  (`sweep_step`), the flips by induction on the right half-tape (`flip_ok`), and `launch_all` by
  a three-level strong induction (`lex3`).
- `omega` proves goals containing `∧` with `Classical.choice`; `le3_of`/`lt3_of`/`ltT_of` split
  the lexicographic goals into implications first (the `meas` macro), which keeps the axioms to
  `[propext, Quot.sound]`.

### 4. S3 `---1LB_1RC1LC_0LA1RD_1RB0RB`: one bounce as a token rewrite [hand, ran]

The machine: `A` 0 halts, 1 → `1LB`; `B` always writes 1 (0 → `1RC`, 1 → `1LC`); `C` never
writes (0 → `0LA`, 1 → `1RD`); `D` flips (0 → `1RB`, 1 → `0RB`). The exempt visit is
`B:.*10111[0]` (`4x2-seas2.md`), `B` on the blank right end with the left word, nearest
first, `W = 1110 :: X`, `X = 1 …`; the clean bouncer is `X = (110)^k 111`. Write
`X = (110)^k V`, `V` the junk past the body.

One bounce, from `B⟨1110 :: X, 0, []⟩` [hand, checked by `s3cmp.py` below]:

- **Right turn** (11 steps) to `A` on the first cell of `X`, with right word `R0 = 011010`.
- **Left pass.** `A` reads `X` nearest-first as tokens: `T1 = 110` (3 steps, unchanged, the
  right word gains `011`), `T2 = 11` followed by 1 (6-step zigzag, the middle cell becomes 0,
  `A` lands on the third cell; the right word gains `01`), `T3 = 10`, the turn (`B` writes 1
  on the 0, then `D` heads right). `A` on 0 or blank halts. The body blocks are `T1`s.
- **Right pass**, from the last token back to `R0`, in state `B` or `D`: `(D, T2)` → `B`,
  output `01`; `(B, T2)` → `D`, output `11`; `(B, T1)` → `B`, output `011`; `(D, T1)` is a
  sub-bounce: the cells to its right (`1`, then the outputs so far, then the tail) are
  rescanned as a fresh left pass, and its tokens and then a `T2` stand for that `T1`.
- **End.** `(B, R0)` gives the next exempt visit, `W' = 1110 :: X'` with
  `X' = 11 ++ out ++ 11 ++ rest`; `(D, R0)` is a sub-bounce on the right word, which ends
  with prefix `111` (state `B`) or `01` (state `D`), the latter a visit outside the exempt
  form (left word `01110 …`).

`s3tok.py` (this model) against `s3m.py` (the machine, run to its next `B` on the blank right
end) on every `X = 1 …` to 15 cells: 21,733 next visits and 11,034 halts, all agreeing, 0
mismatches [ran]. Most junk does not come back exempt at all: of the same words, 22,930 next
visits are `B:.*01110[0]`, a TC-shaped right end (the hand closed set has those patterns), so
the exempt family is mostly about the words that do return.

**No simple measure yet** [ran]. `|V|` falls at 8,495 exempt-to-exempt bounces and doesn't at
5,213 (to 14 cells); the failures are a sub-bounce reading past the junk into the body (e.g.
`V = 1011 → 1110111`, after which `111 0111 …` is a wall: one more bounce shortens it). Over
two bounces from a word with a wall (`V = 111 …`) `|V|` falls at 3,737 of 3,881 pairs; the
other 144 are short repeats like `111101 → 1110111 → 111111`. An LP for a potential on the far
end of `V` (`|V| + φ(last 4 cells)` falling every bounce) is infeasible. Random junk runs at
most ~25 exempt bounces before halting, leaving the form, or going clean, and the long runs
are `V = 111 0^j w` losing one 0 per bounce (the body grows by one block each time).

### 5. S3: no ordinary rank over run-parsing sides [ran]

`runsides.py` (main's, from the easy lane, run against this worktree's `utmost` build) with the
hand closed set and nothing exempt, 48 side pairs (left: 0-runs `1.1, 2.1, 1.2, 3.2` × 1-runs
`1.1, 2.1, 3.1, 2.3, 3.3, 3.2`, right default; then the right grid with the best left): no rank,
158 to 216 class transitions left. evtc's closed set (the TC alone) can't rank either, since the
clean bouncer `B:111(011)*0111[0]` runs forever outside it (56 left).

The reason looks structural rather than a matter of the grid. With every exempt bounce the
body `(110)^k` gains a block at the near end while the junk `V` loses about a cell at its far
side, so a potential has to price body blocks at nothing (or less than what the junk pays) and
the junk's `110`s at something, and a side automaton reading the left half from its far end
can't tell them apart: the wall that separates them is the last long 1-run before the head.
An LP for a nonnegative linear potential per bounce, over run-class parses of the whole word,
is infeasible from either end; the same LP with the body skipped (read from the near end) is
feasible (§6). A weighted level could in principle carry the reversal (rational series are
closed under it), but the sweep search doesn't construct such levels.

### 6. S3: the wall, two rules, and a potential that falls [ran, hand]

Every exempt visit is `X = (110)^k V`. After one bounce from any `V`, the next `V` starts with
the **wall** `111` (all 5,286 exempt returns from wall-less `V` to 15 cells), and from then on
it stays (`s3wall.py`). On wall words `V = 111 w`:

- **0-rule** [hand, ran 66,356/66,356]: `w = 0 w'` gives `V' = 111 w'`, body `k + 1`. By hand:
  the left pass is `T1^k`, `T2`, then `T3` on the wall's third 1 and the 0; the right pass is
  `(D, T2) → B`, then `(B, T1)` through the body and `(B, R0)`, no sub-bounce, and
  `X' = 11 (011)^k 01 11 w' = (110)^(k+1) 111 w'`. The junk `w'` is never read.
- **1-rule**: `w = 1 w'` reads past the wall. Either it leaves the exempt form (halt, or the
  TC-shaped visit `B:.*01110[0]`, which enters the hand closed set at the next step as
  `C:.*011101[0]`), or `V' = 1110 w''` (body `k + 1`), which the 0-rule then takes to
  `111 w''`. One closed case by hand: the wall run `1^r 0 u` with `r ≡ 3 (mod 4)`,
  `r = 4i + 3`, turns at the end of the run with an odd number of `T2`s, reaches the body in
  `B`, and gives `V' = (1110)^i 111 u`. The other cases re-read the outputs (sub-bounces) and
  can run to the blank past the junk and extend it by a cell or two (`|V'| = |V|` or `|V| + 1`,
  44 such words to 15 cells; e.g. `111101 → 1110111 → 111111`).
- The exempt chain is short: the most bounces from a wall word of `n` cells is `n − 4`, for
  `111 0^(n−4) 1` (to `n = 19`), and random junk to 40 cells never runs past ~25. Nothing
  Collatz-like.

**A potential** [ran]: weight each cell of `V` past the wall's three by its symbol and its
position `p` in its run (nearest first): a 0 with `p ≥ 2` costs 1; a 1 costs 8 at `p = 1`, 0 at
`p = 2`, 2 at `p = 3`, 4 at `p = 4`, then 2 (odd `p`) or 3 (even `p`). It falls by at least 1 at
every exempt-to-exempt bounce: every `w` to 14 cells and 100,000 random words of 10-80 cells
(`../docket4x2/seas/s3c_mu.py`), and to 16 cells and another 100,000 in scratch, 0 failures. It
was fitted by LP to words up to 12 cells, and a sparser per-run fit (linear in run lengths plus
`r mod 4` classes) failed at 16 cells, so it is a fitted certificate rather than an understood
one; that `r mod 4` keeps appearing matches the 1-rule's case split.

**What a Lean proof would need.** `hE` (from `B:.*10111[0]`): the right turn (11 steps), the
token lemmas of the left pass (`T1`, `T2`, `T3`, halt), the four right-pass cases, and the
sub-bounce as a recursive rescan of `1 ++ outputs ++ tail`. That is the S2 shape with the
stack's defects replaced by a nested rescan. Then the induction on the potential has to follow
the potential through the recursion. The 0-rule alone is a short S4-style unit; the 1-rule is
the open part, and it wants a closed description in run lengths (mod 4) before Lean.
`../docket4x2/seas/s3c_tok.py` is the token model with the machine beside it (to 14 cells:
10,846 next visits and 5,537 halts agree).
