# Rule 110 engines for finite rows: built, not found

Started 2026-12-28. Lane: the engines any finite-row layout of Rule 110
needs, built from parts rather than found by random seeds. (1) a stationary
or very slow `E`-family emitter at the right wall, (2) a left side
transparent to the `Ebar` invisibles, (3) a channel from Cook's halt to the
wall. Background: [`rule110-cook.md`](rule110-cook.md),
[`rule110-left.md`](rule110-left.md), [`rule110-wall.md`](rule110-wall.md),
[`rule110-halt.md`](rule110-halt.md); sibling lane on a swapped layout:
`rule110-swap.md`.

Scripts: [`scripts/rule110/engine/`](scripts/rule110/engine/) (they import
the wall lane's `lib.py`, `r110.py` from `../wall`).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read the four sibling notes. Choice of piece, first pass **[hand]**: (1)
  is the one every layout needs (the swapped layout still needs a sparse
  left-moving supply from the right), and it has a formulation that
  doesn't depend on luck: a stationary engine at the wall with period `T`
  is a space-time pattern that is `T`-periodic in every column, with the
  wall's columns (`1`, then `0`s) on the right and an outgoing `E`-family
  stream on the left. Fixing two columns of the stream at distance `K` from
  the wall and leaving the `K × T` cells in between free makes "does an
  engine of width `K` and period `T` exist?" a SAT instance. Any solution is
  an exact engine (the diagram satisfies the rule everywhere, so it is the
  evolution of its own `t = 0` row); UNSAT for a range of `(K, T)` is a
  bounded nonexistence result. Random seeds sample this space at a rate of
  about one structure per 2,500 seeds and only ever found Cook's gun; SAT
  searches it completely.
- Stream periods **[hand]**: a stream of `Ebar`s (period `(30, -8)`, width
  7) with two per period and spatial period `L` (two `Ebar`s per `L`
  cells) has `L ≡ 0 (mod 14)` (ether) and temporal period
  `T = 30 L / 8`, so `L = 28 n`, `T = 105 n`. One `Ebar` per period is the
  parity rule's impossibility (`4 T ≡ 7 (mod 14)` has no solution).
- SAT tooling **[ran]** (`satwall.py`, `drive.py`, `stream2.py`; CaDiCaL
  through python-sat in a scratch venv). `stream2.EStream` builds exact
  periodic streams by placing delayed copies of a glider and checking that
  neighbours share at least 14 cells of the same ether; for two `Ebar`s per
  period it finds 34 placements at `T = 210` and none at `T = 105` (they
  would need to sit closer than 21 cells). A first engine search, `T = 210`,
  stream `(0, 21)`: UNSAT at widths 10, 20, 30, 40 (0.0, 0.1, 4.4, 268 s),
  so plain refutation tops out near width 40 at this period.

## 1. The wall cannot stay in P3: `Universal ends101` is false [ran + hand]

The halt lane's `(6, 3)` and `(4, 4)` tables (`R110H6`, `R110H4`) detect
"the row ends `1 0 1`", which needs a construction whose wall stays in the
`P3` class (`x_{b-1}` running `0 1 1`) for as long as the machine runs.
That never happens: **every finite row with a wall eventually ends `1 0 1`,
so both tables halt on every valid input and the structure
`R110.Universal ends101` has no inhabitant.**

- **Time-periodic P3 walls force the whole half-line [ran].** A SAT
  instance with column `-1` fixed to `(011)^(T/3)`, the wall at 0, and
  nothing fixed on the left (`p3free.py`) has every one of its columns
  forced, for `T = 21, 42, 63, 105, 210, 420` (backbone check, widths 30
  and 40): the forced pattern is the halt lane's period-9 background
  (`001111011`, temporal period 3) out to the edge of the region. With
  ether on the left (`drive.py ether T K p3`) every instance is UNSAT at
  once: `T = 21, 42, 63, 84`, widths 20–41, all 21 time alignments.
- **The forcing lemma [ran, exhaustive].** `p3lemma3.py`: write `bg(x, t)`
  for the background's cells (column classes mod 9, time phases mod 3).
  If columns `x` and `x+1` agree with `bg` on `[t-1, t+3]` and Rule 110
  holds at columns `x` and `x-1` on `[t-1, t+2]` (columns `x-1`, `x-2`
  otherwise free), then column `x-1` at time `t` is `bg`. Checked by SAT
  for all 9 × 3 cases; it fails with no past step (`p = 0`) and holds from
  `p = 1, d = 2, m = 3`. The wall's own columns are `bg`'s: column `0` is
  `111` and column `-1` is `011`.
- **Induction [hand].** If the wall is in P3 on `[t0, t0 + D]`, then column
  `-1-k` is `bg` on `[t0 + k, t0 + D - 3k]`. With `D = ∞`, at every time
  `t ≥ t0` the background fills columns `-1 .. -1-(t - t0)`.
- **The left front forbids that [hand].** The leftmost 1 moves exactly one
  cell left per step, so the background's left end sits at a fixed depth
  `g = t0 - 1 - a(0)` below the front for all `t ≥ t0`. In the front's frame
  depth `o` evolves by `x_o(t+1) = F(x_{o-2}(t), x_{o-1}(t), x_o(t))`, and
  every depth is eventually periodic with period a power of two (the left
  lane's lemma: id / set / not driven by shallower depths). Along the front
  frame the background reads its nine cells in turn (period 9, not
  constant), and a sequence that is eventually periodic with period `2^j`
  and with period 9 is eventually constant. Contradiction: no finite row
  keeps its wall in P3 for ever.
- **Outside P3 the row ends `1 0 1` within 9 steps [ran, exhaustive].**
  `wall101.py`: over all 2^19 contexts of 20 cells ending in the wall cell,
  from `t = 3` on, either `1 0 1` is the 3-suffix within 9 steps or
  `x_{b-1}` cycles `0 1 1` through all 9 of them (40,960 contexts, P3). So
  "never ends `1 0 1` after `t = 3`" means "P3 for ever", which the
  previous point rules out.
- Sizes **[ran]** (`p3life.py`): a strip of `n` background cells between
  zeros and the wall keeps `1 0 1` away for `≈ 2.34 n` steps (`n = 9 .. 432`,
  all 9 rotations); 20,000 random rows of 3–60 cells end `1 0 1` by
  `t = 43`. The cone above gives `D ≤ 4 n` for the strip; the true speed at
  which the front's influence crosses the background is about `0.43`
  cells per step, which matches the halt lane's ether-eats-background rate.

What it means: the halt lane's table "`P3` wall → `R110H6` `(6, 3)` /
`R110H4` `(4, 4)`" has no construction behind it, whatever engines exist,
and the wall's halting event has to be read on an ether-class wall, where
the halt lane's cheapest detector is `(8, 3)` (no open cell). For the
frontier, Rule 110 from finite rows now needs a new halting detector as
much as it needs engines. A Lean proof of `Universal ends101 → False`
would need the forcing lemma (27 finite cases), the column induction, and
the front's power-of-two periods. **[open]** as Lean; the argument above is
complete as a hand proof with exhaustive checks.
- 2026-12-28, coordinator's prior-art pointers, read here **[read + ran]**:
  Hajizadeh–Lawrence, arXiv:2612.35115 §9 (opened, HTML): Cook's gun from
  Martínez et al.'s triple collision `D1(C,f3_1) e^a C1(A,f1_1) e^b
  Ebar(B,f1_1)`; of `a, b ∈ 1..6` only `(1, 1)` and `(4, 5)` build it.
  `triple.py` reproduces exactly that (local `(77, -20)` periodicity:
  runs of 1,281 and 1,038 cells for those two, ≤ 74 for the other 34).
  So the gun is a part one can assemble from three gliders, if something
  delivers a `D1` from the left and an `Ebar` from the right onto a parked
  `C1` at the right spacing. Castronuovo–Dennunzio–Margara,
  arXiv:2610.34096 Question 5.8 (opened, PDF): a finite context whose 0 and
  1 evolutions differ by exactly one glider; their 400 random contexts
  found none. Adjacent to the halting channel (a bit-controlled glider),
  not used yet. My own Gemini scan (`gm-20261228-184322-eddf`, Martínez et
  al.'s five Rule 110 papers, McIntosh's notes, NKS) agrees with the
  scout: no second gun, no reflector, no stationary oscillator beyond the
  `C`s; Martínez's "black holes", "eaters", "fuses" and "flip-flops"
  (JCA 2007 §5) are single-use or fed by periodic streams.
- 2026-12-28: P3 result checked independently by main and merged; main
  asked this lane to switch from engines to the detector question (is
  there a halting event a sweeping machine can detect at an open cell?).

## 2. The detector question (from 2026-12-28, main's redirect)
