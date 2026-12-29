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
  `T = 30 L / 8`, so `L = 28 n`, `T = 105 n` (odd `n` needs the two
  `Ebar`s 15 steps apart in phase; with both in one phase, `T = 210 n`,
  which is what `stream2` finds below). One `Ebar` per period is the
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

Framing. A sweep at an open cell has 4–7 entries beyond the 11 of
`R110F`'s pass: `(5, 3)` and `(3, 5)` 15 slots, `(4, 4)` 16, `(6, 3)` and
`(3, 6)` 18. Nothing reaches the left front (depth `o` under the front
depends only on depths `≤ o`), so whatever it detects is read at the wall,
or deep inside the row by a pass carrying extra state (too dear). At the
wall the 3-suffix runs through two blocks only (halt lane's wall facts):
`s = (111, 101)` and `l = (111, 001, 011)`, so the wall's history at depth
3 is a word over `{s, l}`. `W = (s s l)^ω`, `P3 = l^ω`, "ends `101`" = an
`s`. At depth 4 nothing new: outside P3 the 4-suffixes are `0111, 1101`
(the two steps of an `s`) and `1111, 0001, 0011` (an `l`), so a depth-4
read sees only which block it is in.

- **`s^ω` cannot last either [ran + hand].** `cone.py 10 30 40`: a wall
  whose `x_{b-1}` alternates `1 0` (no `l` block) on `[0, D]` forces the
  row at time `t` to the background `(1110)^∞` to depth `≈ 0.7 (D − t)`,
  with no help from the past (the SAT backbone, both phases). A finite row
  has zeros beyond its front, and `(1110)^∞` has no `00`, so `s^ω` holds
  for at most about `1.4 ×` the row's current width (`sonly.py`: from
  `(1110)^n 111`, first break grows linearly in `n`). With the P3 result:
  **every finite row's wall shows both `s` and `l` infinitely often**, so
  every one-round detector of depth `≤ 4` fires on every input (or, if it
  reads only P3-class suffixes, only in an initial P3 phase). That settles
  all the halt lane's cheap shapes at once.
- **W itself is not rigid [ran].** `cone.py 1010101 30 40`: W's `x_{b-1}`
  pattern forces only 4–6 cells, because left-movers and stationary
  gliders behind an ether wall never reach it. A W wall can last for ever:
  the left lane's front states 0, 1, 2, 5 send nothing right and leave
  clean ether behind them. So W is a legitimate normal regime, and the
  question becomes whether an open-cell sweep can tell W from W hit by
  something.
- What hits do to W **[ran]** (`wallhit.py`): the only right-movers are
  `A` and `D1`/`D2` (and groups of them). An `A` inserts one `s` (`s s s`;
  never more than five 1s at the wall). A `D` makes `l s l` and a run of
  six to eight 1s at the wall, i.e. the halt lane's depth-5 event `00001`
  after `111111`. In terms of the turn state (`x_{b-1}`), the gaps between
  consecutive `l` ends are 7 in W, 9 after an `A`, 5 after a `D`.
- **What a detector has to read [ran]** (`hitinfo.py`; shortest window of
  consecutive `k`-suffixes that a hit shows and W never does, over all
  placements in the battery): a `D` shows a non-W suffix at depth 5 in one
  round; an `A` (or `A` group) only at depth 6 in one round, or depth 5
  over 2 rounds; at depth 4 either needs 4 consecutive rounds, depth 3
  needs 5, depth 2 (the turn state alone) 7. So a sweep must read five
  cells at the wall in a round, or carry memory across rounds, before any
  hit is visible.
- **Exhaustive detector search [ran]** (`detsearch.py` builds batteries,
  `detsearch.rs` is the fast core; `detdump.py` writes the battery file).
  Machines at `(m, n)` containing `R110F`'s pass (A/B/C on CA symbols: R110F's
  move and next state, any written symbol carrying the right new value) with
  every other entry free, branched lazily in tree-normal order. Quiet
  battery: 59 rows whose wall stays W (last 16 columns 7-periodic) for the
  whole test, with ether, assorted gliders and junk behind it; on these the
  machine must simulate Rule 110 exactly (checked each time it re-enters A
  at the left end) and never halt. Hit battery: 87 rows where one `A`,
  `D1`, `D2` (every phase, three gaps) or an `A^2..A^4` group reaches a W
  wall. A **candidate** is a surviving machine that, on some hit row,
  reaches an entry the quiet battery never used (before or after its
  simulation diverges): set that entry to halt and it halts on the hit and
  on no quiet row. Pruning: a free entry that drops a pass state onto a CA
  cell anywhere but A at the left end; a return-phase write that changes a
  cell's CA value; the head more than one blank beyond the word; more than
  `w + 40` non-pass steps in a round. Positive control: the halt lane's
  `(8, 3)` shape (`R110F` + return chain `E F G H` reading the old 5-suffix
  `00001`), with its halt entry left free, is found as a candidate reached
  on all 60 `D` rows (`det83.py` checks the same in Python).
  - `(4, 3)`: 37,574 nodes, 7 surviving machines, 0 candidates.
  - `(5, 3)`: 27.3M nodes, 2,461 surviving machines, **0 candidates** (64 s
    on 8 threads).
  - `(3, 5)`: R110F's pass fits three states if the pass writes a second
    pair of symbols and A walks home over them, converting back (I found
    the layout here; the `(4, 4)` design lane's `R110T35` is the same one,
    13 instructions with its halt). With three states every state is a
    pass state, so the return can only walk over the extra symbols and the
    pass must write them (imposed, being forced). Values of the extra
    symbols `(3, 4)`: `(0, 1)` 6.23G nodes, 1,013 surviving machines, **0
    candidates** (187 s, 10 threads); `(0, 0)` and `(1, 1)` have no
    surviving machine. `R110T35`'s core with its halt entries freed
    survives the quiet battery and gives no candidate.
  - `(4, 4)`: extra symbol of CA value 0 (`vals 0010`): 6.82G nodes, 1,737
    surviving machines, **0 candidates** (202 s, 10 threads). Value 1
    (`0011`): the general run did not finish in 20 minutes (2.5G+ nodes per
    thread, the pass's four CA-1 writes each have two symbols to choose
    from); with `R110F`'s walker `D` fixed (`D0 D1 D2` = `0RA 1LD 2LD`, `D3`
    and every pass write still free): 26.3M nodes, 22,030 surviving, **0
    candidates**; the same restriction at `0010` gives 0 of 419. The free
    pass writes matter: they let the pass leave context in the symbol (CA 1
    written as `2` by `A2` and as `3` by `C1`, say), which the return reads
    for nothing.
- **Interior detectors are out [ran, 60 seeds].** `words.py`, `words2.py`,
  `words3.py`. Every binary word of length ≤ 7 that has a Rule 110
  preimage (so can occur after step 0) occurs in ether or a catalogued
  glider, and, more to the point, in the front region (first 120 cells,
  `t = 3000..3400`) of every one of 60 random seeds, i.e. in every finite
  row for ever, since the front never stops. The shortest words some front
  avoids have length 8 (11 of them, e.g. `00000000`, `01011110`), and
  matching an 8-word during a sweep costs several states. The left lane's
  state 1 (never reached by random seeds) is not covered by the sample.
- **`(6, 3)`: a detector fits [ran].** With `R110F`'s walker fixed
  (`D` = `0RA 1LD 2LD`) and everything else free, `detsearch.rs` (8
  threads, 600 s, not exhaustive) found 16 candidates; 15 mis-simulate on
  some rows outside the battery (40 to 1,792 of the 8,192 14-cell
  contexts, `dcheck2.py`), and one is exact everywhere tested:

      R110D63 = 0LD1RA2RB_2RA2RA2RC_2LE2RA1RC_0RA1LD2LD_---1RE2RF_1LD0LE2LF

  17 moves and a halt, all 18 entries of `(6, 3)` used. Details and checks
  in §3 below.

## 3. `R110D63`: a detector at `(6, 3)`

```
     0    1    2
A   0LD  1RA  2RB
B   2RA  2RA  2RC
C   2LE  2RA  1RC
D   0RA  1LD  2LD
E   ---  1RE  2RF
F   1LD  0LE  2LF
```

`0LD1RA2RB_2RA2RA2RC_2LE2RA1RC_0RA1LD2LD_---1RE2RF_1LD0LE2LF`. Symbols:
blank, `1` (a `0` cell), `2` (a `1` cell); the row `x_0 .. x_b` starts as
symbols with the head on `x_0` in `A`. `A B C` are `R110F`'s pass and `D`
its walk home; only the right end differs.

**How it works [hand, checked by `d63.py`].** At the end of a pass the
head is on the blank past `x_b` in `B` (`x_{b-1} = 0`) or `C`
(`x_{b-1} = 1`), with `new_{-1} .. new_{b-1}` written one cell right of
where the old row stood.

- `B0 = 2RA`, `A0 = 0LD`: writes `new_b = 1`, steps onto the next blank and
  turns; the same as `R110F`'s `B0 = 2LD`, one cell later.
- `C0 = 2LE`: writes `new_b = 1`; `E` reads `new_{b-1} = 1 - x_{b-2}`.
  - Old row ends `111` (`new_{b-1} = 0`): `E1 = 1RE`, `E2 = 2RF`,
    `F0 = 1LD` leave a *pad*, a `1` (a `0` cell) on the blank past the new
    wall. Next round the pass reads the wall and then the pad, so it ends
    in `A` (`B1 = C1 = 2RA`, then `A0`), which turns without a check and
    leaves no pad.
  - Old row ends `011` (`new_{b-1} = 1`): `E2 = 2RF`, `F2 = 2LF` walk left
    over the run of `1`s that ends the new row; `F1 = 0LE` blanks the
    first `0`, and `E` looks one cell further: a `0` halts (`E1 = 1RE`
    back onto the blank, `E0 = ---`), a `1` steps back (`E2 = 2RF`) and
    `F0 = 1LD` restores the blank as a `1`. If the run reaches the row's
    left end, `F0 = 1LD` writes a `1` there (a permanent `0` cell on the
    left, harmless), and a later run that reaches it halts.

The pad is a one-round memory forced by sharing `E1` between the two uses,
not part of the detection: a padded round's row ends `01` (the image of a
row ending `111`), which would end in `B` anyway. So the check runs at
every round whose row ends `011`, which is the last row of every `l`
block, and it halts there iff

> **E**: row `x` ends `011` and the run of `1`s that ends `next(x)` has
> `0 0` in front of it (cells off the row count as `0`, if the tape starts
> with one `1` to the left of the row; without it, a run reaching the left
> end counts once as `1`).

The left-end case needs a row whose image is all `1`s, which occurs only in
the first rounds of rows a few cells wide.

**Checks [ran].**
- `d63.py` (its own TM simulator and its own Rule 110, nothing shared with
  the search): every 16-cell row, bare and behind 84 ether cells, 30
  rounds: the decoded tape is the Rule 110 row after every round, and the
  halting round equals the first round satisfying `(*)` (E as the
  pad-free tape sees it), 65,536 of 65,536.
- `d63hits.py` (the TM, 4.7 min): D1/D2 at every phase, ether gap 0..13
  and wall cut, 2,238 of 2,240 halt with `(*)` agreeing; A trains of
  1..8, 672 of 672 run on at the cuts where the wall starts in W.
- `d63grid.py` (E on the CA, `d63fast.py`), with 1,400 ether cells on the
  left: **a D reaching a W wall fires E, 1,400 of 1,400**, every time
  exactly 7 steps after it first changes the wall's 6-suffix; **A trains
  (1..8 A's, every phase, spacing 0..13, 5 cuts) never do, 1,680 of
  1,680** over 2,000 steps; a D behind 1..4 A's fires, 960 of 960.
- The misses on the way were the rows' own left fronts: with 70 ether
  cells on the left, the front's A stream overtakes a slow D and breaks it
  before it reaches the wall (`d63st.py`, a space-time defect diagram,
  shows the collision), which is what the 2 D misses and the first "A
  train then D" test (whose `('ether', ...)` item also restarted the row,
  `lib.compose`) were. Wall cuts 6, 10 and 12 fire E in their first 2 to 4
  steps, before the wall is W; cuts 3, 7, 9, 11, 13 start clean.
- **E is not forced** (unlike `ends101`): `d63long.py`, 80 rows
  `1 + junk + ether + wall`, 40 for 30,000 steps and 40 for 100,000: 62
  never fire E; the other 18 fire 2 to 5 times, all before step 2,855 (a D
  from the front's transient, `lsl` at the wall), and never again, with
  A streams reaching the wall throughout.
- What E reads: in W, every `l` block ends with the row `...0110111`
  (the `111` has `10` in front); a D makes it `...0000111` and the like.
  The 6 other `(6, 3)` candidates scored with `dcheck2.py` also catch
  every D and no A in the battery, but fail to simulate some rows outside
  W.

**What it means.** `R110D63` answers the detector question for `(6, 3)`:
the halting event it needs is **a D (D1 or D2) reaching a W wall**, at any
phase; A's at the wall, alone, in trains or ahead of the D, are invisible
to it. With an encoding of Turing machines as finite rows in which the
wall stays W (A's allowed) until the machine halts and a D reaches it
after, `(6, 3)` is standard universal. The engines' job changes
accordingly: the right side is free to stay passive (W), and the halt
channel has to deliver a D rather than leave the wall's period class.
A's emitted from the left (front states 3, 4) overtake any D still in
flight, so a design that halts by D wants a left front that sends nothing
(states 0, 1, 2, 5), or a D launched close to the wall.

**Lean [lean].** `lean/Universality/R110D63.lean`: `R110.D63.halts_iff`,
for every row with a wall started with the pad (one `1` left of the row,
which `next (false :: x) = false :: next x` keeps in place): the machine
halts iff some row satisfies `R110.eventD` (the event E above, cells off
the row counting as `0`), and `R110.D63.witness : Universal eventD →
UniformUTMWitness machine`. Both on `propext`, `Quot.sound`; `lake build
Universality` passes (124 jobs). The proof follows `R110H6`'s: `round_b`,
`round_c1` (the pad past the wall), `round_p` (the padded round),
`round_c0` with `walk` (`F`'s walk, by induction on the run), and
`ne_round` for the step count, since a round that drops a stored blank
past the wall does not lengthen the tape. `PAD=1 dgen.py` runs the machine
from the padded tape: halting round = first E, every 12-cell row, bare and
behind ether.

## 4. `(3, 6)`, and where the detector question stands

**`(3, 6)` [ran].** `detsearch.rs` with the conversion architecture of
`R110T35` fixed (`A0 A1 A2 A3 A4` = `0RA 3RA 4RB 1LA 2LA`, pass writes
`B1 B2 C1 C2` = `4RA 4RC 4RA 3RC`; free: `A5`, `B0`, `B3..B5`, `C0`,
`C3..C5`), symbol 5 of value 0 (`001010`) or 1 (`001011`), 300 s each, not
exhaustive: 70 and 11 candidates. `dscore.py` (every 12-cell context
behind ether, the hit battery, quiet rows): 22 simulate every context and
catch every D and no A. `dgen.py` (a fresh simulator for any sweep table)
with the pad, 12-cell rows bare, 16 rounds: several are exact everywhere
and halt on events other than E, for instance

    0RA3RA4RB1LA2LA0LB_0LC4RA4RC3RC4LB5LC_2LA4RA3RC---5RC4RC   (001010)

and one computes E itself:

    R110D36 = 0RA3RA4RB1LA2LA0LB_2LA4RA4RC5LB4RC---_4LC4RA3RC3RA5RA3RB   (001010)

behind 84 ether cells, every 16-cell context for 30 rounds: exact, and
the halting round is the first E, 24,584 of 24,584; bare, it mis-simulates
only on rows whose next row is all `1`s (106 rows, rounds 1 and 2, the
case `R110D63` handles by leaving a `1` at the left end). So the `D`-at-W
results of §3 hold for it too. Not in Lean.

**The detector question [ran + hand + lean], as asked ("is there a
halting event a sweeping machine can detect at an open cell?").**

- With `R110F`'s pass (`A B C` on cell symbols, 11 entries), no detector
  fits 15 or 16 entries: `(4, 3)`, `(5, 3)` and `(3, 5)` exhaustively,
  `(4, 4)` exhaustively with its extra symbol a `0` cell and, with it a `1`
  cell, with `R110F`'s walker fixed (the unrestricted run did not finish
  in 20 minutes on the Mac) [ran]. Interior events are out: every word of
  length up to 7 that Rule 110 can produce occurs in the front region of
  every finite row for ever [ran].
- At 18 entries a detector fits both open cells: `R110D63` at `(6, 3)`
  (Lean: `halts_iff`, `witness`) and `R110D36` at `(3, 6)` (simulation).
  The event, E, is a `D` (D1 or D2) reaching the ether's period-7 wall:
  every D tried fires it, 7 steps after it first changes the wall's
  6-suffix, and A's never do, alone or in trains or ahead of the D. E is
  not forced on finite rows the way `ends101` is (62 of 80 rows never
  show it in 30,000 to 100,000 steps, the rest only in their transient).
- So Rule 110 from finite rows stays a frontier route at `(6, 3)` and
  `(3, 6)`, and the statement it needs is `R110.Universal R110.eventD`:
  an encoding of Turing machines as finite rows whose wall stays in the
  ether's W regime, A's allowed, until the machine halts, and then receives
  a D. That is the engines question with a different target than before:
  the right side may stay passive, and the halt channel must deliver a D
  to the wall [open]. A's from the left front (states 3 and 4) overtake a
  D in flight and break it, so such a layout wants a front that sends
  nothing (states 0, 1, 2, 5), or a D launched near the wall.
- `(4, 4)` and the 15-entry cells stay open as Rule 110 targets only
  through a pass other than `R110F`'s or a detector outside this search's
  architecture (one sweep a round, reading at the right end).
