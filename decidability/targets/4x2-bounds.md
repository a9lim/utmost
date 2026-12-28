# (4, 2): the A-only sides whose weight bounds diverge (2026-12-28)

The ~212 sides of `../data/4x2-afail-holes.tsv` left after the refine lane
(`4x2-refine.md`): V passes, the run classes of `runcert.py` give a ranked
extent walk, and check A fails because the table's inferred bounds on the
window weight diverge (section 4 there), though sampled real walks rank.
The lever named there is the inference itself.

Scratch (probes) is in the session scratchpad, `lane-bounds/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. The two example sides: the divergence is real [ran, hand]

Probes `deriv2.py`, `pump.py` (the bound inference as a max-plus system over
the final table, Kleene iteration without the clip, the pumping cycle traced
by the largest sub-bound), `realv.py`, `ubd.py` (walk steps on
`pre beta^k suf`, blocks up to 6 cells, k = 2..12: does the weight change grow
with k?).

- `---0LB_0LC1LB_0RD1LA_1RC0LD` R, block `001`, K2 = 2, `win`, K = 3: the
  pumping cycle runs through classes 13 -> 10 -> 7 -> 3 -> 14 -> 13, i.e.
  the word `0 (00111)^k v`, one cut of a weight-1 cell a round, net +1. It
  is real: the visit from C on `0 (00111)^k 01` changes the window weight by
  `k - 3` (simulated, k = 0..5), so 16 cells (k <= 3) were too short to see
  it. The walk step from C on `(00111)^7 01` rewrites the whole word to
  `(01101)^7 001` (+5) and then eats it a cell a step (-1 a step) to
  `(001)^22`, then escapes. `ubd.py` finds 10 families whose step gain grows
  with k (`00111`, `001111`, prefixes `''`, `1`, `11`, from C and D).
  So on this side the bound inference is right and the window weight is the
  wrong measure: a single visit can rewrite an unbounded stretch of the word
  into one with more period breaks. The refine lane's sampled real graph
  (planted blocks `1, 0, 10, 100, 110, 1001, 1101, 1110`) had no `00111`.
- `---0LB_0LC1LC_1RD0LA_1RC0RD` R, block `001`: the pumping is a branching
  derivation (two sub-visits, both growing: the values grow exponentially
  with the rounds), `D:|7 -> C:100|1` from itself plus
  `D:100|1 -> B:001|4`. Real bounds on class 7 up to 16 cells: `D -> B:001|4`
  gains 4 on `1111010100101001 -> 0010000000000001`: visits here erase
  stretches to 0s, and `000` is not a window of `001`, so erasing raises the
  window weight. Again the measure, not the inference.

So "real steps rank, the inference diverges" does not hold on the two
examples the brief names. What both lack is a weight under which visits that
rewrite long stretches do not gain. The extent checker takes any table of
natural weights `wt[class][cell]` (Lean has no clip; bounds are `Option Int`),
and with V' independent of the weights (no `wv`), the table bounds, the walk's
bounds and its potentials are all linear in the weights. So the next probe is
an LP: find weights, bounds and potentials at once, on the run-class DFAs.

### 2. Weights by linear programming [ran]

`lpw.py` (scratch; to go into `docket4x2/`): with the table's outcomes fixed
(they do not depend on the weights), every derivation of an outcome gives
`D(e) >= hw + cut + sum D(subs)`, the blank keys `D(e) >= mu(word past its
key)`, and every cell-process path `u -> v` of the walk inside a strongly
connected part outside the glider `phi(u) >= phi(v) + d + 1`; `hw`, `cut` and
`mu` are sums of entries `wt[l][x]`. A MILP (scipy's HiGHS) with integer
weights in 0..8 (`wt[0][0] = 0`), the bounds and potentials continuous, finds
weights; `extcert.Machine(..., wt=W)` then checks them as it checks any
(the clip raised to 400, since Lean has none). Only the entries the walk's
constrained paths depend on enter the LP: a few hundred to a few thousand
rows, 0.1 to 10 s a try.

- `---0LB_0LC0RC_1RD1LD_1RB1LA` R (block `1001`, a refine-lane pass): passes
  with 4 nonzero weights of 85.
- `---0LB_0LC1LB_0RD1LA_1RC0LD` R, the first example: passes at every block
  rotation (`001`, `010`, `100`, `011`), K2 = 2 and 3, K = 3 and 4, e.g.
  block `001`, K2 = 2, K = 3 with 7 nonzero weights on 15 classes. So the
  weight that works there weighs some period breaks 2 to 4 and others 0,
  where `win` weighs them all 1.
- `---0LB_0LC1LC_1RD0LA_1RC0RD` R, the second example: infeasible at every
  candidate (blocks `0`, `1`, `01`, `001`, `0001`; K up to 6). Its walk has a
  cycle outside the glider that is spurious, not a measure problem: at K = 3
  with block `0`, `C:100|1` has 16 abstract successors where the words of
  that key (simulated to 12 cells) have 4 (`E`, `H`, `A:|0`, `A:000|2`,
  `A:000|4`; A halts on a blank), and the abstract SCC `B:000|2 -> C:000|2
  -> C:100|x -> B:000|x` stays at K = 4, 5, 6. Its real walks: a `001`
  glider moving right that leaves 0s behind, or a visit that converts a long
  0-run to `(100)^m` and then escapes.
- A sample of 21 of the 186 target sides (every ninth; the 186 are the sides
  of `4x2-afail-holes.tsv` whose machines are still in the hole list after
  the fold-in of 83): **5 pass** (blocks `001` twice, `01`, `011`, and `0`
  phase-free mod 2), 14 infeasible at every candidate (run classes, then
  extcert's learnt and k-testable classes), 2 did not finish in 9 minutes
  (the candidate generation, outside the per-try alarm).

### 3. Counting runs mod 3, the generator, the first kernel batch [ran, kernel]

- `---1LB_1RC0LB_1RD0LA_1RB0RC` R (infeasible on every run class tried in §2):
  from B over `0^k 1` the walk glides for ever carrying the 1 when
  `k = 0 mod 3`, escapes when `k = 1`, erases and escapes when `k = 2`. So
  the abstract self-loop `B:000|3` (block `1`) is real and holds words that
  glide for ever; no measure ranks it, and only a class that counts the 0-run
  mod 3 separates them. With block `0` counted mod 3 (`run_class((0,), K2,
  3, 'win')`, 5 to 21 classes) the LP passes at once. So the candidates now
  include runs of one symbol counted mod 2 to 6.
- `docket4x2/lpcert.py`: the LP (`prepare`, `system`, `solve`, `check`), the
  candidates (run classes of the cycle blocks and of `0, 1, 01, 001, 011`;
  one-symbol runs mod 2..6; phase-free runs mod 1..3; extcert's learnt and
  k-testable classes at K = 3), `--search`, `--emit` to
  `lean/Generated/ExtentLP/`, `--proved`. Pass-list rows are extcert's first
  seven columns, so `extcert.lean_entry` emits them (with the clip raised to
  400; the kernel has none) and `Extent.decided` needs no new Lean. Lake
  target `ExtentLPBatch` (root `lean/ExtentLPBatch.lean`).
- With block `1` first among the cycle blocks, the first example passes at
  the first try: K = 3, 5 classes, weights `((0,0),(0,2),(0,1),(0,0),(0,2))`.
- First batch, the 15 passes so far: `lake build ExtentLPBatch`, 4 parts
  (1.4 MB), 29 s wall, 103 CPU-s; **all 15 pass**; `#print axioms` on the 15
  `_decided` theorems gives `[propext, Quot.sound]`.

### 4. What the LP misses look like [ran, hand]

Pass 2 of the search (`lpcert.py`'s candidates, 45 s a side) over the 176
sides not passed in §2 and §3: most misses are infeasible at every one of
about 175 candidates in 5 to 15 s, so they are not cut short; a few fail V'
at every candidate (call cycles without descent, sub-visits after unbounded
growth: sides whose walk-family tails are not the blank word alone). Weights
up to 10^6 (the LP relaxation, `relax.py`) change nothing on the two sides
tried. Three shapes seen by hand:

- **A glider inside a node that is not in the glider.**
  `---0LB_1LC0RD_1LA0RD_1RD1RC` L (block `01`, K = 3): real walks from C run
  for ever on `1011011` (the word unchanged as the head moves), at the node
  `C:101|4`, whose class also holds words that halt. A real infinite walk
  outside the glider can lose no measure, so no weight exists until the
  classes separate it (as the mod-3 count did for `---1LB_1RC0LB_1RD0LA_1RB0RC`).
- **A bouncer.** `---0LB_1RC1LA_1RD0LC_1RB1LC` R: from C the walk eats
  `(01)^j` below a growing 0-run (`C: 0^k (01)^j -> C: 0^(k+3) (01)^(j-1)`),
  and at the bottom one visit turns the whole 0-run back into `(01)^m`
  (`C: 0^10 1 -> B: (01)^6`), until a run length makes it escape. The bounce
  is one walk step with a gain proportional to the run under any weight that
  tells `00` from `01`, and a weight that does not tell them apart sees the
  eating steps as level; the cycle loses only across a whole round of bounces.
- **A counter that converts its top run.** `---1LB_1RC0LD_1RB0LC_1RB0LA` R
  (block `1`): `C: 0^8 1 -> D: 01001001 -> C: 000001001 -> C: 0^9 1 -> E`,
  `C: 0000010111 -> ... -> C: 0^15 1 -> E`: the abstract SCC
  `C:000|3 <-> D:010|2` is exactly the real graph (abstract and simulated
  successors agree), and its edge `C:000|3 -> D:010|2` converts the whole top
  0-run to `(100)^k`, again unbounded under any weight that sees it.

The second and third are what a ranked walk with a bound per edge cannot do:
the decrease is a property of a round of the cycle, and one edge of the
round has no bound. They need an argument by induction on the run (a shift
rule, as bouncer deciders use), not a measure.

### 5. Passes 2 and 3: 51 of the 186 [ran]

- Pass 2 (`lpsearch2.py`, scratch, the candidates of §3 without real-walk
  blocks, 45 s a side) over 176 sides: 20 more before it died at 92 sides
  (an alarm raised in the `finally` after a try escaped into the pool).
  Pass 3 (`lpcert.py --search`, now with real-walk blocks) over the 84 left:
  21 more, and 8 lost: their workers slept for good, an alarm having gone off
  inside HiGHS's threads. `attempt` now keeps its alarm to the Python parts
  (prepare, system, check) and leaves the solver to its own time limit; the 8
  reran in 48 s (all misses).
- **51 of the 186 pass** so far (5 + 5 + 20 + 21). Their class structures:
  fixed-phase run classes with `win` DFAs 26, with `per` DFAs 5; one-symbol
  runs counted mod 3: 14, mod 2: 3, mod 6: 1; phase-free mod 2: 2. So the
  count of a run mod 3 is the second lever after the weights: a third of the
  passes need it, which is the hidden-glider shape of §3 (a node holding
  words that glide for ever and words that end, told apart by the run length
  mod 3).
- `---0LB_1LC0RD_1LA0RD_1RD1RC` L: the walk step fixes exactly `11`,
  `1011011`, `101101011011` up to 14 cells, i.e. `(10110)^k 11`, gliders
  whose word is as long as you like. With block `10110` (any rotation) it
  passes at K = 3 to 7; `real_blocks` (periods of the words real walks are
  still on after 120 steps) finds the block, and `lpcert.py` passes it with
  `01011`, K2 = 3, at try 115.
- On sides whose tails are not the blank word alone, every class being a
  tail makes V' prove that visits end on every word, and some never do
  (translated cyclers going left). Run class times the exact tails
  (`tail_words`, `exact_dfa`, `dfa_product`), R the tail classes and
  `sim` the longest tail: on `---0LB_1RC0LC_1LA0RD_1RB1RD` L (tails `[]`,
  `[1]`) V' then passes, and the walk fails A instead (no weights). Added
  to the candidates for pass 4.

### 6. Pass 4 and the batch: 58 sides, kernel-checked [ran, kernel]

- Pass 4 (`lpcert.py --search`, every candidate family including real-walk
  blocks and exact tails with `sim`, 45 s a side, 8 processes, 13 minutes)
  over the 135 sides left: **7 more**. Blocks `01011` (twice, the
  `(10110)^k 11` gliders), `0` mod 2 and mod 3 (three), `1` mod 3, and one
  with the tails exact (`---1LB_1RC1LD_1LD0RB_0LA1LC` R, block `1`, sim 11).
- `../data/4x2-lp-pass.tsv`: **58 sides, 58 distinct machines, all in the
  hole list after the fold-in of 83** (the 357 of
  `scratchpad/holes-left.txt`). `python3 decidability/docket4x2/lpcert.py
  --emit decidability/data/4x2-lp-pass.tsv lean` writes 22 parts (7.4 MB);
  `cd lean && lake build ExtentLPBatch`: **Build completed successfully (42
  jobs)**, 76 s wall, 593 CPU-s on the M5 Max (Utmost.Extent's olean cloned
  from the main checkout, unchanged). `#print axioms` on all 58 `_decided`
  theorems: `[propext, Quot.sound]`.
- `../data/4x2-lp-proved.tsv`: the 58 as theorems in the shape of
  `4x2-run-proved.tsv` (`lpcert.py --proved`), each theorem checked to be in
  its module.
- Of the 128 sides left: 43 of the last 62 misses of pass 4 failed with no
  weights at every candidate, 12 V' at some or all; the rest a mix with
  timeouts.

### 7. The 128 left, sorted [ran]

`diag.py` (scratch): under each miss's first run class (cycle block, K2 = 2)
at K = 3 and 5, 500 real walks (random and planted periodic words, 200
steps): do walks still running at the end sit in nodes outside the abstract
glider?

- 26 fail V' under the plain run class (the tails are not the blank word
  alone; with the exact tails and `sim` V' passes on the one tried, and A
  then fails).
- 41 have real walks still running outside the glider (31 at K = 5 too):
  the classes hide a glider, or a walk that is merely long. Some are long
  1-runs growing (`---0LB_1LC1RB_0LD1RD_1LA0RB` L at `B:11111|4`), some
  fixed patterns (`---0LB_1RB0RC_0RA0LD_1LC1LD` R at `C:11011|x`,
  `D:10110|x`).
- 61 have no such walk: every long real walk is in the glider, so the cycles
  outside it are cycles of walks that end, and what fails is the measure
  (the bouncer and counter shapes of §4).

### 8. Larger K, walk-learnt classes, and the rounds lane's overlap [ran, kernel]

- The 41 hidden-glider sides at K = 6 and 7 (every run-class and counted-run
  candidate of up to 40 classes; `bigk.py`, scratch): **1 more**,
  `0LB---_1LC1RB_1LB1LD_1LA0RD` L (block `0` mod 2, K = 6). Appended as row
  59 of `4x2-lp-pass.tsv`, so only `Part21` rebuilt (8 s); its `_decided`
  theorem rests on `[propext, Quot.sound]`. Proved list regenerated (59).
- Classes learnt from the walk (`wlearn.py`, scratch: suffixes of sampled
  words labelled by the fate, halt / escape / still running after 60 steps,
  of the walk from each right-entered state over each prefix of up to 2
  cells, merged as `learn_dfa` merges visit labels): on 6 hidden-glider
  sides, 4 do not merge below 60 classes (the fate depends on counts the
  merge cannot fold), the other 2 give 12 to 60 classes and no weights. A
  dead end as built.
- The rounds lane (`Utmost/ExtentLex.lean`, `4x2-lex-proved.tsv` on its
  branch, 25 machines) overlaps: 9 of its 25 are among these 59, 10 among the
  128 misses. So the two lists together decide 75 distinct machines, and
  this group has 117 sides left that neither decides.
- The 8 rows of pass 3 lost to the rounds lane's `pkill -f
  multiprocessing.spawn` were rerun (pass 3b, all misses) and tried again in
  pass 4 with every candidate; nothing is outstanding from it.

### 9. The other sides [ran]

The other side of the 117 machines left (`lpcert.py --search`, stopped after
81 of 117 to spare the Mac): 0 pass. Of the 81, 67 fail V' at every
candidate (cell cycles, call cycles, sub-visits after unbounded growth: the
sides where the walk family's V failed too), and 14 fail V' or time out. The side of
`4x2-afail-holes.tsv` is the one to work on.

## Where this leaves the group

**59 of the 186 kernel-checked** (`../data/4x2-lp-pass.tsv`, `lake build
ExtentLPBatch`, proved list `../data/4x2-lp-proved.tsv`), with no new Lean:
the certificates are the extent family's, only the weights are new. With the
rounds lane's 16 that are not among the 59, 75 machines of this group are
decided; 117 sides are left.

- **The inference was not the obstacle** on the two sides named in the brief:
  the divergent bounds are real (§1). What the refine lane read as bounds
  diverging is a fixed weight being wrong, and the LP finds a right one where
  one exists for the classes.
- **Classes are the other lever.** A third of the passes needed a run counted
  mod 2, 3 or 6, or the period of a glider's word (§5): an abstract node that
  holds both words that glide for ever and words that end ranks under no
  measure. About 40 of the 117 still show real walks running on outside the
  glider (§7), so better classes may take more of them; walk-learnt classes
  as built did not (§8).
- **About 60 are bouncers and counters** (§4, §7): one walk step converts a
  whole run (`0^k -> (01)^m`, `0^k -> (100)^m`), every long real walk is in
  the glider, and the cycle loses only over a round of bounces. A ranked walk
  with one bound per edge cannot express that for any weight. What they want
  is an argument by induction on the run (a shift rule: `C: 0^k (01)^j X`
  reaches `C: 0^(k+3j) X` in j steps, then the bounce as one macro step), and
  termination of the sequence of run lengths, which looks arithmetic (escape
  on a residue of the length, e.g. `---0LB_1RC1LA_1RD0LC_1RB1LC` R).
- **About 25 fail V' on the plain run class** (tails other than the blank
  word). The exact tails with `sim` move at least one of them to the A wall
  (§5).

