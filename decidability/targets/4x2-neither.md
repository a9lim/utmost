# (4, 2): the N group, holes where neither side's walk gets past V (2026-12-28)

The 142 machines labelled `N` in `../data/4x2-holes-groups.tsv`: both sides
fail the walk family's V (more than 64 tails, a visit that does not end, or
a cycle in the visit cell graph). This lane surveys them by shape (bouncers,
counters, long transients, halting from everywhere), keeps a Collatz watch on
their macro maps, and builds what takes them.

Scratch (probes) is in the session scratchpad, `lane-n/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. A first survey of the 142 [ran]

`sim.c` (scratch): a C simulator from arbitrary configurations with a sound
translated-cycler check (two right records beyond the input in the same
state whose cells from the lowest cell visited between them to the record
agree, shifted; the mirror for the left). Per machine, 200 random
configurations at each of L = 8, 16, 32, 64, 128 cells (random state, head
on a random cell), 2,000,000 steps, and every configuration of 10 cells
(head on each cell, 200,000 steps). Unresolved runs are classed by how the
time of the n-th record grows with n (exponent near 2: a bouncer; above 3: a
counter).

| class | machines | what it means |
|---|---|---|
| every run halted | 25 | candidates for the decider `true` |
| halts or translated cycler, nothing else | 36 | every run resolved, mostly quickly (max halt time at L = 128 a few hundred to 94,000) |
| some run a bouncer (records quadratic) | 67 | the unresolved runs never halt by look: bouncers from the blank tape or near it |
| some run a counter (records exponential) | 11 | binary-counter-like, several with halting times near 10^6 from 32 cells |
| unresolved only in the exhaustive run | 3 | slow translated cyclers or long transients |

The 25 that halted everywhere include the 17-machine cluster of
`4x2-blocks.md` section 3 (`---?LB_1RC?LB_1LD0RB_?LA0LC`, 11 of them here)
and `---1LB_1LC0LC_0RD1LB_0RA1RD`, whose halting time from 128 random cells
reaches 1.19 million steps, the one that grows fastest.

### 2. What the rank search does on them [ran]

`utmost rank` on three of them (40 s each): on `---1LB_1RC1LB_1LD0RB_1LA0LC`
(halts everywhere) the closed set is empty and its side automata have one
state each, so the rank has only its own matrices to read the tape with; it
stops after one free level with 13 of 14 class transitions left. On the
two-sided bouncer `1LB---_0RC0LC_0LA0RD_1RB---` (from the blank tape
`(100)^k` grows at both ends, every random word of 64 cells or more halts) 23
levels and 36 transitions left; on the translated-cycler machine
`---0LB_0LC1LD_1RC1RD_1LA0RC` the closed set has 109 x 31 side states and
27,032 classes and the search runs out of time with 9,374 transitions left.
So a better rank search over the same closed sets is not an obvious win.

### 3. The rank search was short of side automata: `--refine` [ran, kernel]

For a machine that halts everywhere the closed set is empty, and the side
automata the rank search reads the tape with are the closed set's: one state
each. Handing the search a pattern to take the product with gives it more:
`utmost rank ---1LB_1RC1LB_1LD0RB_1LA0LC --exempt 'A:[0](10)*'` finds a rank
in 0.28 s (16 levels, dimensions up to 3) over 2 x 4 side states, where
without it the search gives up. (`A` on `0` halts for this machine, so the
exempted set is configurations that halt at once; it is the product
automata that matter.)

So `utmost rank` now takes `--refine PATTERN`: the closed set over the
product of its side automata and the pattern's, with nothing more marked,
so what comes out is an ordinary closed set and rank, with no hypothesis.
With `--certs-out FILE` a single machine's certificate is appended in the
format `--certs` reads, which is what the class run's `certs=` takes.

- `---1LB_1RC1LB_1LD0RB_1LA0LC --refine 'A:[0](10)*'`: 16 levels, 0.18 s.
  `--lean` into a scratch module: `lake env lean` checks it in 1.2 s, and
  `machine_decided` rests on `[propext, Quot.sound]`.
- Patterns that do not help it: `A:.*[.](10)*`, `A:(01)*[.]` (no rank).
  `A:1*(01)*[0](10)*` and `A:(1|01)*[0](1|10)*` also give ranks.

### 4. The pipeline, and a sweep over the 142 [ran, kernel]

- `decidability/docket4x2/refine.py`: `--blocks` (periodic blocks of period
  1 to 4 seen at the turns of long sweeps, commonest first), `--search`
  (patterns likeliest first: each common block as seen, on the right
  `A:[0](u)*` and on the left `A:(u)*[0]`, then other rotations, a standard
  list, both sides at once), `--emit` (`utmost rank 4 2 --certs FILE
  --split-out PROVED --lean Generated.M4N2Refine --lean-root lean`, then
  `lean/RefineBatch.lean` importing every split module). Lake target
  `RefineBatch`.
- The first three certificates through it: `lake build RefineBatch` (33
  jobs, 7 s wall), and `#print axioms` on the three `decided` theorems
  gives `[propext, Quot.sound]`.
- A time limit makes the search depend on the load: on a loaded jobe (load
  24 on 24 cores) with 15 s a pattern, two machines that passed on the Mac
  at 20 s (`---0LB_1LC1LB_0RD1RD_1LA1RC` with `A:(1)*[0]`,
  `---0LB_1LC0RC_1RB0LD_1LA1RD` with `A:(110)*[0]`) failed. The sweep now
  bounds each try by solver conflicts (`--conflicts 250000`, time limit
  900 s), so what it finds does not depend on the machine it runs on.
- Successes so far all come at the first or second pattern, the commonest
  block as seen (`10`, `1`, `01`, `110`).
- `utmost rank --closed PATTERN...` (new): the closed set given as a union
  of patterns in place of the searched ones, for machines whose learnt
  closed set is much larger than the behaviour needs. On the two-sided
  bouncer `---0LB_1LC0RB_1RD0LD_1LA0RC` (`(10)^k` growing at both ends) the
  learnt set has 45 x 16 side states and 5,760 classes, and the rank search
  stops with 931 transitions left whatever `--max-span` is. Its bouncer
  needs parity: from `A:(10)^a[1]...` the next `A` is at `(10)^(a-2)`, and
  `B:1[0](01)^k` (a = 1) halts, so a closed set written with `(10)*` alone
  is not closed (`closecheck.py`, scratch, finds the leak).

