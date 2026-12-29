# (4, 2): the bouncers among the holes (2026-12-28)

The bouncer slice of the 210 holes of `../data/4x2-holes-left.tsv`: mostly
group N (110 left), whose runs have records growing quadratically, plus the
two T/AT sides of category b in `../data/4x2-toprun-open.tsv`. The aim is a
family for arbitrary input: a bounce as one macro step, repeaters that grow
by a fixed word a sweep, and a measure on the input not yet eaten.

Both category-b machines are already kernel-checked and not in the holes left:
`1LB---_1LC0RD_1RD0LA_1RB0RB` (T) by the restored rank search
(`4x2-refine-proved.tsv`), `0LB---_0RC0LD_1RB0LC_1LB1LA` (AT) by counted runs
(`4x2-mac-proved.tsv`). So the slice is the N bouncers.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.
Scripts: `../docket4x2/bsurvey.c` (survey simulator), others named `b*.py`.

## Log

### 1. The survey again, over the 110 N holes left [ran]

`bsurvey.c`: per machine, every start of 8 cells (each state and head cell,
100,000 steps) and 100 random starts at each of 8, 16, 32, 64, 128 cells
(1,000,000 steps). A run ends halted, as a translated cycler (two records
beyond the input in one state whose cells back to the farthest cell visited
between them agree, shifted; sound), or is classed by how the time of the
n-th record grows (exponent from the last three quarters of the records:
below 1.4 linear, below 2.6 a bouncer, else a counter). 6 s on the Mac for
all 110. Table: `../data/4x2-bouncers-survey.tsv`.

| kinds seen | machines |
|---|---|
| bouncer only (with halts) | 30 |
| bouncer and translated cyclers | 21 |
| bouncer and something else (BL, BCU) | 2 |
| translated cyclers only (with halts) | 32 |
| halted everywhere | 19 |
| counter, unresolved (CU, CTU) | 3 |
| unresolved (U, TU) | 3 |

So 53 machines with a bouncer run (the N lane's 67 of 142 less those closed
since), 19 that halt everywhere and 32 with cyclers only, for the sibling
lane.

Late shapes (`blate.py`, the configuration at the last records of runs from
random starts, runs of a block folded as `(u)^k`): from 24 random cells
most of the 53 halt every time (16 of 16 for 20 of them), so their bouncers
come from special starts. Where runs from random cells do not halt they
mostly become the clean bouncer of the blank-ish start with blank
surroundings, quickly: `0LB---_0LC0RD_1LD1LB_1RB1LA` (`D: (10)^k [0]
(10)^k`, two-sided) reaches `D: [0] (10)^138` at about 19,000 steps from
every one of 4 non-halting 20-cell starts, the same as from a short start;
`1LB---_0RC0LC_0LA0RD_1RB0LD` (`(100)^k`, two-sided) likewise. Some carry
input-shaped words for longer (`0LA1RB_1LC1RC_1RD0LC_0RA---`: `(1)^a 0
(1)^b 0 ...`, nested runs; `1LB---_0RC0LD_0RD1RC_1LA0LB`), which look more
like counters than bouncers.

### 2. Why the rank stops on bouncers, and a sweep rank [ran, hand]

On the clean two-sided bouncer `0LB---_0LC0RD_1LD1LB_1RB1LA` (`D: (10)^k
[0] (10)^k`; every non-halting run from random cells becomes it) the rank
search stops with 1,033 class transitions left over the learnt closed set
(41 x 5 side states) and 104 over `ctl.py`'s (50 patterns, 4 x 4). The dump
of the 104: nearly all are classes whose side state is the catch-all
("anything else"), `B:11[0]11` and the like. A rank must fall at *every*
step outside the closed set, so on those classes it is a termination
measure for arbitrary tape, step by step, inside sweeps too: a level that
counts the cells left to the end of the sweep, and one that counts what is
left to eat, both read through side automata that lump all garbage.

A rank needs much less if the steps inside a sweep go free. The argument:
let the tuple of values be lexicographically non-increasing at every step
outside the closed set, and strictly falling except at a step that keeps the
direction of the step before it (the target class moves the same way, or
halts) from a source that is not at the frontier on that side (head on a
blank, the half-tape beyond it of state 0). Along a run that never settles
the tuple is eventually constant; from then on every step is one of those,
so the head moves one way for ever and reaches the frontier within the
length of the stored half-tape, where a strict step is required: a
contradiction. Turns, and steps onto new blank cells, are what must fall.
The check stays local (per class transition): `good` (strict), or the lex
non-increase `goodW` (`good` with `true` for the empty list) together with
the direction and frontier test on the two classes.

Prototype in the Rust search: `UTMOST_RANK_SWEEP=1` makes `rank::search`
run `search_sweep` (only transitions `sweep_ok` rejects have to become
strict; every level stays weak on all live ones), with `check_sweep` as the
check. On the clean bouncer it cuts what must fall from 75 to 36 over the
ctl set and from 832 to 322 over the learnt one, but finds no rank there,
nor with the side automata refined by `.*1[0]1.*`, `.*11[0]11.*`. So
sweeps were not the whole obstacle on that machine; the catch-all classes
still need a termination measure for the turns on garbage.

### 3. A sweep rank is a rank: the frontier level [hand, ran, kernel]

No new Lean is needed: a sweep rank becomes an ordinary rank (one that
`Rank.check` passes, so `machineDecidedBy_of_rank` and the class run take it
as they are) by appending one fixed level, `rank::frontier_level`.

Dimension 3. A half-tape is read from its far end into `(1, seen, ext)`
(`seen`: a nonblank cell has been read; `ext`: the cells up to the last
nonblank), by `M1` on a nonblank cell, `M0` on a blank (rows are the new
coordinates):

    M1 = [1 0 0; 1 0 0; 1 0 1]    one' = one, seen' = one, ext' = ext + one
    M0 = [1 0 0; 0 1 0; 0 1 1]    one' = one, seen' = seen, ext' = ext + seen

`aR b x = M0` only when `x = 0` and `b = 0`, else `M1`: a side state `b != 0`
means the half beyond is not blank, so `seen = one` there and `M1` is right
for a blank too. `aL` is the transpose (row vectors). A class whose step
moves right has `W` with row 0 equal to `(1, 0, 1)`, or `(0, 1, 1)` when
`s = 0` and `b = 0`, and the rest zero: its value is `ext(s :: right)`. A
class that moves left has the mirror image in column 0; halting classes are
zero. On a step that moves right from a non-frontier class into a class that
moves right (or halts), row 0 of `W_src · AR[b', x]` is `[2, 0, 1]` against
`(1, 0, 1)` for the target, or `[1, 1, 1]` against `(0, 1, 1)` when `x = 0`
and `b' = 0`: entrywise at least and larger at `(0, 0)`, so strict; the left
moves are the mirror image. Blank invariance (`l0 · aL 0 0 = l0`,
`aR 0 0 · r0 = r0`) holds since `M0` fixes `e0`, and every `(0, 0)` entry is
1. So on a sweep transition where every earlier level is weak this level is
strict, and on every other transition an earlier level is.

`search_sweep` appends it when no needed transition is left and then asserts
`rank::check` (the strict one) on the whole list.

First result: `0LB---_1LC0RD_1RB1LA_1RB0RD` (N, a bouncer by the survey),
learnt closed set (23 x 58 side states), 14 levels from the sweep search
and the frontier level, 9 s. Emitted with `--lean` and checked by `lake env
lean` in 37 s; `SweepTest_decided` rests on `[propext, Quot.sound]`.

Over the 53 bouncers at 20 s each with the learnt closed set (the Mac, 4 at
once): that one rank; the closest misses leave 1 to 6 needed transitions
(`1LB---_1RC0RC_1LD0RB_1LA0LB`, `0LA1LB_1RC0LC_0LA0RD_1RB---`,
`1LB---_0LC0RC_0RD0LA_1RB1RC`, `1LB---_0RC0LC_0LA0RD_1RB0LD`, ...). The
same search at 60 s over all 210 holes runs on jobe (`~/scratch/bouncers`,
`log-s60.tsv`, certificates in `certs-s60.txt`).

### 4. The pipeline, and side automata that see the nearest cell [ran, kernel]

- `docket4x2/bsweep.py LIST OUTDIR TAG PROCS LIMIT PATTERN...`: per machine
  `utmost rank SPEC` with `UTMOST_RANK_SWEEP=1`, once per refinement
  pattern (`-` for none) until a rank; certificates appended to
  `certs-TAG.txt` (`--certs-out`, the format `--certs` reads, which re-checks
  them with the strict `rank::check`), a line a machine in `log-TAG.tsv`.
  `bsweep.py --emit CERTS PROVED ROOT` writes `Generated/M4N2Sweep/` and
  `lean/SweepBatch.lean` (Lake target `SweepBatch`, in `lakefile.toml`).
- The first certificate through it: `lake build SweepBatch` 19 jobs, 19 s
  wall on the Mac (Utmost's oleans cloned from the main checkout);
  `Generated.M4N2Sweep.Split837035570.decided` on `[propext, Quot.sound]`.
- Side automata refined to know the nearest cell on each side
  (`--refine 'A:.*1[0]1.*'`) are what most of the near misses wanted:
  `1LB---_1RC0RC_1LD0RB_1LA0LB`, 14 transitions left over its learnt set,
  ranks in 4 s with `A:.*0[0].*` or `A:.*1[0]1.*`, 32 levels. A pattern
  `.*(01|10)` (odd weight) gives an automaton that knows the two nearest
  cells, `.*(001|010|100|111)` the three nearest.
- Where it stops early with a handful left, on machines that halt
  everywhere (`---0LB_1LC1LB_1RD0RA_1LB0RC`, closed set empty, 2 x 1 side
  states with `.*1[0].*`), no level of the default shapes is strict on the
  last 9; the right side has one state and sees nothing.

### 5. What the sweep rank leaves on the clean bouncers [ran]

`0LB---_0LC0RD_1LD1LB_1RB1LA` (`(10)^k`, two-sided; every non-halting run
from random cells becomes it): the learnt closed set (44 x 6 side states)
settles every start up to span 9 (2,729 in the set, 3,108 halt, 4,403 enter
it, longest 263 steps), so the closed set is not what is missing. With the
nearest cell known on each side (`.*1[0]1.*`) the sweep search stops at 5
levels with 353 needed transitions left, no shape giving a level. Their
example configurations are garbage on both sides of the head,
`C:100100[0]0011`, `A:101111[0]111`, `C:1001001[1]`: tape that halts within
a few dozen steps or is eaten by the bouncer. On such classes a rank is a
termination measure for the machine on arbitrary words, read through side
automata that lump the garbage, and per turn it has to fall; the search
finds none of the default shapes.

On `1LB---_0RC0LC_0LA0RD_1RB0LD` (`(100)^k`) the 25 left are the approach
to garbage at a distance, `A:10[0]00011`: a zero gap the bouncer closes one
block a bounce, which a level counting the zeros before the first `1`
could read (a 3-dimensional automaton: `(1, seen, gap)`, the gap reset by a
zero coefficient at each `1`), but only together with a level for the turns
at the other end.

### 6. Collatz watch: the counter-like N holes are binary counters [ran]

The survey's C and U kinds (records too few or too slow to call) on
`0LB---_1RC1LB_0LD1RD_1RA0RC` and `0LA1RB_1RC0RA_0LD---_1RA1LD`, from blank
or from the survey's C example, are one binary counter each: right records
`1 (10)^k 11 [0]`, left records `[0] (1)^(2k+1) 0`, the time between
records doubling (`docket4x2/bsurvey.c` now prints the slowest halting
start). The slowest halting start of the second (916,048 steps) is the same
counter growing into a zero gap on its right, `[0] (1)^(2k+1) (0)^g 11 ...`
with g falling by one a record, until it reaches the garbage and halts.
Monotone in (gap, counter), nothing that expands on some residues and
contracts on others. `1LA0LB_1LC---_0RD1RD_0LA0RC` (TU, slowest halt
945,482) is a translated cycler `A: [0] (1)^n w` from most starts.

A rank for these would need a level with weights 2^i, a binary value read
by a weighted automaton (dimension 2: `(1, value)`, `value <- 2 value + bit`),
which the default shapes can hold, but over garbage on the far side as well.
Not tried here.

### 7. What does the work: the window, more than the sweep [ran]

`utmost rank --sweep` is now a flag (it was `UTMOST_RANK_SWEEP`), and the
sweep search's report counts all transitions.

Pass 1 on jobe (all 210 holes, sweep, `A:.*1[0]1.*`, 30 s): 17 ranks.
Pass 2 (the 193 misses, sweep, the two-cell window `A:.*(01|10)[0](01|10).*`
then the three-cell window `A:.*(001|010|100|111)[0](001|010|100|111).*`,
30 s each): 24 more by the time of this check. Of those 41, the same
search without `--sweep` and with the same pattern (30 s, Mac) finds an
ordinary rank for 36. Only 5 need the sweep relaxation:

```
---0LB_1RC1LB_1LD0RB_1LA0LD    33 left without --sweep
---0LB_1RC1LB_1LD0RB_0LA0LC    72
---1LB_0LC1LA_1LD0RD_1RC1RB   462
---1LB_1RC1RD_1LD0RB_0LA1LD   182
---1LB_1RC1RD_1RD0RB_0LA1LD   186
```

So the lever on these holes is side automata that know the one, two or
three cells next to the head on each side, which `utmost rank --refine`
already had; the sweep rank adds a little. Pass 3 runs the ordinary search
with the two windows over what passes 1 and 2 leave (`BSWEEP=plain`), since
the two searches are greedy in different ways and either can find what
the other misses.

### 8. How the clean (10)^k bouncer eats garbage [ran, hand]

`0LB---_0LC0RD_1LD1LB_1RB1LA` from `D: (10)^3 [0] (10)^3 g`, g 14 random
cells (scratch `eat.py`, the tape at each left turn at the far left):

```
garbage 00101111001011
     20 (10)^7 010 (1)^4 001011
     57 (10)^10 (1)^4 001011
    202 (10)^12 (01)^6 0          = (10)^12 0 (10)^6
    259 (10)^20
```

The garbage is not eaten a cell a bounce. A pass can rewrite a long
stretch of it into the bouncer's own block out of phase, `(01)^6 0` after
`(10)^12`, which is `(10)^12 [0] (10)^6`, the start shape with its centre
defect, and a later bounce realigns it. What falls is a count of defects
and garbage cells, with an out-of-phase run counted as one defect. A
side automaton that reads the half tape from its far end does not know
where the clean run next to the head starts. The count can still be read by
a weighted automaton that guesses the boundary (dimension one more than
a DFA for the block language). Neither the default solver shapes (d up
to 4, entries up to 2) nor the windows found it on this machine (1,272
left with `.*1[0]1.*`, 2,262 with a two-cell window, 30 s). This is where
a bouncer family with a bounce as a macro step would start: the state at
a far turn is `(block)^k` plus a garbage word, and the family's measure
is that defect count.

### 9. Against the prior-art scout's two notes [ran, summary]

- **The BBB(4) Collatz machine** `1RB1LD_1RC1RB_1LC1LA_0RC0RD` (Ligocki;
  `universality/prior-art-2026.md`). Distance from each of the 210 holes
  to it, in entries that differ, minimised over all 24 relabellings of
  the states and the mirror: one hole at 3 (`1LA1LB_1RC0LB_0RD1RC_0RA---`,
  no longer open on main), six at 4 (three open:
  `---1LB_1LC0RB_1LD1RC_1LB1LA`, `---1LB_1LC0RB_1LD1RC_1RD1LA`,
  `1LB---_1RC0RB_1LD1RA_0LC0LD`), the rest at 5 to 7 of 8. No open hole
  is one or two entries from it.
- **Counters left.** Besides the two of section 6, the other two
  counter-like N holes are binary counters too:
  `1LB---_0RC0RA_1RB1LD_1RC0LD` (right records `1 (10)^k [0]`, left
  `[0] (0)^(2k+1) 1`, time doubling) and `1LB---_0RC0LD_0RD1RC_1LA0LB`
  (`0 (1)^(2k) [0]` growing right, time doubling a record pair). Ordinary
  ranks with the one-cell window close `0LB---_1RC1LB_0LD1RD_1RA0RC` and
  `1LB---_0RC0RA_1RB1LD_1RC0LD` in 4 s each (pass 3), where the sweep
  search had stopped at 14 and 17 left. The level the rank uses for the
  carry is whatever the solver found; I have not read it.
- **Yokoyama's reversible (4, 2)** (`yokoyama-lab/small-machine-zoo`
  a5f5344, `docs/four-state-two-symbol-proof.md`, read; the certificate
  modules not read). Same raw material as `Utmost/Rank.lean`, automata on
  the two half-tapes, used differently. Their potential does not increase
  until the machine halts or reaches a situation it never leaves, and is
  used to bound the tape, so halting is then decided over finitely many
  configurations. Ours is a lexicographic list of weighted automata that
  strictly falls on every step outside the closed set, so it bounds the
  remaining run directly. Their 20 hardest normal forms take
  *nondeterministic* automata (`Annot.lean`). That is the same move as
  the boundary-guessing count of section 8, which a weighted automaton over ℕ
  expresses as a sum over runs, so the clean bouncers may want what their
  hardest 20 needed.

### 10. Where this leaves the bouncers [ran, kernel]

Pass 3 (jobe, ordinary ranks, one- then two-cell window, 30 s each, over
the 117 pass-2 misses with at most 300 needed transitions left): 5 more,
among them two binary counters (section 9).

**49 machines kernel-checked** (`decidability/data/4x2-sweep-certs.txt`,
`4x2-sweep-proved.tsv`, `4x2-sweep-pass.tsv`; `lake build SweepBatch`, 357
jobs, about 85 s on the Mac from Utmost's oleans; `#print axioms` on all 49
`decided` theorems gives `[propext, Quot.sound]`). Each is
`MachineDecidedBy machine decider` for the whole machine. By group: N 45,
A 3, AT 1. Patterns: two-cell window 24, one-cell window 21, three-cell
window 4. Search: 44 sweep ranks (passes 1 and 2), 5 ordinary (pass 3).

Against main's `4x2-holes-left.tsv` (171, after the everywhere batch),
16 of the 49 are already proved there (15 in `4x2-everywhere-proved.tsv`,
1 in `4x2-escape-proved.tsv`; the last column of `4x2-sweep-pass.tsv`),
so **33 are new**: N 30, A 2, AT 1. That leaves 138 (N 52, AT 43, A 32, T 11).

The 52 N holes left, by what the survey saw: translated cyclers only 20,
bouncers with translated cyclers 16, bouncers 8, halting everywhere 6,
counters 2. The bouncers left include the two clean archetypes,
`0LB---_0LC0RD_1LD1LB_1RB1LA` (`(10)^k`) and its kind, whose garbage
eating (section 8) wants a defect count that the default shapes don't
reach. The translated-cycler holes (for example
`0LA1LB_1RC0LC_1LA0RD_1RB---`, 9 left over a 5 x 2 closed set that no
split or window enlarges) fail on short class cycles whose lumped left
states hold both halting and running trails, so more classes are needed on
the left before a rank, which windows on the head's neighbours do not give.
