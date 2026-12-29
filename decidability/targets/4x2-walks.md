# (4, 2): the walk on A sides (2026-12-28)

One of about ten parallel lanes. The slice: groups A (34) and AT (44) of
`../data/4x2-holes-left.tsv`, sides where V passes and only the walk's
check A fails (the walk over blanks loses precision). The 12 superlinear
sides of `../data/4x2-mac-growth.tsv` are the counters lane's.

Scratch: the session scratchpad `lane-walka/` on the Mac.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

(nothing yet)

## Log

### 1. The simplest case, `---0LB_1LC0LC_1LA0RD_1RD1RC` L, by hand [ran, hand]

Visits enter only A, B, C (left moves), come back only in C or D (the
states that move right), and every visit that reaches the blanks below the
word halts (`V(A, [])`, `V(B, [])`, `V(C, [])` all halt): visits keep the
length of the word. The walk over blanks is `(q, L) -> V(q, 0 :: L)`: from
D it is the glider `D -> 1RD`; from C it is `L -> 1 :: L'` while
`V(A, L) = (D, L')`, into D (glider) when `V(A, L)` comes back in C, a halt
when it halts.

- **Gliders.** Besides D, `C: (10110)^j 111 X` for every j (minimal glider
  prefixes 111, 10110111, 1011010110111, ...; `glid.py`): a regular set,
  but its prefixes are unbounded, so no K-prefix sees all of it.
- **Real walks are at most 2 steps** outside that glider: over all words to
  16 cells (`sk.py`), from C: 8456 already gliders, 53156 halt at once,
  2297 + 168 after 1 step, 1458 + 1 after 2, none after 3.
- **One walk step is a bouncer.** The visit `V(A, L)` sweeps down the whole
  word in a staircase (C, A, B, C, D-bounce, ...), reaches the bottom,
  climbs part way as a D/C run (`D0 -> 1RD`, `D1 -> 1RC`, `C1 -> 0RD`) until
  C meets a 0 and turns down again, and so on; it comes back only when an
  ascent reaches the top. On `1010101010110111` (16 cells) three full
  sweeps, 91 steps. So the double sub-visits (A on 1, B on 1: a sub-visit,
  then a second on what the first left) are the sweeps of a bouncer.
- **The walk's one-step predicate is not regular in either direction.**
  `P(L)` = (steps to glider or halt, how it ends). Distinct residuals of
  bottoms u (functions `v -> P(v u)`, tops v to 7 cells), for u of 0..9
  cells: 1, 2, 3, 4, 5, 7, 10, 14, 20, 28; even the first step's state
  alone gives the same counts. Of tops v (bottoms to 8 cells), v of 0..10
  cells: 1, 2, 3, 5, 6, 9, 15, 19, 29, 42, 61 (`resid.py`, `resid2.py`).
  So no reverse DFA (the extent family's classes) and no top-down DFA makes
  the first walk step exact; the visit types (bisimulation, `types.py`)
  grow 1, 2, 4, 5, 7, 11, 15, 22, 36, 53, 80, 128, 174 for words of 0..12
  cells. An abstraction can only be sound and coarse here, and the
  question is whether a coarse one can be acyclic.

### 2. What kind of loss: the table or the classes [ran, hand]

The extent table is exact *as a set* wherever a cell makes one sub-visit:
the sub-visit's word is a disjoint union of full keys (`refine`), its
outcomes are the classes of the words left, and `cons` prepends exactly. So
on a cell process with one sub-visit per cell the outcome set of a key is
the exact image of the key's words, and the walk graph is the *existential
abstraction* of the real walk (an edge iff some word of the node steps to
some word of the target). Correlation is lost only where a cell makes a
second sub-visit on what the first left (the sweeps of section 1).

`survey.py` (random words to 30 cells, walks to 80 steps): time over depth
of each deep visit is about 2.1 to 2.2 (one descent and one ascent) on
most of the 78 sides; well above that (several sweeps a visit) on about a
dozen, among them `---0LB_1LC0LC_1LA0RD_1RD1RC` L (3.1),
`---0LB_1RC0LC_1LA0RD_1LB1RD` L, `---1LB_0LA1RC_1RD0LC_0RC1LA` R,
`---1LB_1LA1RC_1RD0LC_0RC0LA` R (8.9), `0LA1LB_0RC1RB_1LA0RD_0RB---` L
(median 64) and `0LB---_1RC0LC_0RD0LA_1LA0RC` R (median 114).

The existential abstraction, sampled (`exabs.py`, all words to 14 cells and
20,000 random ones, prefix K and blank/nonblank rest), is cyclic too:

- `---0LB_1LC0LC_1LA0RD_1RD1RC` L at K = 5..12: self-loops at
  `C:(10110)^j..|+`, the near-gliders (the glider is `(10110)^j 111`). A
  reverse DFA for the glider language (`rdfa.py`, 10 classes) with
  `extcert` at K = 3..8 still fails: there the table's own loss (sweeps)
  adds edges (`C:10101010|+` has 3 real successors, 10 abstract).
- `---0LB_1RC0LD_1RB0RB_0LA1LB` R (no glider from B; walks `B2 B6 B11 D4
  A0`, each B-visit reading deeper): at K = 7 the cycle
  `B:0000000|+ B:0000001|+ B:1010100|+ B:1010101|+` is in the sampled
  existential abstraction as well (`B:1010101 X -> B:1010101 X'` has one
  witness in 2^13).

So prefix classes fail even with exact images. The walk's step predicate
is far from regular in practice: on this second side the residual counts
of `[the walk takes >= 1 step]` (bottoms to 12 cells, tops to 6) run 1, 2,
4, 7, 9, 12, 16, 21, 27, 37, 48, 58, 64, and of `[>= 2 steps]` 1, ..., 261
at 12 cells, still growing (`resid4.py`). Walk lengths grow with the word
on most sides the growth table calls bounded (`pdist.py`: this side 5
steps at 14 and 16 cells, the visits reading deeper each step).

### 3. Fresh cells: how much of each walk step reads below everything read before [ran]

`fresh.py`: real walks from every right-entered state on all words to 10
cells and 400 random ones to 24; for each walk that ends, the longest run
of consecutive walk steps that read no *fresh* cell (none below every cell
an earlier step read). If such runs are short, a measure "cells not yet
read" (a frontier moving down the word) does most of the work and finite
classes only have to make the short runs acyclic. Of the 78 sides: maxrun
0 or 1 on 9 (`---0LB_1LB0LC_1LA0RD_1RD1RC` L, `---0LB_1LC0LC_1LA0RD_1RD1RC`
L, `0LB---_1LC0RD_1LB0LA_1LC1RB` L, `---0LB_0LC1LC_1RD0LA_1RC0RD` R,
`---1LB_1LC0RD_1LA0LC_1RD1RB` L, `---1LB_1LC1RD_1LD0LB_1LA0RB` L,
`---1LB_1RC1LD_1RD0RB_0LA0LB` R, `0LA1LB_1RC0LA_1RB0RD_0RB---` R, and the
first side of the list), 2 or 3 on a dozen more, and long (10 to 107) on
the linear and counter sides, where shallow steps run on over a processed
top (`---0LB_1RC0LD_0RB1RB_1LB0LA` R from `D:000100001`: steps of depth 10,
0, 6, 4, 0, 8, 0, 16, 4, 0, 8, 0, then a halt).

(Note from main, 2026-12-28: Yokoyama's reversible `(4, 2)` in Lean uses a
potential built from finite automata reading both half-tapes; and the BBB(4)
champion `1RB1LD_1RC1RB_1LC1LA_0RC0RD` has Collatz-like rounds `D(3k+1) ->
D(5k+6)`, `D(3k+2) -> D(5k+7)` with no halt, not a hole. Collatz watch here:
the round maps seen on this lane's sides so far are the bouncers' `m -> ~3m/2`
cut off by the input, section 4.)

### 4. A frontier: the cells no visit has read yet [hand, ran]

`---0LB_1RC1LA_1RD0LC_1RB1RB` R (group A; the growth table calls it linear,
39 at 16 cells) is the clean bouncer's sibling: `C: 0^a (10)^j Y -> C:
0^(a+3) (10)^(j-1) Y`, one walk step a block, then a bounce `B: (01)^m Y'`
with `m` about `3/2` of the last, eating one cell of `Y` a round. Walks are
exponential in `|Y|` (rounds of 7, 11, 17, 26 steps from a 23-cell word),
so no extent certificate can bound them (section 7 of `4x2-macro.md`).
What falls is lexicographic: the cells of `Y` (the bounces read them), and
inside a round the blocks left to eat. In absolute positions the round's
eating steps read only cells an earlier step has read; the bounce reads
one cell below everything read before.

That suggests a different abstract word: `(p, l, f)` = a prefix of K
cells, the *processed* cells below it (between the prefix and the deepest
cell any visit has read, the frontier) with class `l` of a reverse DFA
whose class 0 is the empty word only, and below the frontier a *fresh* word
U, nonblank (`f = 1`) or blank (`f = 0`). A ghost of the real walk carries
the frontier, which only moves down. A visit that reads the top of a
nonblank U is fresh, and `ext U` falls; visits on the blank U are
simulated and the cells they touch join the processed part. The rank is
lexicographic: `ext U`, then the walk family's ranked walk on the edges
with no fresh read (levels, potentials, and bounds on a weight of the
processed part, as `Extent` carries them). The glider is a set of abstract
nodes; a word is in it if one of its frontier positions puts it there, so
the decider can test it. Prototype: `fwalk2.py` (scratch), with
`fcheck.py` (real ghost walks against the abstraction: 0 unsound steps over
3,000 random walks) and `fkeys.py` (real against abstract outcomes per key).

On the bouncer the prototype fails with a cycle on blank-U nodes. The
culprit is real: with nothing below, `C: 0^10 10` bounces to `B: (01)^6`
but `C: 0^14 10` escapes, so a run of the last round depends on the 0-run
mod 6 (the macro lane's `(a + 3j) mod 6`). Run classes counting the 0-run
mod 6 and the blocks mod 2 (20 classes) still leave cycles at K = 3..6.

The prototype passes none of the 78 sides (`fsweep.py`, D1 and one- and
two-cell bottom classes, K = 2..6, four weights; one apparent pass was a
bug in its cycle check, which missed zero-weight self-loops). [ran, dead
for now]

### 5. Main's hole list of 2026-12-28: 75 of my sides left [read]

The sweep batch closed `---1LB_0LC0LD_1RD1RC_1LA0RC`,
`---1LB_1LC0RB_1LD1LA_1LC1RD` and `0LB---_1LC0LB_1RD0LA_0RC0RD`; the other
75 sides (75 machines) are still holes.

### 6. The walk's residue, read by the rank: a pattern closes the bouncers [ran]

The macro lane's diagnosis of `---0LB_1RC1LA_1RD0LC_1RB1LC` R
(`4x2-macro.md` section 1) is that the round's fate depends on `(a + 3j)
mod 6` for `C: 0^a (10)^j 1 ...`, a residue no one-run class sees. A rank
can see it if its side automata do: `--refine` with the right half (the
side the walk reads, nearest cell first) `(000000)*(1010)*1.*` gives side
automata that know the 0-run next to the head mod 6 and the `(10)` blocks
after it mod 2, read from the far end (the maximal suffix of that shape
is a deterministic property). With that one pattern `utmost rank` finds
and checks a rank, 6 to 23 s on the Mac, for six of the eight `1RC1LA` /
`1RC1LB` bouncer sides:

```
---0LB_1RC1LA_1RD0LC_1RB1LC   18 levels   14 s
---0LB_1RC1LA_1RD0LC_1RB1RB   16 levels   16 s
---0LB_1RC1LA_1RD0LD_1RB0LD    9 levels   15 s
---0LB_1RC1LA_1RD0RB_1RB0LD   23 levels   13 s
---0LB_1RC1LA_1RD1LD_1RB0LD   13 levels   23 s
---0LB_1RC1LB_1RD0RA_1RB0LD   12 levels    7 s
```

So the walk family was the wrong shape for these, and the rank family
had the right shape with the wrong automata: the windows (one to three
cells) do not count a run mod 6. `blocks.py` (scratch) reads the shape
`X^a B^j Z` most common near the head in real walks of each side and
writes patterns `(X^M)*(BB)*Z.*` (M = 6, 4), mirrored for L sides; a pass
over all 75 with those runs on jobe (`~/scratch/walka`).

The pass (`walkpat.py --search`, tag `b90`: four patterns a machine, 90 s
each, eight at a time on jobe under load, about 4x slower than the Mac)
adds four machines whose shape is `0^a (100)^j 1`, closed by
`(000000)*(100100)*1.*`: `---0LB_1LC0LC_1RD1LA_1RC0LD`,
`---0LB_1RC0LC_1RD1LA_1RC0LD`, `---0LB_1RC1LD_1RB0LC_0LC0LA`,
`---0LB_1RC1LD_1RB0LC_0RC0LA`. Their walks look like the `(10)` bouncers:
the 0-run next to the head grows by a few cells a step, and a bounce
writes `(100)^j` (scratch trace of `---0LB_1RC0LC_1RD1LA_1RC0LD` from
random words: `D: 0^a ...` growing, then `A: (100)^3 ...` and a halt, or the
0-run eats the word and the walk escapes). Two of the Mac's six missed on
jobe at 90 s, where load made them slower; certificates are certificates,
so the batch takes the union.

**First ten kernel-checked** (`WalkABatch`, commit 8459874): 82 jobs,
42 s wall (135 s CPU) on the Mac from `Utmost.Cell`'s oleans, 4.2 GB peak;
`#print axioms` on the ten `decided` theorems gives `[propext,
Quot.sound]`. [lean]

### 7. The defect batch overlaps; WalkABatch is the four `(100)` bouncers [read, lean]

The defects lane's `DefectBatch` (main ba60f88, `4x2-defect-proved.tsv`)
already holds eight of my twelve: the six `(10)` bouncers of section 6 and
the two L sides `1LB---_1LC0RB_1LA1RD_1RA0RC`, `1LB---_1LC1RD_1LA0RC_0LC0RB`.
Its frame patterns (`B3+Z3L`: the last two zeros on the left `3k` apart,
with the ones since the last 0 mod 3; `O3+Z3`) ranked them with `--sweep`
at 20 s a try, three sets a machine. My residue patterns ranked the six with
one pattern each, plain search, 7 to 23 s on the Mac, and the two L sides
at the first or second 90 s try on jobe. That is about the same cost. Both
patterns tell the side automata the phase of the run next to the head
against the last break, read from the far end. Mine is read off the walk's
shape, one per machine, and theirs is a generic set. Those eight are left
out of WalkABatch.

The four `(100)` bouncers (`0^a (100)^j 1`, pattern `(000000)*(100100)*1.*`)
are in no proved list on main and are still holes there (115). The frame
sets ran over them (defects section 7) without a rank, so this is where the
two families differ.

**WalkABatch, final**: 4 machines (`4x2-walka-certs.txt`,
`4x2-walka-proved.tsv`, `4x2-walka-pass.tsv`; `python3
decidability/docket4x2/walkpat.py --emit decidability/data/4x2-walka-certs.txt
decidability/data/4x2-walka-proved.tsv lean`, then `lake build WalkABatch`):
40 jobs, 7.8 s wall (29 s CPU) on the Mac from `Utmost.Cell`'s oleans, 1.2 GB
peak RSS. `#print axioms` on all four `decided` theorems gives `[propext,
Quot.sound]`. Each is `MachineDecidedBy machine decider` by
`machineDecidedBy_of_rank`. [lean]

### 8. What the residue patterns leave [ran, hand, open]

Pass 1 (`b90`) left 63 of the 75. Pass 2 (scratch `pass2.py`: the two
generic winners, blocks mod 3, a pattern plus the one-cell window, the
shape on both halves, the third shape, two shapes at once; 120 to 150 s a
try on jobe) finished 5 of them with no rank before I stopped it. The
nearest was `---0LB_1LC1RB_0LD1RD_1LA0RB` L, at 12 transitions left. The
defects lane's frame sets had already run over all of these. [dead]

The rest are not run-residue walks:

- **Counters under a prefix.** `---1LB_1LA0LC_1LA0RD_1RC1RD` L, from
  `D: (01)^7 0111`: the walk writes `(101)^k` next to the head, one block
  per two steps, and below it a region that counts (`1111`, `10101`,
  `0111`, ... between walls). Visit lengths grow with it (7 to 121 steps by
  walk step 60). `---1LB_1LB0LC_1LA0RD_1RC1RD` L grows faster (walks of
  3,205 at 28 cells), as do `1LA0LB_0LC0RD_0RA---_0RB1RD` and
  `1LA0LB_1LC0RD_{0,1}LA---_0RB1RD` (3,700 or more, and some glide).
  These look like the counters lane's material.
- **Glider-dominated AT sides.** For example `---0LB_1LB0LC_1LA0RD_1RD1RC` L and
  `---0LB_1LC0LC_1LA0RD_1RD1RC` L. Of 3,000 random words, about 1,750
  glide, and the longest walk that ends has 1 or 2 steps
  (`growth2.c`, scratch). What the A check lacks there is the glider's
  boundary (section 1: the minimal glider prefixes `(10110)^j 111` are not
  a class the reverse DFA can carry with a bounded prefix). It is not about
  walk length.
- **Bounded walks without glides.** `---0LB_1RC0LD_1RB0RB_0LA1LB` R (at
  most 5 steps at every length) and `0LB---_1LC1RD_1LA0RD_1RB0RC` L (21).
  Walks are bounded, but the set of words with at least one step has
  residuals growing about like `2^n` (section 2), so no finite class
  abstraction of the walk family is exact on them.

Collatz watch, final: no round map with mixed expansion and contraction on
any side I looked at. The bouncers' `k -> 3k/2 + 2` is applied at most once
(the macro lane's section 1), and every rank found is a lexicographic
measure.
