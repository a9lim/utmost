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
