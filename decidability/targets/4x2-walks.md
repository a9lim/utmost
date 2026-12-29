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
