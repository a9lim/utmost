# (4, 2): kind 2's extensions, by hand (2026-12-28)

The extend lane. The piece: kind 2, `---0LB_1LB0LC_1LA0RD_1RD1RC`, an N/T-survey
hole (group AT in `../data/4x2-holes-left.tsv`) that ranks over its evtc closed
set once the right frontier is exempt (`../data/4x2-nt-exempt.tsv`,
`../data/4x2-aside-exempt.tsv`). What is missing is `hE` of
`machineDecidedBy_of_rank_exempt`: the right frontier is visited finitely often
outside the closed set. Starting point: `4x2-flat.md` sections 2 and 4.

Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/extend/`.

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

(none met yet)

## Log

(Main's correction, 2026-12-29: kind 2 is group AT, and its exempt rank is in
`../data/4x2-aside-exempt.tsv`: rank with the right frontier exempt, 18 left with
the left exempt, 8 with both; visits L 4,4,5,5, R 2,2,2,3. H1 is now closed in
Lean, `lean/Decidability/M4N2/Halters/H1.lean`, a second template beside H4.)

### 1. Structure of an epoch (from one extension to the next) [ran, hand]

Probes in the scratchpad (`sim.py`, `trace2.py`, `trace3.py`, `turnseq.py`,
`zones.py`, `smap.py`, `ycheck.py`, `wtable.py`, `wtest.py`, `deadtest.py`).
Machine: `A0` halt, `A1 -> 0LB`, `B0 -> 1LB`, `B1 -> 0LC`, `C0 -> 1LA`,
`C1 -> 0RD`, `D0 -> 1RD`, `D1 -> 1RC`. A *turn* is `C1` reached by a left
move (`B1 -> 0LC`); `C1` reached from `D1` continues right. An extension is
`C0` on the first blank right of all 1s.

- **Right run as a parity parse** [hand]. From `D` at cell `h`, the run stops
  at the first `0` preceded (within `[h, ..)`) by a 1-run of odd length (`C0`,
  writes 1, turns left); it reaches the first blank in `C` (extension) iff
  every 1-run is even except the last, which is odd, and in `D` (glide) iff
  every 1-run is even. Passed cells: `0 -> 1`, `11 -> 10`.
- **Every right half after the first extension holds no `000`** [hand], and
  every right run starts on a fresh left-run block `0 1^a 0 1` (tape order),
  so a right run that reaches the frontier passed exactly one block with `a`
  even and then C-parsed the rest, `(1 0^j 1)*`, `j <= 2`. Hence **every
  extension after the first has left half `Y 0 W`, `W` in
  `1 (10)^b 11 (0 1^j 1)*`, `j` in {0,1,2}**, the `0` being the final turn
  cell (`ycheck.py`: all observed `W` are of this form; b = 0 gives `111...`).
- **Turns creep** [ran]. Within an epoch the turn cells advance by exactly one
  per round almost always (`turnseq.py`: in 1,397 of the 2,303 epochs ending in
  an extension the turn steps are all `+1`; the rest add one backward jump
  (the left run crossing the front) or a forward jump of 2, 5, 8). Each turn
  writes 0, so the front leaves the **trail of zeros**; the *zone* is the
  tape from the front to the frontier. Zones at turns all start `001` or `011`
  (`zones.py`), and a `+1` round maps `0010r -> 001r` (hand trace) and
  generally rewrites a prefix of the zone up to the right run's turn-back.
- **What an extension leaves** [ran]. Epochs that stay right of their first
  turn map the touched suffix `s` to `0^k T` with `T` short: e.g.
  `1110101 -> 00111011`, `1110110101 -> 00000011101`, `11 0^(2b) 1 ->
  0 1 (10)^b 11` (`smap.py`). From `U 0^(t+1) W` (`wtable.py`, every `W` with
  b <= 4 and <= 5 segments, t = 1..5) the next extension, when it does not
  read `U`, always has tail `0^k 111011` or `0^k 11101` after the part of `W`
  left of its last internal wall `111`, which is kept; the run enters `U` only
  in state `B`, having eaten the trail (right half `1^(t+1) V`).
- **111011 glides** [hand]: from `X 111011 C[0]` the run never reads `X` and
  ends with `D` on the blank (trace in §1 scratch). `11101` instead enters
  the stuff left of its trail in `B`.

### 2. Why "Y arbitrary" is not enough, and what that means for a proof [ran]

- From `Y 0 W` with `W` in the form above and `Y` arbitrary there can be **two**
  more extensions: `W = 11101010101`, `Y = 0110101001011011011101111`
  (`wtest.py`, 3 of 200,000). With `W = 11101` and `Y = U 0^k`, one more
  extension happens for some `U` (e.g. `Y = 111110`, `Y = 101110` +
  `U = 111010000010`, even `Y = 0^6` with `U = 1110111111101`).
- Yet no run ever gets a 4th. So the bound of 3 uses what lies left of the
  trail at the 2nd and 3rd extensions, not only the tail: at the 3rd, the cells
  left of the final turn end `000000`, `111010`, `110110` or `101110`
  (`ycheck.py`), and the epoch from `11101` crosses into them.
- Consequence for certificates: a level function `g` over side classes has to
  separate reachable 2nd-extension configurations `Y 0 W` from unreachable ones
  with the same tail, so its left automaton must see structure of `Y` beyond the
  trail; and the third epoch can cross into material untouched since the first
  (`smap.py`: 3 of ~1,000 second epochs crossed and still extended).
- Exact block-parity rule, partial [ran]: if an epoch never crosses its first
  turn, "extension iff the first left run's units `a_i` have an odd number of
  even `a_i`" predicts 1,889 of the 2,303 extensions and 3,801 of the 4,215
  glides; the 414 misses are near-part turns that flip the parity of the deep
  run. Not a proof.

### 3. The C-walker: kind 2 as two stacks [hand, checked against the machine]

Every step of the machine but the halt belongs to a jump of `C` (`jumps.py`):

- `C` on 1 at `x` (**right jump**): `D` walks right over the zeros `0^a` after
  `x` writing 1s and passes the 1 that ends them; `C` lands one cell further.
  `[1] 0^a 1 y -> 0 1^a 1 [y]`. With no 1 to the right: the `D` glider (N).
- `C` on 0 at `x` (**left jump**): `A` needs a 1 at `x-1` (else halt), `B`
  walks left over `0^a` writing 1s and zeroes the 1 that ends them; `C` lands
  one cell further. `y 1 0^a 1 [0] -> [y] 0 1^a 0 1`. With no 1 to the left:
  the `B` glider (N).

Write the half-tapes outward from `C`, `l` leftward and `r` rightward, and `c`
for `C`'s cell. Then

- RJ: `c = 1`, `r = 0^a 1 d r'`  =>  `l := 1^(a+1) 0 l`, `c := d`, `r := r'`;
- LJ: `c = 0`, `l = 1 0^a 1 e l'` =>  `r := 0 1^a 0 1 r`, `c := e`, `l := l'`;

so the run is two stacks with a bouncing head: right-jump phases pop `r` (and
stop at `d = 0`), left-jump phases pop `l` (and stop at `e = 1`), each pushing
onto the other side. An **extension is a left jump with `r` empty**; it
follows an RJ phase that parsed all of `r` as `(0* 1 1)* 0* 1`, and the cycler
is the case `l = 1 1 1 ...`. A right jump onto the last 1 of the tape with gap
`a >= 2` always lands in the cycler, so extensions come in two types: gap 1
(tail `[1] 0 1 -> [0] 0 0 1`, frontier +1) and gap 0 (tail `1 0^b [1] 1 ->
[y] 0 1^(b+1) 0 1`).

The point for a proof: **after the first extension `r` holds only what the
machine pushed**, since it was empty. Everything old is in `l`, below what the
RJ phases pushed on top of it. In epoch 2 of every three-extension run seen so
far a `111` glider (`0111[0]`, LJ gap 0 then RJ gap 2, one cell a period: the
cycler, moving through material instead of blanks) forms and sweeps right
through `r`; at the end it either becomes the cycler (N), or the third
extension (`111 [1] 0 1` at the end, tail `111011`), after which it meets the
last 1 and becomes the `D` glider.

### 4. The epoch map, and the bound as two levels of prefixes [ran]

At an extension `r` is empty, so the run from one extension to the next is a
partial map `Phi` on the outward left word `l` (`tops.py`), defined when the
epoch ends in an extension and `Phi(l)` does not start `111` (the cycler).
The frontier claim is: no chain `l1 -> l2 -> l3 -> l4` (at most three
extensions outside N; from any start the first extension has an arbitrary
`l1`).

An epoch reads `l` to a finite depth `d` and leaves the rest alone:
`Phi(l) = T . l[d:]` with `T` (length `d + 1`, the cell the extension wrote
first) a function of `l[:d]` (`phimap.py`; asserted on every run). So the
levels are sets of prefixes, and the rest never matters:

- **Level 2** (`tops2.py`): from 200,000 random `l1`, 287 distinct tops `T`
  of `l2` (outcomes of epoch 1: halt 50%, cycler 27%, extension 18%, `D`
  glider 6%). For every top of a second sample (185), `T . rest` allows at
  most one more extension for every `rest` up to 10 cells (exhaustive) and 300
  random longer ones: 25 tops allow one, 160 none.
- **Level 3** (`tops3.py`): from 300,000 `l1`, the third extension's tops
  relative to `l2`, 39 distinct, nearly all `110111 0^j ...` (outward; tape
  order `... 111011 [0]`), a few `10111...` and `11010111...`. For every one,
  `T . rest` has no further extension, every `rest` up to 12 cells.
- The consumed prefixes that lead to an extension (`pset.py`) are 518 up to
  22 cells, growing about 1.4 times a cell; the Nerode classes of the epoch's
  outcome on prefixes (continuations up to 6, `nerodeP.py`) reach 171 at
  length 12, about 30 more a cell, no sign of closing. Tops of level 2 look
  like words over `110`, `10`, `111`, `0` (`110 (10)^m 110`, `110 (10)^m 111
  00`, `10 111 000 ...`), but I have no grammar for them.

So the conjecture splits into three statements about prefixes: `Phi(any)`
has a top in `T2`, `Phi(T2 . any)` a top in `T3`, `Phi(T3 . any)` is
undefined. The third is easy for the `110111` tops (Lean, below).

### 5. Lean: the reduction and the jumps [Lean]

`lean/Decidability/M4N2/Extend/Kind2.lean`, target `ExtendBatch`
(`lake build ExtendBatch`, about 1 s, 0.6 GB; `[propext, Quot.sound]`):

- The rank needs only `C:.*[0]` exempt (5 levels, dims `[1,2,2,2,3]`, 0.8 s),
  not all four states. Emitted unchanged, then `decided_of_frontier (h :
  FrontierSettles)`, `FrontierSettles` being: from `C` on a blank with blanks
  to its right, any left half, the run halts or enters the closed set. The
  same shape as `Docket/CounterC.lean`.
- `leftJump`, `rightJump`, `haltAt`: the C-walker's macro steps as run
  equalities (`a + 3` and `a + 2` steps).
- `glide_110111`: from `C` on the frontier with outward left `110111 w`, seven
  jumps and one step reach the `D` glider, any `w`. That is level 3's main
  case.

Open: `FrontierSettles`. Nothing here is decided, so no `4x2-extend-proved.tsv`.

### 6. What a proof of `FrontierSettles` needs [hand, open]

- **Descent is exactly a recognizability question.** A Mitm's abstract
  transitions are each realized by real half-tapes, so over unions of classes
  the abstract step is the concrete one. A Descent certificate exists iff some
  side automata make sets `Q2 ⊇ Q1 ⊇ Q0` unions of classes, each closed, each
  containing what follows an extension from the one above, `Q0` with no
  extension outside N. The exact sets (reachable after k extensions) would do
  if they are recognizable relations. What is known about them: after the
  first extension `r` never holds `000` and the touched part of `l` never
  `1111` (`modes.py`); the right windows of 6 or 8 cells do not separate the
  levels (`fwin.py`: all windows seen at level 3 also occur at level 1); the
  level lives in the top of `l`, which the run pops and rebuilds many times an
  epoch, so a left automaton has to be exact under popping on the reachable
  part (a suffix automaton loses the deeper cells). Not tried: learning the
  two automata from the reachable sets (not from exact `g`, aside2 §8).
- **A buffer recursion (the lead).** When an epoch's first left-jump phase
  runs past its top `T` into the rest `X`, it does so with `c = 0` and `r = R`,
  the words it pushed (for `T = 110110`, `R = 001001`). From there it runs
  exactly as the epoch from an extension at `X`, `r` empty, until a right
  phase reaches the bottom of `r`: where the epoch from `X` would extend with
  `Phi(X)`, this one stands at `(Phi(X), 0, 01001)`. So extension counts obey
  a recursion `count(T . X) = f(buffer, the run from X)`, and if the buffers
  that occur form a finite set, the bound is a finite-state fact (H1's shape:
  a measure over a finite product, checked by `decide`). First check
  (`buffers.py`, 231 level-2 tops, rest `111...`): epoch 2's first event is a
  halt (69), a glide (63), the extension (39) or a crossing (60), and the 60
  crossings have 60 different buffers (`0011`, `001001`, `0011001`,
  `001001011`, ... up to 24 cells, words over `001`, `0011`, `01`). So the
  buffers are not a finite set; the recursion would have to run over a regular
  language of buffers, a transducer rather than a finite product. Weaker than
  hoped, still the most concrete handle I have.
- The relative `0LB---_1LC1RD_1LA0RD_1RB0RC` is a different walker (`B1 -> 1RD`,
  `D0 -> 1RB`); nothing here transfers as is.

