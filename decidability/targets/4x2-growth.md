# (4, 2): growth bounds for the T-side counters M2 and M1 (2026-12-29)

One of several parallel lanes. The piece: M2 `---1LB_0RC1RD_1RB0LC_1LA0LD`
(right side) and M1 `---1LB_1RC0LB_0RB0LD_1LA0LD` (left side), whose visits
fall lexicographically, so that each is decided once every visit's growth past
its word is bounded. Earlier lanes: `4x2-tcounters.md` (M2, §1-7.9) and
`4x2-nested.md` (M1). Probes in `../docket4x2/growth/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

Nothing Collatz-like. M2's visits are a particle system on a sea (below, §2):
conveyors, defects pushed one step per pulse, no residue-class round map.

## M2

Notation as in `4x2-tcounters.md` §7.2: `F(x) = beta(00x)`, words near-first,
`F(x) = (A, 10 A(x))` or `(D, 00 D(x))`; `A(x)` and `D(x)` sit in place (at
`x`'s first cell). A call "at q" has its argument's first cell at `q`, its
visit starting at `q - 2`. `X(x)` is the most cells past `x`'s far end the
visit writes a 1 on (C1 says `X <= 1 + R`, `R` the number of 1-runs), `L(x)`
the net far-end move. `m2ev.py` is the recursion with an event log in absolute
cells (checked equal to `tcounters/m2F.py` on every word to 14 cells);
`m2tape.py` runs it on a global tape for traces; `m2tab.py` memoizes
`(type, word, L, landings, X)`.

### 1. The landing before an escape, and token landings [hand]

A landing is a leaf `F(1)` on the far end's last cell. Who calls it:

- a 00 token two cells before: then the nest is `F(A(1)) = F(01)`, an
  escape. More generally `F(00 1^b) = (00)^j F(00 1^(b-2j))` ends in
  `F(001)`, `F(0011)` or `F(00)`, all escapes: a parse that reaches the last
  1-run through a 00 token escapes (after at most one landing).
- a nest `F(u)` with `u = 1`: impossible, since `A(x)` always starts with 0
  (`A(1) = 01`, `A(10y) = 01y`, `A(11y) = 00y`, `A(0 1^k 0 x) = 0^k F(x)`,
  `A(00x) = F(x) = 00 D(x)` for D-type `x`).
- a token `0 1^k 0` whose last 0 is the single zero before the last 1: the
  far end `0 1^k 0 1` becomes `0^k 1 0 0 1` (with `10` written two cells
  before the token), one cell longer.

So every landing but possibly the last is a **token landing**, on a far end
`... 1^k 0 1` reached by a passing parse, and it leaves the far end
`1 0^(k+1) 1 0 0 1`. For termination (no escapes in an infinite run) only
token landings matter. The next token landing needs the last zero run back
at 1, which takes a leaf on the second-to-last 1 (`1001 -> 100101`), i.e. a
parse arriving there in leaf mode (`4x2-tcounters.md` §7.7 says the same from
the other side).

### 2. The far region is a particle system [hand, ran]

`m2zr.py WORD` prints the tape at every leaf, nest and landing as the list of
zero-run lengths between single 1s (`k[r]` for a run of `r >= 2` ones).
On `0^31 1101`:

    nest   q= 20  f= 36  22 3 3 2 2 1
    leaf10 q= 24  f= 36  22 1 2 2 2 2 1
    nest   q= 22  f= 36  22 1 2 2 2 2 1
    land   q= 36  f= 37  22 1 2 2 2 2 2
    nest   q= 16  f= 37  18 5 2 2 2 2 2
    leaf10 q= 22  f= 37  18 3 2 1 2 2 2 2
    ...
    D 2 3 2 2 1 2 2 2 1 2 2 1 2 2

The rules, in a region of single 1s (gaps = zero runs between them):

- **Boundaries never sit on a gap's first cell.** Every call starts on a cell
  whose left neighbour is 0 at the time (a token's last 0, a 00 token's
  second 0, or the `10` the inner call of a nest wrote), so a parse boundary
  is never right after a 1. Hence in a gap of 2 a parse is at the gap's
  second cell with one zero left and takes a token `0 1 0`; **a region with
  every gap <= 2 holds no 00 token, so no nest starts inside it.**
- **The sea is a conveyor.** Through gaps of 2 a passing parse rewrites
  nothing (`F(0 (100)^n T) = (100)^n F(0 T)`, §7.4 there).
- **Defects stop parses.** A passing parse stops at the first odd gap, as a
  leaf on the 1 after it. On a gap of 1 followed by a gap `c` the leaf moves
  that 1 one cell right: `(1, c) -> (2, c - 1)`, so a defect moves one step
  per hit, two defects (1, 3) annihilate into (2, 2), and (1, 1) makes a
  run `11`.
- **Leaf mode plants defects.** A leaf `F(10y)` entered with two zeros to
  spare does `(z_j, z_{j+1}) -> (z_j - 2, 2, z_{j+1} - 1)`: a new 1, and the
  next gap changes parity.
- **Landings eat the last defect**: `... 2 1` (gap 1 before the last 1) and a
  passing parse give `... 2 2` and one more cell.

A long zero run is the pulse source: a block `0^(2m)` over an A-type result
nests at its 1st, 3rd, ... token from the bottom, and the nests iterate
`S(w) = 00 F(w)`: `A(0^(4j) y) = S^j(A(y))`, each pulse four cells further
left (`22 -> 18 -> 14` above). Saturation (`X(0^a 1101) = 3` for every large
`a`) is the shielding of §7.4 there seen as particles: each pulse cycle plants
a defect behind the last one and pushes the one in front by a single step, so
after the first few cycles no defect reaches the far end.

### 3. What a context-free fuel would need, and why there is none [ran, dead]

The far-tape game (`m2game.py`): a tail `T` and an adversary who calls `F` at
offset 0 or 1 of `T` as often as it likes. From `1001`, `1001001` and `10101`
the landings found grow without bound with the search depth (11 at depth 30,
frontier still open). So no function of the far part alone bounds the
landings: whatever bounds growth has to see how the near part generates
pulses. This is the cell-chain version of §7.5's "fuel is made at the far end".

### 4. Small facts about growth [ran]

- Max `X` over every word to 19 cells, by number of 1-runs `R` (`m2xr.py`):
  `R = 1`: 1; `R = 2..6`: 3; `R = 7`: 2; `R >= 8`: 0 (alternating words). So
  C1's `1 + R` is reached only at `R = 2` to 19 cells, and is loose by far
  for larger `R`.
- Zero prefixes extract at most 3 from any tail: `tau(t) = max_a X(0^a t)`
  is at most 3 for every tail `t` to 12 cells, `a <= 40` (`m2tail.py`); the
  3s are tails ending `1^k 0 1` or `1 0 1` behind runs.
- The nest law with the true excursion, `L(y) + X(A(y)) <= 1 + R(y)` for
  A-type `y`, holds on every word to 16 cells with equality only on
  `0^9 11 0 1` and `0^5 1^8 0 1` (`m2tab.py` style tabulation); it is what
  C1 for `00y` needs, but `X(A(y))` is not reachable by induction since
  `R(A(y))` overcounts the sea runs `A` makes (`R(y) - L(y) - R(A(y))` runs
  from -5 to 5).
- **C1 hill-climb** (`m2climb.c`, words to 120 cells, about 3M visits): no
  word with `X - R >= 2`; `X - R = 1` only with `R = 2` or 3
  (`0^7 1^8 0 1`, `0^27 11 0 1`, `0^7 1 0^20 11 0 1`); largest `X` found 5
  (`0^5 1 0^10 11 00 1^8 0^5 1 0^5 1^6 0 1`, 47 cells, `R = 6`).

### 5. C3: nests never start past the input's far end [ran, open]

**Conjecture C3.** In `F(x)`, every nested call `F(u)` starts at or left of
the last 1 of `x`. [ran: every word to 17 cells; 20,000 random words to 190
cells; the hill-climbers' extremal words.] Leaves do go past (to `f0 + 4` on
the `X = 5` word); calls starting past `f0` are almost all token sub-calls
(passing parses), and a 00-token sub-call past `f0` was seen once, on `01`,
an escape.

**C3 decides M2** [hand]. Every edge of the call tree goes at least two cells
right (sub-calls at `q + 2` or `q + k + 2`, nests at `q + 2`), and each call
has at most two children. An infinite call tree has an infinite path, whose
start positions go to infinity; by C3 it has a last nest, and after it the
path is a chain of parse sub-calls on a finite word, which ends. So `F`
terminates everywhere, and with `4x2-tcounters.md` §2 M2 is decided. C3 needs
no growth bound and no lex lemma: it is a safety property, and a cleaner
target than C1.

What an induction for C3 has to carry: the direct nests of `F(x)` start at
non-empty suffixes of `x`, so at most `far(x)`; nests inside sub-calls
`F(z)` are covered by C3 for the suffix `z`; the gap is the nests inside
`F(A(y))`, where `far(A(y)) = far(y) + L(y)`. So the hypothesis has to say
that the grown part of `A(y)` never hosts a nest of `F(A(y))`. By §2's first
rule that holds while the region past `far(y) - 2` has every gap at most 2
and no `000`; gaps of 3 there come from a leaf `F(11y)` on a run `111` at the
far end, or from a token over a run `11` (two defects that met), and in every
observed case the visit escapes soon after.

**C3 is not context-free** [ran]. `m2advc3.py`: let an adversary call `F` at
any start left of `f0 - 1` whose left neighbour is 0, as often as it likes;
from 5 of the 16 tails `T` of 5 cells and 13 of 32 of 6 cells it reaches a
nest past `far(T)` (e.g. `..1.1 -> ..11..1`, then a call at 0). The tails
real runs produce from `f0 - 2` on are few (13 words on every input to 16
cells, 26 on random inputs to 80: `m2glang.py`, `m2glang2.py`), but that set
is not closed under arrivals from an arbitrary left context, at any window
width tried (`m2closure.py`, `W = 2..6`): the tail `1....1` (`f0 - 3` on),
which a leaf on a far `111` makes, nests past `f0` under many contexts, and
real runs escape there instead. So a proof of C3 needs the left context too,
like C1.
