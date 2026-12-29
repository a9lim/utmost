# (4, 2): where the walk loses precision, and tails that aren't simple (2026-12-28)

One of four (4, 2) lanes started together (bouncers, counters, N's
non-bouncers, this one). The slice:

1. the A and AT sides of `../data/4x2-mac-growth.tsv` whose walks are
   bounded or linear but lose precision where a visit goes below the prefix
   (`4x2-macro.md` sections 7 and 8, `4x2-walk-precision.md`); the 12 with
   superlinear walks are the counter lane's;
2. T/AT category a of `../data/4x2-toprun-open.tsv`: visits that push a word
   of unbounded length ahead of them, so V is false as the walk family
   states it (`4x2-toprun.md` sections 6 and 10);
3. T/AT category c: no regular tail language found.

Against `../data/4x2-holes-left.tsv` (210 holes, 2026-12-28) the slice is 89
A/AT sides of `4x2-mac-growth.tsv` whose machine is still a hole, 3 of
category a (`1LB---_0RC0LD_1RB0LA_0LB0LC` was taken meanwhile by its other
side, `4x2-mac-proved.tsv`) and 16 of category c.

Scratch: the session scratchpad `lane-precision2/` on the Mac, and
`jobe:~/scratch/precision/` (a clone of this branch).

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

Result (section 8): 17 holes kernel-checked through a new module,
`lean/Utmost/ExtentEsc.lean` (keys of the table without outcomes exempt from
the measure of visits), batch `ExtentEscBatch`, theorems
`../data/4x2-escape-proved.tsv`.

## Collatz watch

Nothing Collatz-like. The 16 category-c sides and the 3 of category a were
surveyed by their visits on sampled tails (section 3): at most four
sub-visits per cell over 600 tails, six c sides with nested repeats, and
the one round map looked at closely, `0LB---_1LC0RD_0LD1LA_0RB1RB` R on
`1^n`, is linear by `n mod 8` with no branch that expands against one that
contracts (return state by `n mod 4`, time about `n^2.3`, output about
`2.6 n` cells). No residue-class map `n -> (a_r n + b_r)/d` with mixed
expansion turned up on any side of the lane.

## Log

### 1. The tail language on A sides is the blank word [ran]

The first idea named for part 1 was tailcert.py's tail language as the
extent classes. On A sides it has nothing to give: V already passes there
with a finite tail set, and on the three sides tried
(`---0LB_0LC1LC_1RD0LA_1RC0RD` R, `---0LB_1LC1LB_1LA0RD_1RD1RC` L,
`0LB---_1LC0RD_1LB0LA_1LC1RB` L) the sampled tails are the blank word alone,
so `tail_dfa` finds no language (stable length 0). What A loses precision on
is the left words of the walk over blanks, which are arbitrary words (any
finite tape), not tails. Not swept further. (jobe was paused at a9's request
at 20:15; my NOW.md line is removed, nothing of mine ran there.)

### 2. Category a by hand: the endless visits are translated cyclers with growing windows [ran, hand]

`vt.py` (scratch) simulates a visit with a stack of open sub-visits and stops
at a nested repeat: a sub-visit from `(q, W)` inside an open visit from
`(q, W)`, `W` the whole word below. By determinism that visit never comes
back and never halts (if it came back after `t` steps, so would the inner
one, which started at least a step later and has to come back first).

On `---0LB_1LC1LB_1LA0RD_1RD1RC` R (mirrored so visits go left) the pushed
words are `1101 (10111)^k`, lengths 4, 9, 14, 19: from `D` on such a word
(blanks below) the head runs to the bottom, bounces part way up and comes
back down, leaving the same word one cell deeper. For each k a translated
cycler; across k, no bounded window. The tail language is nearly every
word (no `00` on this side), so these words are tails.

The A side of the same machine (L, walks over blanks that end take no step
at all) is a recursive function one can write down:
`V(C,1u) = (D,0u)`, `V(C,0u) = Fl(V(A,u))`, `V(B,1u) = Fl(V(B,u))`,
`V(B,0u) = Fl(V(C,u))`, `V(A,0u) = H`, `V(A,1u)` by `V(B,u)` then possibly
`V(A,u')`, with `Fl(D,w) = (C,1w)`, `Fl(C,w) = (D,0w)`, and every visit
that reaches the blanks halts. The walk iterates `L -> 1 :: L'` while
`V(A,L)` comes back in `D`. Its visit types (the coarsest bisimulation of
visit behaviours on words of up to N cells, `bisim.py`) number 8, 10, 14,
20, 26, 37, 55, 82, 128, 201, 320 for N = 4..14, growing by about half a
cell: not finite-state, so no exact classes exist for the A side.

### 3. Collatz watch on category c: at most four sub-visits a cell [ran]

`csurvey.py` (scratch): the first 600 tails (breadth first, nested repeats
as escapes) of the 16 open category-c sides and the 3 of category a, every
visit evaluated recursively, counting the sub-visits each cell makes. On
every side a cell makes at most 2 sub-visits (most sides), 3 or 4 (four
sides). A round map needs a cell (or a walk) that iterates a visit an
unbounded number of times; inside the visits on these tails there is no
such iteration, only a recursion of bounded fan-out through the word. The
iteration these sides have is the walk's, which passes W and A with the
tails free. Also: 6 of the 16 category-c sides have visits on tails that
end in a nested repeat (26 to 124 of the visits on 600 tails), so nested
repeats are not peculiar to category a.

The visits on `1^n` of `0LB---_1LC0RD_0LD1LA_0RB1RB` R (the spreading side
the T lane named): `B` on `1^n` comes back in `D, B, B, D` by `n mod 4`,
the time grows about as `n^2.3` (38,384 steps at n = 100), the word left is
about `2.6 n` cells, and from n = 32 on it reads `0`, a top run of 2, 4, 5
or 7, then `(0 1^4)^a`, sometimes `0 1^7`, `(0 1^3)^b`, `0 1^2`, with a and b
linear in n by `n mod 8` (below 32 the shapes are irregular). A spreading
transduction, linear by residue; not Collatz-like.

Collatz watch: nothing Collatz-like on the 19 sides surveyed.

### 4. Keys with no outcomes are escapes the decider can see [ran, hand]

The table of the extent family is a least fixpoint over the abstract cell
process, and it covers every visit that comes back or halts, by induction
on that visit's length (its sub-visits are shorter and come back first).
That needs no measure. So a key whose outcome set is empty describes only
words on which the visit never comes back and never halts, and a decider
that computes the key of each sub-visit as it starts (the first K cells and
the class of the rest, read by the DFA from the far end) can stop there.
The nested repeats are a special case. For V' it means that a call edge
into an empty full key needs no measure: the decider stops at it.

Prototype `escx.py` (scratch): extcert's `potential` with those edges left
out (every full refinement of the sub-visit's word whose key, looked up and
closed, has no outcomes). On the 3 category-a sides with the T lane's tail
DFA: `---0LB_1LC1LB_1LA0RD_1RD1RC` R **passes** at K = 5, sim 5 (one empty
key, `D:11011|class 4`) and K = 7 (six), where plain Extent fails with a
call cycle without net descent. Simulation agrees: from those keys, none of
1,410 described words (up to 15 cells past the prefix) has a visit that
comes back or halts. `---0LB_1LC0LC_1LA0RD_1RD1RC` R still has a call cycle
at K = 5, 7, 9 with no empty key; `0LA0LB_1LA0RC_1RD---_1RB0RB` R has no
tail DFA.

### 5. The empty-key sweeps [ran]

`sweepx.py` (jobe, 6 processes at nice 12, about 35 minutes on a machine
loaded to 30 to 60): the 56 open T/AT sides of `4x2-toprun-open.tsv`, each
with the tail DFA at (K, sim) = (5, 5), (7, 7), (5, 3), (9, 9), (9, 5), then
extcert's candidates at K = 3 to 7, 20 s a try, 150 s a side, no weights:
**1 pass**, `---0LB_1LC1LB_1LA0RD_1RD1RC` R (section 4). The rest fail as
before, mostly "a sub-visit after unbounded growth": the exemption only
removes call cycles through keys whose visits never come back.

`---0LB_1LC0LC_1LA0RD_1RD1RC` R (category a) pushes `001 (10111)^k`; with
the tail DFA times a 9-class DFA for the suffixes of that language (`prod.py`)
empty keys appear (5 to 197) but a call cycle remains, a self-loop on
`D:001|5` after growth 1: the visits from `D` on `001 Y` come back in `A` or
`C`, halt, escape or repeat, by more of `Y` than the classes see.

On the N group, where the empty keys were not expected to matter: of the 27
N sides whose last extent verdict was a call cycle (`4x2-extent-search.tsv`),
**V' now passes on 20**, and A fails on them (a cycle outside the glider).
With the ranked walk (weights 0s, 1s, extent, 1s + 2 * 0s, K = 3, 5, extcert's
candidates; `wtry.py`), **`---1LB_0RC0RB_1LC0LD_1RB0LA` L passes**: K = 3, a
14-class learnt DFA, every class a tail, the 0s as weight, 15 empty keys.
On the others A still fails (a ranked cycle that does not lose weight, an
unbounded step), and on three V' fails (a visit on a tail leaves a word that
is not one).

Simulation check of both passes: every word described by an empty key (563
and 233 words, up to 12 and 14 cells past the prefix) has a visit that does
not come back: a nested repeat (295, 18) or an escape over blanks (268, 215).
None comes back or halts.

A wider sweep (`sweep2.py`, weights and `vw` as well, all 276 sides of the T
and N lists, 4 processes, 40 s a side) runs on jobe.

### 6. `Utmost.ExtentEsc` in Lean [done]

`lean/Utmost/ExtentEsc.lean` (978 lines, imports `Utmost.Extent` only, no
core file touched) is the extent family with a list `E` of keys of the table
that have no outcomes. What changes against `Extent`:

- `escE`: an escape of `Walk`, or the start of a visit on a word whose full
  key is listed (`emptyB`: state `q`, head and left word `x :: L` with
  `full K (x :: L)` in `E`). The decider stops there too (`stopE`).
- `trefs` lets a sub-visit through when the full key of its word is listed
  (`edgeOK ... f || inE ... f` inside `refine`); `emptyOK` asks that every
  listed key is in the table, nonblank, with an empty outcome tree.
- `LandsC` asks for at least one step before an escape as well as before a
  come-back (`EscC`). `cell_gen` gives that for free: every escape it passes
  on comes from a sub-visit, after the step left.
- `empty_runs`: nothing at a listed key halts, by strong induction on the
  halting time. `cellAt` and `coverC` (the `LandsC` form of `cover`) say the
  visit there escapes after at least one step, or halts or comes back as the
  key's outcomes say, and there are none.

Everything else is `Extent`'s proofs with `E` threaded through; it builds in
about a second and `#print axioms ExtentEsc.decided` is `propext`,
`Quot.sound`. The emitter is `decidability/docket4x2/esccert.py` (the
prototype's `EM`, now running the analysis again until the table stops
growing, since the keys V' looks up join the table after the fuel and the
closure check were computed), the rows are `decidability/data/4x2-escape-pass.tsv`,
the theorems `4x2-escape-proved.tsv`, the target `ExtentEscBatch`
(`lake build ExtentEscBatch`: 17 s on the Mac for three sides).

First three holes, all kernel-checked, `propext` and `Quot.sound` only:

- `---0LB_1LC1LB_1LA0RD_1RD1RC` R (AT, category a): tail DFA, K = 3,
  sim 3, one listed key `D:110|1` (mirrored).
- `---1LB_0RC0RB_1LC0LD_1RB0LA` L (N): extcert's 14-class candidate, every
  class a tail, the 0s as weight, K = 3, 15 listed keys.
- `---0LB_1RC0LD_1LB0RB_1RB0LA` L (N): an 12-class candidate, the 0s as
  weight, K = 3, no listed key at all; plain `Extent` takes it, at a
  configuration (K = 3 with weights) that earlier searches did not try.

The wide sweep (`sweep2.py` on jobe) also passes, with no listed key, on
`---1LB_0LA1LC_1RC1RD_1LA0RC` R (tail DFA, K = 3, sim 3) and
`---1LB_1LC0LC_0RD1LB_0RA1RD` L (tail DFA, K = 3, 1s, vw): `tailcert`'s
configurations start at K = 5, and K = 3 is what these need.

### 7. The A sides: the walk, not the visits [probe]

`esccert.py --search` on the 89 open A/AT sides of `4x2-mac-growth.tsv`
(jobe, 4 processes, 40 s a side, extcert's candidates at K = 3, 5, weights
none, 0s, 1s, with and without `vw`): **no pass**. 87 fail in A, the walk
over blanks: a cycle outside the glider without weights, a ranked cycle
that loses no weight or an unbounded step with them. V' passes on nearly all
of them; the listed keys do not help, since the walk's trouble is its own
precision, not a visit that never comes back.

`---0LB_1LC0LC_1LA0RD_1RD1RC` L (walks of at most 1 round in the growth
table) at K = 5, `$`/`+` classes: 37 walk nodes, 29 in the glider, and the
cycle outside it is a self-loop `C:10101|+ -> C:10101|+`. Concretely, of
the rounds from C over blanks on `10101 u` (u up to 11 cells) 2771 halt, 1255
go to `D:01101...` (which glides: D writes 1s and runs right), 64 come back
to `C:10101...`, 5 to `D:01011...`. The C to C rounds are a zigzag on top
that rewrites `10101 0 10111` as `10101 10111` (one cell shorter), but the
extent also grows by 1 on most of them (121 of 132 at u up to 12 cells:
`101010101111 -> 1010110111001`), so neither the extent, the 0s nor the 1s
fall: weights `ext`, `zeros`, `ones`, `(1, 2)`, `(2, 1)` at K = 3, 5, 7 all
fail. What bounds these walks is structural (the pattern under the zigzag),
and the A abstraction would need either classes that see it or a measure
read from the top of the word rather than past the prefix. Not tried
further.

### 8. All 420 sides of the 210 holes, and the batch [done]

`sweep2.py` (the T and N lists, 276 sides; the prototype of `esccert.py
--search`, the same tries without the second analysis) and `esccert.py
--search` (the 89 A sides, then the 55 sides of the holes on neither list) on jobe, each
side with the tail DFA (sim = K) and extcert's candidates, K = 3, 5,
weights none / 0s / 1s, with and without `vw`, 15 s a try, 40 s a side:
passes on **17 machines** (A 10, N 6, AT 1), one side each in
`decidability/data/4x2-escape-pass.tsv`:

- 10 A machines on the side that is *not* their A side: the visits of that
  side, which the earlier families failed on, pass once keys without
  outcomes are let through (6 or 8 listed keys each, K = 3, a learnt
  candidate DFA), and the walk over blanks passes there as well. The A
  sides of the same machines still fail in A.
- 6 N machines, 4 of them with no listed key at all, at K = 3 with the tail
  DFA (`tailcert` starts at K = 5) or K = 3, 5 with weights on a candidate.
- the AT machine `---0LB_1LC1LB_1LA0RD_1RD1RC` (section 4).

All 17 kernel-checked: `lake build ExtentEscBatch` (three parts, 32 s wall on
the Mac, 67 CPU-s), every `_decided` theorem on `propext` and `Quot.sound`;
the theorems are `decidability/data/4x2-escape-proved.tsv`. The first of them
is also `Decidability/ExtentEscSamples.lean`, in the default build.

What is left of the 210, by group and the most common verdict of the last
tries on each side (a side counts once): 193 machines, N 104, AT 44, A 34,
T 11. A in the walk (ranked or not): 157 sides; a sub-visit after unbounded
growth: 86; a visit on a tail that leaves a word that is not one: 55; a
cycle in the visit cell graph: 74; timeouts and budget: 13; a call cycle
without descent that the exemption does not lift: 1. Category a has one
side left (`---0LB_1LC0LC_1LA0RD_1RD1RC` R, section 5); the `(10111)^k`
pushing of its sibling `---0LB_1LC1LB_1LA0RD_1RD1RC` is what the exemption
handles.
