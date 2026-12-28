# The 2,016: machines neither the trail nor the walk takes

Started 2026-12-27 (overnight lane on visits whose termination is unknown).
The list is [`4x2-core-remaining.tsv`](../data/4x2-core-remaining.tsv): each
machine with each side's trail table and the reason the walk
([`4x2-walk.md`](4x2-walk.md), [`walkabs.py`](../docket4x2/walkabs.py)) fails
there. Marks: **[ran]**, **[hand]**, **[lean]**, **[open]**.

## Buckets [ran]

Failure on the better side (order: A, W, cycle, does not end, tails):

| better side fails at | machines |
|---|---|
| a visit cell process with a cycle | 628 |
| a visit on a tail that does not end in 5,000 steps | 512 |
| more than 64 tails | 442 |
| only A | 387 (another lane) |
| a walk cell process with a cycle | 47 |

## Log

### 1. The cycle bucket is mostly an artefact of the coarse rank [ran]

`walkabs.py`'s acyclicity check lets a sub-visit come back in *any*
right-entered state. Read through the table instead: the cell process is a
graph on (state, symbol, K-prefix of the word below), and from `(q, x, p)`,
`q` moving left from `x` writing `w` into `q2`, an edge goes to `(r, w, p')`
for each outcome `(r, p')` the least-fixpoint table holds for the key
`(q2, p)`. That table holds every way a real visit comes back (a visit that
comes back has a finite derivation, so its outcome is in the least fixpoint;
partial correctness, no termination needed). A real cell process maps to a
path in this graph, so with no cycle among the nodes reachable from
full-length prefixes, every cell process is finite and V and W go through as
before (length induction, tails as base case). Prototype
[`walkref.py`](../docket4x2/walkref.py); sweep
[`4x2-walkref-sweep.tsv`](../data/4x2-walkref-sweep.tsv) (K = 7, then 11
where A fails; 380 s for both sides of all 2,016).

| | machines |
|---|---|
| pass (179 left K=7, 132 right K=7, 12 left K=11, 27 right K=11) | **350**, all from the cycle bucket |
| fail A now (were cycle or W) | 649 (387 before) |
| does not end (unchanged) | 512 |
| more than 64 tails (unchanged) | 442 |
| visit cell graph still has a cycle | 32 |
| walk cell graph still has a cycle | 31 |

So of the 628 + 47 with a cycle, 350 pass outright and 262 more reach A,
the other lane's bucket. The Lean change is the rank: keyed by
`(q, x, p)` with `p` a full K-prefix, falling along table edges, in place of
a rank on `(q, x)` falling along every right-entered return state.

#### In Lean [lean]

Done 2026-12-27. The rank is gone from `Walk.Cert`. `Walk.procOK` asks
that `refs M c (m * n + 1) q x []` hold for every state and symbol: the
cell process from the empty prefix, read through the table, ends within
the fuel. `cell_lands` is now by induction on that fuel, carrying a prefix
`p0` of the word below at which `refs` succeeds; after a sub-visit the
table gives the outcome's prefix, and `refs` goes on from there with one
unit less. The empty prefix suffices for all 350: deeper prefixes (a trie
per state and symbol) were tried in Python and never needed, and the
deepest cell process has five sub-visits (fuel 9). `walkcert.py` emits the
keys the cell processes look up from the empty prefix alongside the walk's.
Decider and theorem still rest on `propext` and `Quot.sound`.

- `lake build WalkBatch` with both pass lists
  ([`4x2-walk-pass.tsv`](../data/4x2-walk-pass.tsv) and
  [`4x2-walkref-pass.tsv`](../data/4x2-walkref-pass.tsv)): **all 1,319**
  pass the kernel, 27 parts, 59 s wall, 11.3 CPU-minutes on an M5 Max (the
  350 alone: 36 s, 4.3 CPU-minutes).
- `Decidability.WalkSamples` (default build, 3.9 s) gains `m5` and `m6`,
  two of the 350 (`m6` mirrored, K = 11, the five-deep cell process). On
  every tape of up to 6 cells from every state, 2,572 configurations, the
  deciders of `m0`, `m5`, `m6` agree with 3,000 steps of plain simulation.

### 2. Translated cyclers as escapes, on top of 1 [ran] [lean]

A visit on a tail that reaches a fresh blank in a state with 8 cells behind
it, and later another fresh blank in the same state with the same 8 cells
behind, the head never more than 8 cells behind the first in between, runs
deeper for ever. With these as escapes in the tail set (`walkref.py`,
`tc_tail_set`; `--sweep FILE 7 11 --tc`), over the 1,666 that 1 leaves:

| | machines |
|---|---|
| pass | **116** (100 at K = 7, 16 at K = 11) |
| windows of 16, or 20,000 steps in place of 5,000 | nothing more |

Sweep [`4x2-walktc-sweep.tsv`](../data/4x2-walktc-sweep.tsv) (67 s). Before
1, the same widening took the walk from 969 to 1,100 but only 33 beyond the
trail; on top of 1 it adds 116, none of which the trail takes.

In Lean (2026-12-27): `Walk.Cert.tcs` lists cyclers as (state, the cells
right of the head nearest first, steps of one round). `escB` is now
`esc0B` (the old escape) or `tcB` (on a blank, blanks on the left, a
cycler's cells on the right, at least as many cells there as the pattern).
`tcOK` runs each cycler with `tsim` (fails on a halt or a step past the
pattern) and asks that it arrive at a `tcB` configuration after at least
one step; `tc_not_halts` is the induction on the halting time, and
`tsim_spec`/`tcB_ext` carry the simulation to any tape with more cells on
the right. `escOK` includes `tcOK`, so nothing downstream changed. The 116
are rows of [`4x2-walkref-pass.tsv`](../data/4x2-walkref-pass.tsv) with a
fifth column `8` (the window); `walkcert.py` emits `tcs` for them and counts
the tail simulation's fuel with the cyclers as `bsim` sees them.

- `lake build WalkBatch` on the 466 rows of the lane's list (350 + 116):
  all pass, 43 s wall, 6 CPU-minutes. With the 969 of the first list as
  well: all **1,435** pass, 82 s wall, 13.8 CPU-minutes; the default
  `lake build` passes.
- `WalkSamples` gains `m7` (four cyclers of 14 steps, window 8). Its
  decider agrees with plain simulation on the 2,572 configurations; with
  each cycler's round one step short, or with `tcs` empty, `Walk.check`
  is false.

### 3. The trail with growth (`trailgrow.py`) on the 2,016 [ran]

Not this lane's family, measured for the overlap: `trailgrow.py`
([`4x2-trail.md`](4x2-trail.md) section 4) passes 248 of the 2,016; 69 of
those pass 1 and 7 pass 2, so it adds **172** beyond them. Union of 1, 2
and the growth trail: 638 of the 2,016. Growth is not in Lean.

### 4. The >64-tails bucket: what the tails look like [ran] [hand]

After 1 and 2, 1,550 of the 2,016 remain: A fails on the better side
(850; the A lane's 387 plus 463 that 1 and 2 brought to A), more than 64
tails (563), a tail visit that does not end (62), a visit cell graph with a
cycle (43), a walk cell graph with a cycle (32). List with each side's
status: [`4x2-remaining-after-walkref.tsv`](../data/4x2-remaining-after-walkref.tsv).

Tail sets explored to 400 words, on 12 machines of the 563 at random: about
half grow linearly (one or two tails of each length: `1^n`, or a periodic
word plus one cell, the counter at the far end of the brief), the other
half exponentially (every word of each length up to 8 or 9, so `R` is
everything and the length induction's base case is all visits). Hand looks:

- `---0LB_1RC0LC_1RD1LA_1LC1RB` (left): tails are exactly `1^n`; the visit
  on `1^n` runs to the end, writes a 1 and comes back; every cell process
  makes one sub-visit. Termination is plain induction on the length of the
  whole word, which the tail decomposition cannot see.
- `0LB1LC_1LD0RB_1RB1RC_1LA---` (left): tails are all words. `C` on a blank
  writes 1 and comes back, so any visit reaching the end grows the word by
  one; `(A, 0)` makes a `B` sub-visit and then a `D` sub-visit on what it
  left. Cell processes have at most two sub-visits.

Of the 62 whose tail visit does not end even with cyclers, the stuck visits
are counters: on `1^n` for n around 25 to 140 (the tail set's own `1^n`
chain), coming back to within a few cells of the top for 5,000 steps.
Slower than 5,000 steps, not translated cyclers.

### 5. Induction on the extent of the whole word (`gtli.py`) [ran]

[`gtli.py`](../docket4x2/gtli.py) drops the tails: V' is an induction on
the extent of the word (one past its last nonblank), with the blank word as
the base case (its visits simulated, cyclers as escapes). Abstract words
are a K-prefix plus an end, `$` (blank after it) or `+` (a nonblank
somewhere after it); every outcome carries a bound on how much the visit
grew the word (exact for exact words, otherwise the sum of its sub-visits'
bounds, capped at 4 = any). A sub-visit after growth `g` is on a word of
extent at most `n - 1 + g`. The call graph on visit keys (state, word at
full precision), each sub-visit an edge weighted `g - 1`, must have every
cycle weigh less than 0; then a potential `h` exists and induction on
(extent + h(key), then an order on ties) ends every visit. With `g` at most
1 this is "after growth, sub-visits go down an order on keys"; weights let
growth 2 or more through when the cycle descends elsewhere. Earlier
variants on the same 625 (the 563 and the 62), K = 7: no sub-visit after
growth at all, 0 of the examples; growth 1 with an order on states, 39;
on keys, 81.

| the 625 V-fail machines, K = 7, better side | machines |
|---|---|
| pass | **127** |
| A fails | 334 |
| a call cycle without net descent | 129 |
| walk cell graph has a cycle | 35 |

Sweep [`4x2-gtli-sweep.tsv`](../data/4x2-gtli-sweep.tsv), 100 s. Both hand
examples above fail it: on words with an unknown end the growth bounds
compound through the least fixpoint to "any" (a visit on `+` words may meet
another growing visit below), although on the words that occur (`1^n`) each
visit grows by exactly one. Not in Lean.

At K = 9, on 87 of the machines that fail A or the call cycle at K = 7:
nothing more (stopped there; K = 9 runs about 4 s a side).

Overlaps over the 2,016 [ran]: 1 and 2 (in Lean) 466; `gtli.py` 127, of
which 24 the growth trail also takes; the growth trail 248. Union of all
four: **741**. `gtli.py` adds 103 beyond the rest, the growth trail 148.

#### What a Lean `gtli` would need [hand] [open]

Not started. Downstream of V, `Walk.lean` uses `Lands` only as escape,
halt, or "comes back in `r` with a word the table covers" (`settles_of_lands`,
`walk_blank`, `arrive`); `glider_runs` uses the length clause once, to see
that the come-back took a step, which a longer word shows as well. So W and
A carry over once `Lands` drops `w.length = k` and `inR u`. New: words with
an end (`$`/`+`) in the table keys or in a second table used only for
termination; growth bounds in outcomes with their partial correctness
(exact for exact words, a sum otherwise); `extent` lemmas
(`extent (x :: L)` against `extent L`); and the induction on the natural
measure `(extent L + h κ) * R + rank κ` with `κ` the full-precision key of
the visit, `h` and `rank` from the certificate, the kernel checking each
call edge `κ →g κ'` for `h κ' + g < h κ + 1`, or equality with
`rank κ' < rank κ`. A guess at the size: 500 to 700 lines beside
`Walk.lean`. For 127 machines.

### 6. The cycles that remain [hand]

43 machines still have a cycle in the visit cell graph, 32 in the walk
cell graph, at K = 7 and 11. Two looked at: `---0LB_0RB0LC_1RD0LA_1RC1LD`
mirrored has `(B, 0)` writing 0 and visiting below in `B`, which can come
back in `B` (through `A` on 1) to the same cell, still 0: the cell process
repeats while the word below changes, a counter inside a visit, ending (if
it does) when the word below runs out. `---0LB_0LC0LC_0RD1LA_1RD0LA`
mirrored cycles through `(C, 0)` with prefixes `0000000`, `0010010`,
`0000010`, `0010000`. No K sees these end; they want a rank on the word
below that falls with each sub-visit (a weighted automaton, as `Rank`
uses for whole configurations), or are visits that really never end.
