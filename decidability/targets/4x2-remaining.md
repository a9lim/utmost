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
