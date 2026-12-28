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
