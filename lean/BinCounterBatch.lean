import Decidability.M4N2.Counters.BinCounter

/-!
Root of the Lake target `BinCounterBatch`: holes of `(4, 2)` that run a binary counter.
- `---0LB_1RC1LC_1RD1LA_1LB0RD` (code 70,573,111): a glider walks left over a counter of
  positional binary digits and bounces back, each cycle an increment. A rank with the right
  frontier exempt reduces it to the frontier, and a hand proof that every frontier
  configuration halts or reaches the rank's closed set settles it: an abstract machine on
  tokens with a lexicographic measure (`decidability/targets/4x2-bincounter.md`).
The modules are in the repository, under `Decidability/M4N2/Counters/`; their theorems are
listed in `decidability/data/4x2-bincounter-proved.tsv`.
-/

#print axioms Decidability.M4N2.Counters.BinCounter.decided
