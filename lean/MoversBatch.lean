import Generated.M4N2Movers.Split70621462
import Generated.M4N2Movers.Split673844419
import Generated.M4N2Movers.Split673844470

/-!
Root of the Lake target `MoversBatch`: the three period-2 defect movers of `(4, 2)`
(`decidability/targets/4x2-movers.md`), `---0LB_1RC1LD_1LA0RB_1RC1LC`,
`0LA1LB_1RC1LA_1RD0RB_1LB---` and `0LA1LB_1RC1LA_1RD0RB_1RA---`, each decided by an ordinary
closed set and rank (`Utmost/Rank.lean`) with no exempt set. The side automata remember the last
few tokens of each half-tape (runs of 1s by length class, gaps), the nearest exactly and the older
ones by run parity, so that the rank can see the parity of the runs a carry hands across the head
(`decidability/targets/4x2-movers2.md`). The certificates are
`decidability/data/4x2-movers-certs.txt` and their theorems are listed in
`decidability/data/4x2-movers-proved.tsv`. The modules under `Generated/M4N2Movers/` are not in
the repository; write them with

```bash
utmost rank 4 2 --from <(cut -f1 decidability/data/4x2-movers-certs.txt) \
  --certs decidability/data/4x2-movers-certs.txt \
  --split-out decidability/data/4x2-movers-proved.tsv \
  --lean Generated.M4N2Movers --lean-root lean
```
-/

#print axioms Generated.M4N2Movers.Split70621462.decided
#print axioms Generated.M4N2Movers.Split673844419.decided
#print axioms Generated.M4N2Movers.Split673844470.decided
