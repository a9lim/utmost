import Generated.M4N2Frontier.Split65087294

/-!
Root of the Lake target `FrontierBatch`: holes of `(4, 2)` whose only obstacle to a rank was
the steps that lengthen the tape (`decidability/targets/4x2-frontier.md`), each decided by an
ordinary closed set and rank (`Utmost/Rank.lean`) in which one level is the counter the machine
runs, read off its tape by side automata that parse the digits; checked in pieces. The
certificates are `decidability/data/4x2-frontier-certs.txt` and their theorems are listed in
`decidability/data/4x2-frontier-proved.tsv`. The modules under `Generated/M4N2Frontier/` are not
in the repository; write them with

```bash
utmost rank 4 2 --certs decidability/data/4x2-frontier-certs.txt \
  --split-out decidability/data/4x2-frontier-proved.tsv \
  --lean Generated.M4N2Frontier --lean-root lean
```
-/
