import Generated.M4N2Sweep.Split837035570

/-!
Root of the Lake target `SweepBatch`: the holes of
`decidability/data/4x2-sweep-certs.txt`, each decided by a closed set and a rank
(`Utmost/Rank.lean`), checked in pieces. The ranks were found as sweep ranks (only
turns and steps onto the frontier have to fall) and made ranks by the frontier level
(`rank::frontier_level`, `decidability/targets/4x2-bouncers.md` section 3), so
`Rank.check` takes them as it does any rank. The modules under
`Generated/M4N2Sweep/` are not in the repository; write them with
`python3 decidability/docket4x2/bsweep.py --emit decidability/data/4x2-sweep-certs.txt decidability/data/4x2-sweep-proved.tsv lean`.
-/
