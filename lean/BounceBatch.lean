import Generated.M4N2Bounce.Split65309042
import Generated.M4N2Bounce.Split70570814
import Generated.M4N2Bounce.Split831614166
import Generated.M4N2Bounce.Split4124912337

/-!
Root of the Lake target `BounceBatch`: the holes of
`decidability/data/4x2-bounce-certs.txt`, each decided by a closed set and a rank
(`Utmost/Rank.lean`), checked in pieces. The side automata read the tape in
alternating stretches (`decidability/docket4x2/bdom.py`,
`decidability/targets/4x2-bounce.md`), and the ranks were found as sweep ranks
(`--sweep`), which the frontier level makes ordinary ranks; `Rank.check` takes them
as it takes any other. The modules under `Generated/M4N2Bounce/` are not in the
repository; write them with `python3 decidability/docket4x2/bdom.py --emit
decidability/data/4x2-bounce-certs.txt decidability/data/4x2-bounce-proved.tsv lean`.
-/
