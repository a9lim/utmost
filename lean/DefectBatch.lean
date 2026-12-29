import Generated.M4N2Defect.Split65100829
import Generated.M4N2Defect.Split69904924
import Generated.M4N2Defect.Split70404406
import Generated.M4N2Defect.Split70404409
import Generated.M4N2Defect.Split70404688
import Generated.M4N2Defect.Split70405266
import Generated.M4N2Defect.Split70407000
import Generated.M4N2Defect.Split70488498
import Generated.M4N2Defect.Split246094974
import Generated.M4N2Defect.Split257451484
import Generated.M4N2Defect.Split257558713
import Generated.M4N2Defect.Split257558815
import Generated.M4N2Defect.Split262839384
import Generated.M4N2Defect.Split673309548
import Generated.M4N2Defect.Split825687039
import Generated.M4N2Defect.Split4114337134
import Generated.M4N2Defect.Split4119555352
import Generated.M4N2Defect.Split4119721254
import Generated.M4N2Defect.Split4120222331
import Generated.M4N2Defect.Split4120387790

/-!
Root of the Lake target `DefectBatch`: the holes of
`decidability/data/4x2-defect-certs.txt`, each decided by a closed set and a rank
(`Utmost/Rank.lean`), checked in pieces. The side automata were refined by patterns
that know the phase mod 3 of the last zeros on each side (`utmost rank --refine`,
`decidability/targets/4x2-defects.md` section 6), and the ranks found as sweep ranks
(`--sweep`), which the frontier level makes ordinary ranks; `Rank.check` takes them
as it takes any. The modules under `Generated/M4N2Defect/` are not in the repository;
write them with `python3 decidability/docket4x2/dfsweep.py --emit decidability/data/4x2-defect-certs.txt decidability/data/4x2-defect-proved.tsv lean`.
-/
