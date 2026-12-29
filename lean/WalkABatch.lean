import Generated.M4N2WalkA.Split64225596
import Generated.M4N2WalkA.Split69905024
import Generated.M4N2WalkA.Split70404406
import Generated.M4N2WalkA.Split70404409
import Generated.M4N2WalkA.Split70404688
import Generated.M4N2WalkA.Split70405266
import Generated.M4N2WalkA.Split70407000
import Generated.M4N2WalkA.Split70488498
import Generated.M4N2WalkA.Split70644946
import Generated.M4N2WalkA.Split70645014
import Generated.M4N2WalkA.Split4119555352
import Generated.M4N2WalkA.Split4120387790

/-!
Root of the Lake target `WalkABatch`: the holes of
`decidability/data/4x2-walka-certs.txt`, each decided by a closed set and a rank
(`Utmost/Rank.lean`), checked in pieces. The side automata were refined by a pattern
that counts the runs next to the head that a walk over blanks reads, the run mod 6
or 4 and the blocks after it mod 2 (`decidability/targets/4x2-walks.md` section 6).
The modules under `Generated/M4N2WalkA/` are not in the repository; write them with
`python3 decidability/docket4x2/walkpat.py --emit decidability/data/4x2-walka-certs.txt decidability/data/4x2-walka-proved.tsv lean`.
-/
