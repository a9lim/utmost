import Generated.M4N2Sweep.Split62052217
import Generated.M4N2Sweep.Split62055107
import Generated.M4N2Sweep.Split64942605
import Generated.M4N2Sweep.Split70469050
import Generated.M4N2Sweep.Split254809271
import Generated.M4N2Sweep.Split257557003
import Generated.M4N2Sweep.Split258242825
import Generated.M4N2Sweep.Split263697211
import Generated.M4N2Sweep.Split263736507
import Generated.M4N2Sweep.Split837035570
import Generated.M4N2Sweep.Split837045396
import Generated.M4N2Sweep.Split4108378862
import Generated.M4N2Sweep.Split4120253865
import Generated.M4N2Sweep.Split4125059890
import Generated.M4N2Sweep.Split4125084450
import Generated.M4N2Sweep.Split4125330077
import Generated.M4N2Sweep.Split4125580641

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
