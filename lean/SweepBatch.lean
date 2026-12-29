import Generated.M4N2Sweep.Split57124007
import Generated.M4N2Sweep.Split62052217
import Generated.M4N2Sweep.Split62055107
import Generated.M4N2Sweep.Split64942605
import Generated.M4N2Sweep.Split70468913
import Generated.M4N2Sweep.Split70469049
import Generated.M4N2Sweep.Split70469050
import Generated.M4N2Sweep.Split246052448
import Generated.M4N2Sweep.Split246448487
import Generated.M4N2Sweep.Split254809271
import Generated.M4N2Sweep.Split257557003
import Generated.M4N2Sweep.Split257707330
import Generated.M4N2Sweep.Split258242825
import Generated.M4N2Sweep.Split262901297
import Generated.M4N2Sweep.Split262970685
import Generated.M4N2Sweep.Split263053761
import Generated.M4N2Sweep.Split263616655
import Generated.M4N2Sweep.Split263697211
import Generated.M4N2Sweep.Split263736507
import Generated.M4N2Sweep.Split264060774
import Generated.M4N2Sweep.Split264070600
import Generated.M4N2Sweep.Split264090252
import Generated.M4N2Sweep.Split836541839
import Generated.M4N2Sweep.Split836920263
import Generated.M4N2Sweep.Split836922575
import Generated.M4N2Sweep.Split837033135
import Generated.M4N2Sweep.Split837033143
import Generated.M4N2Sweep.Split837035570
import Generated.M4N2Sweep.Split837045396
import Generated.M4N2Sweep.Split842349615
import Generated.M4N2Sweep.Split842834915
import Generated.M4N2Sweep.Split3757354542
import Generated.M4N2Sweep.Split3856641309
import Generated.M4N2Sweep.Split3955979628
import Generated.M4N2Sweep.Split4107895843
import Generated.M4N2Sweep.Split4108270784
import Generated.M4N2Sweep.Split4108270792
import Generated.M4N2Sweep.Split4108270794
import Generated.M4N2Sweep.Split4108270795
import Generated.M4N2Sweep.Split4108378862
import Generated.M4N2Sweep.Split4113583759
import Generated.M4N2Sweep.Split4113815843
import Generated.M4N2Sweep.Split4120253865
import Generated.M4N2Sweep.Split4125059890
import Generated.M4N2Sweep.Split4125062469
import Generated.M4N2Sweep.Split4125084450
import Generated.M4N2Sweep.Split4125099186
import Generated.M4N2Sweep.Split4125330077
import Generated.M4N2Sweep.Split4125580641

/-!
Root of the Lake target `SweepBatch`: the holes of
`decidability/data/4x2-sweep-certs.txt`, each decided by a closed set and a rank
(`Utmost/Rank.lean`), checked in pieces. The side automata were refined by a window
pattern (`utmost rank --refine`), and the ranks found as sweep ranks (`--sweep`: only
turns and steps onto the frontier have to fall), which the frontier level
(`rank::frontier_level`, `decidability/targets/4x2-bouncers.md` section 3) makes
ordinary ranks, or as ordinary ranks; `Rank.check` takes them all alike. The modules
under `Generated/M4N2Sweep/` are not in the repository; write them with
`python3 decidability/docket4x2/bsweep.py --emit decidability/data/4x2-sweep-certs.txt decidability/data/4x2-sweep-proved.tsv lean`.
-/
