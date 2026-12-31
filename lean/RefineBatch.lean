import Generated.M4N2Refine.Split57776430
import Generated.M4N2Refine.Split59407107
import Generated.M4N2Refine.Split64012919
import Generated.M4N2Refine.Split64474615
import Generated.M4N2Refine.Split64548319
import Generated.M4N2Refine.Split64772871
import Generated.M4N2Refine.Split65142273
import Generated.M4N2Refine.Split65142783
import Generated.M4N2Refine.Split68798661
import Generated.M4N2Refine.Split70488415
import Generated.M4N2Refine.Split70803133
import Generated.M4N2Refine.Split254419550
import Generated.M4N2Refine.Split262839095
import Generated.M4N2Refine.Split262931575
import Generated.M4N2Refine.Split263569465
import Generated.M4N2Refine.Split263569601
import Generated.M4N2Refine.Split263903685
import Generated.M4N2Refine.Split480613511
import Generated.M4N2Refine.Split565842807
import Generated.M4N2Refine.Split571259261
import Generated.M4N2Refine.Split836838869
import Generated.M4N2Refine.Split836876177
import Generated.M4N2Refine.Split842824953
import Generated.M4N2Refine.Split842825089
import Generated.M4N2Refine.Split4113536567
import Generated.M4N2Refine.Split4113536575
import Generated.M4N2Refine.Split4113536867
import Generated.M4N2Refine.Split4113583755
import Generated.M4N2Refine.Split4113583760
import Generated.M4N2Refine.Split4113583770
import Generated.M4N2Refine.Split4113583771
import Generated.M4N2Refine.Split4114371639
import Generated.M4N2Refine.Split4119752466
import Generated.M4N2Refine.Split4119880639
import Generated.M4N2Refine.Split4120207417
import Generated.M4N2Refine.Split4120207553
import Generated.M4N2Refine.Split4122499651

/-!
Root of the Lake target `RefineBatch`: the holes of
`decidability/data/4x2-refine-certs.txt`, each decided by a closed set and a rank
(`Utmost/Rank.lean`), checked in pieces. `decidability/data/4x2-refine-pass.tsv`
says where each certificate came from: side automata refined by a pattern, a
closed set generalized from runs (`ctl.py`), or the rank search of e20d855.
The modules under `Generated/M4N2Refine/` are not in the repository; write them with
`python3 decidability/docket4x2/refine.py --emit decidability/data/4x2-refine-certs.txt decidability/data/4x2-refine-proved.tsv lean`.
-/
