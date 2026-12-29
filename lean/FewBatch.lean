import Decidability.M4N2.Few.F9
import Decidability.M4N2.Few.F4

/-!
Root of the Lake target `FewBatch`: holes of `(4, 2)` from the few-visit lane
(`decidability/targets/4x2-few.md`), whose frontier the rank search leaves exempt and whose
exempt configurations are shown by hand to halt or enter the closed set. `F9` does it with a
potential that falls at every step, `F4` with a count that falls at every visit (the 1s on
alternate cells left of the frontier). The modules are in the repository, under
`Decidability/M4N2/Few/`; their theorems are listed in `decidability/data/4x2-few-proved.tsv`.
-/

#print axioms Decidability.M4N2.Few.F9.decided
#print axioms Decidability.M4N2.Few.F4.decided
