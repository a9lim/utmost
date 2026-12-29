import Decidability.M4N2.Halters.H1
import Decidability.M4N2.Halters.H3
import Decidability.M4N2.Halters.H4

/-!
Root of the Lake target `HaltersBatch`: holes of `(4, 2)` on which every run halts. H3 is decided
by a rank with a few configurations at the frontier of the tape exempt, and a proof that those
configurations halt (`Utmost/Exempt.lean`; `decidability/targets/4x2-halters.md`); H1 and H4 by
hand proofs that they halt from every configuration (`decidability/targets/4x2-h1.md`,
`decidability/targets/4x2-h4.md`). The modules are in the repository, under
`Decidability/M4N2/Halters/`; their theorems are listed in
`decidability/data/4x2-halters-proved.tsv`.
-/

#print axioms Decidability.M4N2.Halters.H1.decided
#print axioms Decidability.M4N2.Halters.H3.decided
#print axioms Decidability.M4N2.Halters.H4.decided
