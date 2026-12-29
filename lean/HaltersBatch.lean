import Decidability.M4N2.Halters.H1
import Decidability.M4N2.Halters.H2
import Decidability.M4N2.Halters.H3
import Decidability.M4N2.Halters.H4
import Decidability.M4N2.Halters.H6

/-!
Root of the Lake target `HaltersBatch`: holes of `(4, 2)` on which every run halts.
- H1 and H4: hand proofs that they halt from every configuration
  (`decidability/targets/4x2-h1.md`, `decidability/targets/4x2-h4.md`).
- H2, the docket's `CounterC`: `Docket/CounterC.lean`'s reduction to its frontier, and a proof
  that the frontier halts, by a wall phase and a falling potential
  (`decidability/targets/4x2-h2.md`).
- H3: a rank with a few configurations at the frontier of the tape exempt, and a proof that those
  configurations halt (`Utmost/Exempt.lean`; `decidability/targets/4x2-halters.md`).
- H6: a rank with the visits of `D` to the right end exempt, and a proof that those halt: the
  runs between the token and the next long run are a nested counter whose turns are recursive
  calls, and a measure on its blocks falls at every call (`decidability/targets/4x2-h6.md`).
The modules are in the repository, under `Decidability/M4N2/Halters/`; their theorems are listed
in `decidability/data/4x2-halters-proved.tsv`.
-/

#print axioms Decidability.M4N2.Halters.H1.decided
#print axioms Decidability.M4N2.Halters.H2.decided
#print axioms Decidability.M4N2.Halters.H3.decided
#print axioms Decidability.M4N2.Halters.H4.decided
#print axioms Decidability.M4N2.Halters.H6.decided
