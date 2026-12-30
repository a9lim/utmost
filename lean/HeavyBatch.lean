import Decidability.M4N2.Heavy.H7
import Decidability.M4N2.Heavy.H63

/-!
Root of the Lake target `HeavyBatch`: holes of `(4, 2)` whose step potential is heavy opposite
their frontier, reduced with `Utmost.HeavyReturn` (`decidability/targets/4x2-steppot.md` §7).
- #7, `---0LB_1LB0LC_1LA0RD_1RD1RC`: the extend lane's frontier claim reduced to excursions that
  come back (`Returns`), and through `Utmost.WallReturn` to one lemma per excursion from any word
  (`Wall`, `decided_of_wall`); both open.
- #63, `1LA1LB_0LC---_1LA0RD_0RC1RC`: decided by its closed set alone, no rank, given `Returns`
  (excursions right of the tape's end come back), which is open; the region lemma behind it is
  in `decidability/targets/4x2-steppot.md` §7.7. No machine here is decided yet.
The modules are in the repository, under `Decidability/M4N2/Heavy/`.
-/

#print axioms Decidability.M4N2.Heavy.H7.walkers
#print axioms Decidability.M4N2.Heavy.H7.frontierSettles_of_returns
#print axioms Decidability.M4N2.Heavy.H7.decided_of_returns
#print axioms Decidability.M4N2.Heavy.H7.decided_of_wall
#print axioms Decidability.M4N2.Heavy.H7.decided_of_wall000
#print axioms Decidability.M4N2.Heavy.H7.validR
#print axioms Decidability.M4N2.Heavy.H7.code_eq
#print axioms Decidability.M4N2.Heavy.H63.walkers
#print axioms Decidability.M4N2.Heavy.H63.decided_of_returns
#print axioms Decidability.M4N2.Heavy.H63.code_eq
