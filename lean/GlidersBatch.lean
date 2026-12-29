import Decidability.M4N2.Gliders.T20
import Decidability.M4N2.Gliders.T19

/-!
Root of the Lake target `GlidersBatch`: holes of `(4, 2)` whose transients are a `11` glider
through zero runs (T20 and T19 of `decidability/targets/4x2-triage.md`). Each is a rank over
evtc's closed set with the wall exempt, and the exempt classes are reduced, through the
machine's macro steps, to a statement about lists of bits: that a macro run from the wall ends
(T20's `MacroE0` and `MacroE1`, T19's `MacroE`). Those statements are open
(`decidability/targets/4x2-gliders2.md`), so `decided_of` takes them as hypotheses.
-/

#print axioms Decidability.M4N2.Gliders.T20.decided_of
#print axioms Decidability.M4N2.Gliders.T19.decided_of
