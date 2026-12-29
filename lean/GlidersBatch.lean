import Decidability.M4N2.Gliders.T20

/-!
Root of the Lake target `GlidersBatch`: holes of `(4, 2)` whose transients are a `11` glider
through zero runs (T20, T19 of `decidability/targets/4x2-triage.md`), each a rank over evtc's
closed set with the wall exempt (`utmost rank --exempt 'B:.*[.]1'`) and a proof that every wall
configuration halts or enters the closed set (`decidability/targets/4x2-gliders2.md`). That
proof is open: the modules state the reduction and the machine's passes.
-/

#print axioms Decidability.M4N2.Gliders.T20.machine_decided_of_exempt
