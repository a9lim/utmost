import Decidability.M4N2.Seas.S1
import Decidability.M4N2.Seas.S2
import Decidability.M4N2.Seas.S4

/-!
Root of the Lake target `SeasBatch`: holes of `(4, 2)` whose non-halting runs include a bouncer
that moves a mark or a cluster through a sea of one symbol, a cell a bounce
(`decidability/targets/4x2-seas.md`, `4x2-seas2.md`). Each is decided by a closed set, a rank
with the frontier of the tape exempt (`Utmost/Exempt.lean`), and a hand proof that every exempt
configuration halts or enters the closed set: a map from one frontier visit to the next and an
induction on a length the map brings down. The modules are in the repository, under
`Decidability/M4N2/Seas/`; their theorems are listed in `decidability/data/4x2-seas-proved.tsv`.
`S2` is a reduction, not yet a proof: its hole's theorem `decided_of_rightHalf` takes the open
claim `RightHalf` (the right end of the tape) as a hypothesis, and it isn't in the TSV.
-/

#print axioms Decidability.M4N2.Seas.S1.decided
#print axioms Decidability.M4N2.Seas.S4.decided
#print axioms Decidability.M4N2.Seas.S2.decided_of_rightHalf
