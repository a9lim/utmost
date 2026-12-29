import Decidability.M4N2.Seas.S1
import Decidability.M4N2.Seas.S2
import Decidability.M4N2.Seas.S3
import Decidability.M4N2.Seas.S4

/-!
Root of the Lake target `SeasBatch`: holes of `(4, 2)` whose non-halting runs include a bouncer
that moves a mark or a cluster through a sea of one symbol, a cell a bounce
(`decidability/targets/4x2-seas.md`, `4x2-seas2.md`, `4x2-seas3.md`). Each is decided by a
closed set, a rank with the frontier of the tape exempt (`Utmost/Exempt.lean`), and a hand proof
that every exempt configuration halts or enters the closed set: a map from one frontier visit
to the next and an induction on a measure the map brings down (a length, or for `S2` a
lexicographic triple, for `S3` a length with a far-end credit, after a left pass written as a
recursion). The modules are in the repository, under
`Decidability/M4N2/Seas/`; their theorems are listed in `decidability/data/4x2-seas-proved.tsv`.
-/

#print axioms Decidability.M4N2.Seas.S1.decided
#print axioms Decidability.M4N2.Seas.S2.decided
#print axioms Decidability.M4N2.Seas.S3.decided
#print axioms Decidability.M4N2.Seas.S4.decided
