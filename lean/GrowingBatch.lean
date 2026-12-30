import Decidability.M4N2.Growing.G39
import Decidability.M4N2.Growing.G24

/-!
Root of the Lake target `GrowingBatch`: holes of `(4, 2)` from the narrow survey's growing tier
(`decidability/targets/4x2-growing-tier.md`), whose frontier visits the rank search leaves exempt
and whose visits are shown by hand to halt or enter the closed set, by a measure on the visit word
that falls at every visit. `G39` is #39 of `decidability/data/4x2-narrow-exempt.tsv`. The modules
are in the repository, under `Decidability/M4N2/Growing/`; their theorems are listed in
`decidability/data/4x2-growing-proved.tsv`. `G24` (#24) needs no exemption in the end: its closed
set holds the visits, which never halt, and its rank is an ordinary one.
-/

#print axioms Decidability.M4N2.Growing.G39.decided
#print axioms Decidability.M4N2.Growing.G24.decided
