import Decidability.M4N2.Narrow.N2

/-!
Root of the Lake target `NarrowBatch`: holes of `(4, 2)` from the narrow survey's easiest
`hE` group (`decidability/targets/4x2-narrow.md`, `4x2-easy.md`). Each is decided by a closed
set, a rank with part of the frontier exempt (`Utmost/Exempt.lean`), and a hand proof that
every exempt configuration halts or enters the closed set. The modules are in the
repository, under `Decidability/M4N2/Narrow/`; their theorems are listed in
`decidability/data/4x2-narrow-proved.tsv`.
-/

#print axioms Decidability.M4N2.Narrow.N2.decided
