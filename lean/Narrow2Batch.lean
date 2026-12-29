import Decidability.M4N2.Narrow.N37

/-!
Root of the Lake target `Narrow2Batch`: holes of `(4, 2)` from the narrow survey's growing tier
(`decidability/targets/4x2-narrow.md`, `4x2-growing.md`), whose frontier visits grow with the
word. `N37` is decided by a closed set, a rank over side automata that parse runs of 1s mod 3
with the two-run frontier exempt (`Utmost/Exempt.lean`), and a hand proof that every exempt
configuration halts, through a map on base-3 digits. The modules are in the repository, under
`Decidability/M4N2/Narrow/`; their theorems are listed in
`decidability/data/4x2-narrow2-proved.tsv`.
-/

#print axioms Decidability.M4N2.Narrow.N37.decided
