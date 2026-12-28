import Decidability.M4N2.ByCore
import Generated.M4N2Core.Holes

/-!
# The class (4, 2), but for a listed set of tables

`lean/Enum.lean` writes `Generated.M4N2Core.Holes` when the emitted walk has
no gap: the codes of the tables it lists as holes, `holes`, with the
kernel's checks that no chunk is a gap (`gapFree`) and that those are all
the holes there are (`holes_eq`). A hole is a least normal form of the core
with no witness on file yet; `decidability/data/4x2-holes.tsv` lists them
with their machines in standard format.

`decidedBy_of_holes` is then the theorem of the class with one hypothesis,
about those machines alone: given any decider `h` that is right for each
machine whose code is in `holes`, `Decidability.M4N2.decide` over the
second proof of `(3, 2)` and `ByCore.c4With h` decides halting for every
machine of `(4, 2)`, from every state and every finite tape. When the list is
empty the hypothesis is empty too, and `Decidability.M4N2.Class` states the
theorem without it.

Not part of the default build: `lake build M4N2Holes`, after the commands
of `decidability/targets/4x2-enumeration.md`, section 7.
-/

namespace Decidability.M4N2.ByCore

open Utmost

/-- The tables the chunks leave open are the listed holes. -/
theorem openDecidedBy_of_holes (h : TM 4 2 → Fin 4 → Tape 2 → Bool)
    (hh : ∀ M : TM 4 2, M.code ∈ Generated.M4N2Core.holes → MachineDecidedBy M (h M)) :
    OpenDecidedBy h := fun M _ _ _ ho => hh M (by
  have hm := Enum.mem_holesOf_of_open (M := M) Generated.M4N2Core.gapFree ho
  rwa [Generated.M4N2Core.holes_eq] at hm)

/-- **Halting is decidable for the class (4, 2), given a decider for the
    machines listed in `Generated.M4N2Core.holes`.** -/
theorem decidedBy_of_holes (h : TM 4 2 → Fin 4 → Tape 2 → Bool)
    (hh : ∀ M : TM 4 2, M.code ∈ Generated.M4N2Core.holes → MachineDecidedBy M (h M)) :
    DecidedBy (Decidability.M4N2.decide Decidability.M3N2.ByCore.decide
      Decidability.M3N2.ByCore.decidedBy (c4With h)) :=
  decidedBy_of_openBy _ _ h (openDecidedBy_of_holes h hh)

end Decidability.M4N2.ByCore

#print axioms Decidability.M4N2.ByCore.c4With
#print axioms Decidability.M4N2.ByCore.decidedBy_of_holes
