import Decidability.M4N2.Few.F12.Floor

/-!
# A counterexample to the floor lemma for #12

The first growth reads all 44 commands. The second leaves TTT
untouched. Both growths also work with any extra stack underneath.
-/

namespace Decidability.M4N2.Few.F12

open Utmost Cmd Out

namespace FloorExample

def start : Stack :=
  [R,T,T,T,T,R,T,R,T,R,T,T,T,T,R,R,R,T,T,R,T,R,T,T,R,T,T,T,T,T,R,R,R,R,T,R,T,T,T,R,R,R,T,R]

def mid : Stack :=
  [R,R,T,R,R,T,R,T,R,T,R,T,R,T,T,R,T,T,R,R,T,R,T,R,R,R,R,R,T,R,R,T,R,T,R,R,T,R,T,T,T]

def finish : Stack :=
  [R,R,R,R,R,R,T,R,R,T,R,T,R,T,R,T,R,T,T,R,T,T,R,T,R,T,R,R,T,R,T,R,R,T,R,T,T,T,T,T,T,T,T,T]

theorem first : Next mid start := grow_iff.mp (by decide +kernel)

theorem minimal : grow start.dropLast = none := by decide +kernel

theorem second : Next finish mid := grow_iff.mp (by decide +kernel)

theorem unused :
    Next (finish.dropLast.dropLast.dropLast) (mid.dropLast.dropLast.dropLast) ∧
    grow (mid.dropLast.dropLast.dropLast.dropLast) = none :=
  ⟨grow_iff.mp (by decide +kernel), by decide +kernel⟩

theorem twice (l z) :
    Reaches machine (wall l (start ++ z)) (wall l (mid ++ z)) ∧
    Reaches machine (wall l (mid ++ z)) (wall l (finish ++ z)) :=
  ⟨(first.append z).reaches, (second.append z).reaches⟩

end FloorExample

theorem not_floor : ¬ Floor := by
  intro h
  have bad := (h FloorExample.first FloorExample.minimal).symm.trans
    (grow_iff.mpr FloorExample.second)
  cases bad

end Decidability.M4N2.Few.F12
