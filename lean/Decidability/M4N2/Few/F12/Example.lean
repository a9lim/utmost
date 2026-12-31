import Decidability.M4N2.Few.F12.Shape
import Decidability.M4N2.Few.F12.Sound

/-!
# Consecutive growth for #12

The two steps survive arbitrary extra commands. With the given
commands alone the third scan exhausts its stack. This rules out
a bound of one on growth even after the first visit to the wall.
-/

namespace Decidability.M4N2.Few.F12

open Utmost Cmd Out

namespace Example

def k0 : Stack :=
  [R,T,T,T,T,R,T,T,T,T,R,R,T,R,R,T,R,T,T,R,R,T,R,T,R,R,R,R,R,T,R,R,R,R,R,R]

def k1 : Stack :=
  [R,R,T,R,R,T,R,T,R,T,R,T,R,T,T,R,T,T,R,R,T,R,T,R,R,R,R,R,T,R,R,R,R,R,R]

def k2 : Stack :=
  [R,R,R,R,R,R,T,R,R,T,R,T,R,T,R,T,R,T,T,R,T,T,R,T,R,T,R,R,T,R,R,T,R,T,T,T,T,T,T]

theorem first : Next k1 k0 := grow_iff.mp (by decide +kernel)
theorem second : Next k2 k1 := grow_iff.mp (by decide +kernel)
theorem last : Scan k2 done := scan_iff.mp (by decide +kernel)

theorem twice (l z) :
    Reaches machine (wall l (k0 ++ z)) (wall l (k1 ++ z)) ∧
    Reaches machine (wall l (k1 ++ z)) (wall l (k2 ++ z)) :=
  ⟨(first.append z).reaches, (second.append z).reaches⟩

/-- A nested result. The part following the first RTRR is exactly
the second growth output above, beginning with six further Rs. -/
def nested : Stack :=
  [R,T,T,T,T,T,T,R,T,R,T,R,T,T,T,T,R,R,T,R,R,T,R,T,T,R,R,T,R,T,R,R,R,R,R,T,R,R,R,R,R,R]

theorem nested_grow : Next (R :: T :: R :: R :: k2) nested :=
  grow_iff.mp (by decide +kernel)

end Example

end Decidability.M4N2.Few.F12
