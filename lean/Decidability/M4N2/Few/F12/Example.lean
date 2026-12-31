import Decidability.M4N2.Few.F12.Check
import Decidability.M4N2.Few.F12.Sound

/-!
# Consecutive growth for #12

The two steps survive arbitrary extra commands. With the given
commands alone the third scan exhausts its stack. This rules out
a bound of one on growth even after the first visit to the wall.
-/

namespace Decidability.M4N2.Few.F12

open Utmost Cmd Out

def Out.more (z : Stack) : Out → Out
  | done => done
  | three k => three (k ++ z)
  | four k => four (k ++ z)

theorem Scan.append {k u} (p : Scan k u) (z : Stack) (ne : u ≠ done) :
    Scan (k ++ z) (u.more z) := by
  induction p with
  | tr => exact .tr
  | tt g ih =>
    cases ‹Out› with
    | done => exact (ne rfl).elim
    | three | four => exact .tt (ih (by intro h; cases h))
  | rr3 g ih => exact .rr3 (ih (by intro h; cases h))
  | rr4 g j ih jh =>
    cases ‹Out› with
    | done => exact (ne rfl).elim
    | three | four => exact .rr4 (ih (by intro h; cases h)) (jh (by intro h; cases h))
  | rt3 g ih => exact .rt3 (ih (by intro h; cases h))
  | rt43 g j ih jh => exact .rt43 (ih (by intro h; cases h)) (jh (by intro h; cases h))
  | rt44 g j p ih jh ph =>
    cases ‹Out› with
    | done => exact (ne rfl).elim
    | three | four =>
      exact .rt44 (ih (by intro h; cases h)) (jh (by intro h; cases h)) (ph (by intro h; cases h))
  | _ => exact (ne rfl).elim

theorem Next.append {u k} (h : Next u k) (z : Stack) : Next (u ++ z) (k ++ z) := by
  cases h with
  | mk g j => exact .mk (g.append z (by intro h; cases h)) (j.append z (by intro h; cases h))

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

end Example

end Decidability.M4N2.Few.F12
