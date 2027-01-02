import Decidability.M4N2.Gliders.T19M7.Fibonacci.TriFibEdge

/-!
# Every positive M7 scalar answer is visible in the reflected T19 function
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck

open Depth Tiles.Golden
variable {n m k j i d b a r s t u v x y z : Nat}

theorem shift_reflect (p : 0<n) (k) :
    phi (fib k-n)=fib (k+1)-Z n := by
  by_cases a : n<fib k
  · have := reflect (x:=fib k-n) (y:=n) (k:=k) (by omega) p (by omega)
    unfold Z; omega
  have := phi_le (Nat.not_lt.mp a)
  have := center k
  rw [show fib k-n=0 by omega,phi_zero,Z]; omega

theorem nested_reflect (p : 1<n) (h : 1<x) (d : x+n=fib k) :
    Nested x ↔ Nested n := by
  have s := reflect (x:=x+1) (y:=n-1) (k:=k) (by omega) (by omega) (by omega)
  have t := reflect (x:=x-1) (y:=n+1) (k:=k) (by omega) (by omega) (by omega)
  unfold Nested Z
  constructor <;> omega

theorem home (p : 1<n) (t : Nested n) (h : 1<x) (d : x+n=fib (k+2)) :
    2*x-phi x+(2*n-Z n)=fib k := by
  have := reflect (by omega : 0<x) (by omega : 0<n) d
  have := shape x
  have := (shrink p t).1
  have b : fib (k+2)=fib k+fib (k+1) := fib.eq_3 _
  have g : fib (k+2+1)=fib (k+1)+fib (k+2) := fib.eq_3 _
  unfold Z at *; omega

theorem nested_eq (p : 1<n) (t : Nested n) (h : 1<fib (k+2)-n) :
    fall (fib (k+2)-n)=goto (goto (fall (fib k-(2*n-Z n)))) := by
  have d : fib (k+2)-n+n=fib (k+2) := by omega
  have l := (nested_reflect p h d).mpr t
  have b := home p t h d
  rw [(unfold_at h l).2.2,show 2*(fib (k+2)-n)-phi (fib (k+2)-n)=fib k-(2*n-Z n) by omega]

theorem F_pos (p : F n m) (t : 0<m) : 0<n ∧ n<m := by
  by_cases a : n=0
  · subst n
    have := p.unique .zero
    omega
  have := p.grows
  constructor <;> omega

theorem F_visible (p : F n m) (t : 0<m) (k) :
    fall (fib k-n)=fib k-m := by
  induction p generalizing k with
  | zero | stop => omega
  | @simple n p g =>
    by_cases h : 1<fib k-n
    · have a := (nested_reflect p h (k:=k) (by omega)).mp
      rw [simple_map h (fun r => g (a r))]
      omega
    rw [fall_low (by omega)]; omega
  | @nest n a b v e h p r w i₁ i₂ i₃ =>
    have g := F_pos (.nest e h p r w) t
    by_cases l : 1<fib k-n
    · have u := lower2 (show 1<fib k by omega)
      obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
      have pv : 0<v := by
        by_cases f : v=0
        · rw [f] at t; exact (Nat.not_lt_zero _ t).elim
        omega
      have pb : 0<b := by
        by_cases f : b=0
        · rw [f] at w
          have := w.unique .zero
          omega
        omega
      have pa := (F_pos r pb).1
      rw [nested_eq e h l,i₁ pa j,goto,goto,i₂ pb j,shift_reflect pb,
          ←liftZ_pos pb,i₃ pv (j+1),shift_reflect pv,liftZ_pos pv]
    rw [fall_low (by omega)]
    omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck
