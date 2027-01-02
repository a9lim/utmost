import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthGaps

/-!
# Reflection and translation of floor(φn) at Fibonacci numbers
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck

open Depth Tiles.Golden
variable {n m k j i d b a r s t u v x y z : Nat}

def low (n) := phi n-n

theorem step (n) : phi n=low n+n := by have := shape n; unfold low; omega

theorem inv_lower (n) : phi (phi n+1)=phi n+n+1 := by
  cases n with
  | zero => rw [phi_zero,phi_one]
  | succ n => rw [phi_next,phi_next,AA]; unfold Tiles.Golden.B; omega

theorem inv_upper (h : 0<n) : phi (phi n)+1=phi n+n := by
  cases n with
  | zero => contradiction
  | succ n => rw [phi_next,phi_A]; unfold Tiles.Golden.B; omega

theorem low_mono (d : i≤a) : low i≤low a := by
  induction d with
  | refl => exact Nat.le_refl _
  | @step a _ ih =>
    have := phi_lt (Nat.lt_succ_self a)
    have := step a
    have := step a.succ
    omega

theorem below (p : 0<n) : j≤low n ↔ phi j<n := by
  by_cases a : j=0
  · rw [a,phi_zero]
    exact iff_of_true (Nat.zero_le _) p
  constructor
  · intro h
    by_cases g : phi j<n
    · exact g
    have := low_mono (Nat.not_lt.mp g)
    have := inv_upper (show 0<j by omega)
    have := step (phi j)
    omega
  · intro h
    have := low_mono (show phi j+1≤n from h)
    have := inv_lower j
    have := step (phi j+1)
    omega

theorem bracket (p : 0<n) : phi (low n)<n ∧ n≤phi (low n+1) := by
  exact ⟨(below p).mp (Nat.le_refl _),Nat.le_of_not_gt (fun h => by
    have := (below p).mpr h; omega)⟩

theorem center (k) : phi (fib k)+k%2=fib (k+1) := by
  induction k with
  | zero => exact phi_one
  | succ k ih =>
    have e : fib (k+1+1)=fib k+fib (k+1) := fib.eq_3 _
    rw [e]
    rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
    · have h := inv_upper (fib_pos (2*j))
      rw [show 2*j%2=0 by omega,Nat.add_zero] at ih
      rw [←ih]
      omega
    · have h := inv_lower (fib (2*j+1))
      rw [show (2*j+1)%2=1 by omega] at ih
      rw [←ih]
      omega

theorem reflect (p : 0<x) (d : 0<y) (e : x+y=fib k) :
    phi x+phi y+1=fib (k+1) := by
  induction k generalizing x y with
  | zero => rw [fib] at e; omega
  | succ k ih =>
    have a := bracket p
    have b := bracket d
    have t := center k
    have sx := step x
    have sy := step y
    have l : low x<fib k := Nat.lt_of_not_ge (fun h => by have := phi_le h; omega)
    have h : ∀ i j, 0<i → 0<j → i+j=fib k → phi i+phi j+1=fib (k+1) :=
      fun _ _ i j => ih i j
    let r := fib k-1-low x
    have r₁ : r≤low y := by
      by_cases z : r=0
      · omega
      have := h r (low x+1) (by omega) (by omega) (by unfold r; omega)
      exact (below d).mpr (by omega)
    have r₂ : low y≤r := by
      have m : y≤phi (r+1) := by
        by_cases z : low x=0
        · rw [show r+1=fib k by unfold r; omega]; omega
        have := h (r+1) (low x) (by omega) (by omega) (by unfold r; omega)
        omega
      by_cases z : r+1≤low y
      · have := (below d).mp z; omega
      omega
    rw [show fib (k+1+1)=fib k+fib (k+1) from fib.eq_3 _]
    unfold r at *
    omega

theorem translate (p : 0<x) (l : x<fib (k+1)) :
    phi (fib k+x)=fib (k+1)+phi x := by
  have t := reflect p (y:=fib (k+1)-x) (by omega) (show x+(fib (k+1)-x)=fib (k+1) by omega)
  have f : fib (k+2)=fib k+fib (k+1) := fib.eq_3 _
  have g : fib (k+2+1)=fib (k+1)+fib (k+2) := fib.eq_3 _
  have v := reflect (x:=fib k+x) (y:=fib (k+1)-x) (by omega) (by omega)
     (show fib k+x+(fib (k+1)-x)=fib (k+2) by omega)
  change phi x+_+1=fib (k+2) at t
  omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck
