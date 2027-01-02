import Decidability.M4N2.Gliders.T19M7.Arithmetic.M7Fixed

/-!
# Excluding a remaining short run pattern of M7 fixed points

The positive odd images of B are 3 modulo 4. In addition every
power of two dividing an image may be cancelled.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.ShortFixed

open Double Double.Seven
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

theorem odd_image (h : F n%2=1) : F n%4=3 := by
  obtain ⟨_,i,a,e⟩ := unique_odd
    (n:=n) (x:=F n/2) (by omega)
  rw [a,Double.Seven.base e]
  have := e.pos; omega

theorem image (h : F n=2*m) (p : 0<m) (g : m%2=1) : m%4=3 := by
  obtain ⟨i,rfl⟩ := half_image h p
  exact odd_image g

theorem quarter (h : F n=4*m) (p : 0<m) : ∃ k, F k=m := by
  obtain ⟨k,g⟩ := half_image (m:=2*m) (n:=n) (by omega) (by omega)
  exact half_image g p

theorem forbidden (n) : F (4096*n+700)≠4096*n+700 := by
  intro h
  let z := 16*n+2
  have zz : z=16*n+2 := rfl
  have g : F (F (F (2*z)))=8*z+6 := by
    apply peel_next
    rwa [show 4*(16*(2*(2*z+1))+15)=4096*n+700 by omega]
  have e : F (F (2*z))%2=0 := by
    by_cases v : F (F (2*z))%2=1
    · have a := odd_image v
      obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le (show 1≤F (F (2*z)) from by omega)
      have u : F (F (2*z))=2*(k/2)+1 := by omega
      rw [u,Double.Seven.odd] at g
      have := (unique_odd (n:=k/2) (x:=2*z+1) (by omega)).1
      omega
    omega
  obtain ⟨k,t,y⟩ := four_of_even (n:=F (F (2*z))) (by omega) (by omega) e
  rw [t,Double.Seven.nested y] at g
  have u := (unique_odd (n:=F k) (x:=2*z+1) (by omega)).1
  obtain ⟨v,f⟩ := quarter t y.pos
  have i : k%2=0 := by
    by_cases b : k%2=1
    · have a := odd_image (show F v%2=1 by omega)
      have : k=4*(k/4)+3 := by omega
      have r : F k=4*F (k/4) := calc
        F k = F (4*(k/4)+3) := congrArg _ this
        _ = _ := shift_two _
      omega
    omega
  obtain ⟨r,l,p⟩ := four_of_even (n:=k) (by omega) (by omega) i
  rw [l,Double.Seven.nested p] at u
  have a := (unique_odd (n:=F r) (x:=z/2) (by omega)).1
  have := image (n:=r) (m:=4*n+1) (by omega) (by omega) (by omega)
  omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.ShortFixed
