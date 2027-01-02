import Decidability.M4N2.Gliders.T19M7.Iteration.TriAfter
import Decidability.M4N2.Gliders.T19M7.Fixed.TriFixedShort

/-!
# Odd terms at any index at least four force a recurring return
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After

open Double Double.Seven
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
open Decidability.M4N2.CDScan (R zeros P)
variable {w x y u v : Word} {i l h : Nat}
local notation "V" => Double.Seven.value
open Lap
local notation "D" => M7.oddRun
local notation "L" => M7.evenRun
variable {c e f : Nat}

theorem image_pred (t : F m = n) (e : E n) : E (F (n-1)) := by
  induction e generalizing m with
  | odd k =>
    have g := ShortFixed.odd_image (n:=m) (by omega)
    rw [t] at g
    have o : E k := Timer.odd_E (by omega)
    rw [show 2*k+1-1=2*k by omega,Double.Seven.base o]
    have := o.pos
    exact Timer.odd_E (by omega)
  | @four n e ih =>
    obtain ⟨l,r⟩ := ShortFixed.quarter t e.pos
    have := e.pos
    rw [show 4*n-1=4*(n-1)+3 by omega,shift_two]
    exact .four (ih r)

theorem odd_two (p : F (F n)%2=1) : F (F (F (F n)))%2=0 := by
  obtain ⟨_,i,h,t⟩ := unique_odd
    (n:=F n) (x:=F (F n)/2) (by omega)
  obtain ⟨m,r⟩ := half_image h t.pos
  rw [h,shift_base t]
  exact even_of_E (.four (image_pred r t))

theorem odd_one (p : F n%2=1) : F (F n)%2=0 := even_of_E (Timer.odd_E p)

theorem four (p : F (F (F (F n)))%2=1) : Ready (F (F (F (F n)))) := by
  apply late _ _ p
  · by_cases e : F (F n)%2=1
    · have h := odd_two e; omega
    · omega
  · by_cases e : F (F (F n))%2=1
    · have h := odd_one e; omega
    · omega

theorem any (g : 4≤j) (p : nth j n%2=1) : Ready (nth j n) := by
  rw [show j=j-4+4 by omega,nth_sum] at p ⊢
  exact four p

theorem all_parity (g : 4≤j) (p : nth j n%2=1) (k) :
    nth (j+k) n%2=1 ↔ k%3=0 := by
  rw [nth_sum]
  exact (any g p).parity k

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After
