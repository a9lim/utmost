import Decidability.M4N2.Gliders.T19M7.Iteration.TriAfterAll

/-!
# Within six triples the low twelve or fourteen bits identify the phase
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

def Phase (n) := (∃ j, In 0 1 1 j n) ∨ ∃ j, In 1 1 1 j n

theorem Phase.step (p : Phase n) : Phase (nth 3 n) := by
  rcases p with ⟨_,q⟩|⟨_,q⟩
  · exact .inr ⟨_,q.low⟩
  · exact .inl ⟨_,q.middle⟩

def At (n k : Nat) := Phase (nth (3*k) n)

theorem lift (p : At (nth 3 n) k) : At n (k+1) := by
  rw [At,Nat.mul_succ,Nat.add_comm,nth_sum]
  exact p

theorem At.more (p : At n k) : At n (k+1) := by
  rw [At,Nat.mul_succ,nth_sum]
  exact Phase.step p

theorem pair_zero (p : In 0 0 i j n) : At n 3 :=
  lift (lift (lift (show At _ 0 from .inl ⟨_,p.low.low.middle⟩)))

theorem large (p : In (a+2) b i j n) : At n 4 := by
  obtain ⟨_,_,u⟩ := p.large
  exact lift (pair_zero u)

theorem second_one (p : In a 1 i j n) : At n 4 := by
  match a with
  | 0 =>
    have t : At n 2 := lift (lift (show At _ 0 from .inl ⟨_,p.low.middle⟩))
    exact t.more.more
  | 1 =>
    have t : At n 1 := lift (show At _ 0 from .inl ⟨_,p.middle⟩)
    exact t.more.more.more
  | a+2 => exact large p

theorem enter (p : Ready n) : At n 6 := by
  obtain ⟨a,b,i,j,v⟩ := p
  match a with
  | 0 => exact (lift (second_one v.low)).more
  | 1 => exact lift (lift (second_one v.middle.low))
  | a+2 => exact (large v).more.more

theorem phase (g : 4≤j) (p : nth j n%2=1) : Phase (nth (j+18) n) := by
  rw [nth_sum]
  exact enter (any g p)

/-- Only three complete runs plus the first one of the fourth are needed. -/
def First (n) := n%4096=3003
def Second (n) := n%16384=12015

theorem first (p : In 0 1 1 j n) : First n := by
  obtain ⟨x,rfl⟩ := p
  let z := rest j x
  change V (I::I::O::I::I::I::O::I::I::I::O::I::z)%4096=3003
  simp only [lowI,lowO]; omega

theorem second (p : In 1 1 1 j n) : Second n := by
  obtain ⟨x,rfl⟩ := p
  let z := rest j x
  change V (I::I::I::I::O::I::I::I::O::I::I::I::O::I::z)%16384=12015
  simp only [lowI,lowO]; omega

theorem reach (p : Ready n) : First (nth 18 n) ∨ Second (nth 18 n) := by
  rcases enter p with ⟨_,v⟩ | ⟨_,v⟩
  · exact .inl (first v)
  · exact .inr (second v)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After
