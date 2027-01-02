import Decidability.M4N2.CDScan.Plain.Odd

/-!
# Only blocks passing one of the two shorter tests remain
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind

def Test (a : Nat) (x y : Word) : Prop :=
  (Even x ∧ (Stop (2*a+4) x y ∨ Via (2*a+1) x y)) ∨
  ∃ k w v t, x = O :: zeros (2*k) (T w) ∧ Flip (zeros (2*k) (T w)) v ∧
    Down v t ∧ (Stop (2*a+1) t y ∨ ∃ n, a = n+1 ∧ Via (2*n) t y)

variable {a : Nat} {x y : Word}

theorem test_iff : Test a x y ↔ Runs up 2 (block (a+1) x) y := by
  constructor
  · rintro (⟨e,h|h⟩ | ⟨_,_,_,_,rfl,f,d,h⟩)
    · exact (direct_iff e).mpr (.inl h)
    · exact (direct_iff e).mpr (.inr ⟨_,rfl,h⟩)
    exact (odd_iff f).mpr (.inr ⟨_,_,rfl,d,follow_iff.mpr h⟩)
  · intro p
    obtain ⟨_,g,_⟩ := paired_iff.mp p
    rcases up_ones_cases g with ⟨_,u,_⟩ | ⟨_,_,rfl,f,_⟩
    · have e := u.even.1
      rcases (direct_iff e).mp p with h | ⟨n,h,q⟩
      · exact Or.inl ⟨e,.inl h⟩
      cases h
      exact Or.inl ⟨e,.inr q⟩
    rcases (odd_iff f).mp p with ⟨h,_⟩ | ⟨m,_,h,d,t⟩
    · cases h
    cases h
    obtain ⟨_,_,rfl⟩ := odd_gate f d
    exact Or.inr ⟨_,_,_,_,rfl,f,d,follow_iff.mp t⟩

def Tested := ∀ a x y, Test a x y → Acc (Edge up) y

theorem Tested.positive (g : Tested) (a x) : Acc (Edge up) (block (a+1) x) := by
  constructor
  intro y f
  constructor
  intro z h
  exact g _ _ _ (test_iff.mpr (.cons f (.cons h .nil)))

theorem Tested.pair (g : Tested) (p : Frame x) : Acc (Edge up) (P x) := by
  obtain ⟨n,w,rfl⟩ := p
  exact g.positive n w

theorem Tested.first (g : Tested) (x) : Acc (Edge up) (block 0 x) := by
  constructor
  intro y f
  rcases up_ones_cases f with ⟨_,h,rfl⟩ | ⟨_,_,rfl,h,rfl⟩
  · exact g.pair h.frame
  constructor
  intro z r
  rcases up_ones_cases r with ⟨_,q,rfl⟩ | ⟨_,_,e,_,_⟩
  · exact g.pair q.frame
  obtain ⟨_,i⟩ := h.starts
  rw [e] at i
  cases i

theorem tested_iff : Tested ↔ Ends up := by
  refine ⟨?_,fun h _ _ _ _ => h _⟩
  intro g w
  constructor
  intro y p
  obtain ⟨n,t,rfl⟩ := Move.frame p
  cases n with
  | zero => exact g.first t
  | succ a => exact g.positive a t

theorem decided_of_tested (g : Tested) :
    MachineDecidedBy (TM.ofCode 4 2 255152729) (decider (dual_iff.mp (tested_iff.mp g))) :=
  decided_of_down _

end Decidability.M4N2.CDScan.Plain
