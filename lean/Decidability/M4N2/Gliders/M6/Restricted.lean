import Decidability.M4N2.Gliders.M6.Runs

/-!
# Reducing M6 to returns with a specified second run

If a return begins with ones, take one more return, shifting
the first run and changing the even second run to odd.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

abbrev Step := Jump clear glide

def Restricted : Prop :=
  (∀ a b n x, Fits n x → Acc Step (start a b (E n x))) ∧
  (∀ a n x, Fits n x → Acc Step (start a 0 (D n x)))

variable {a b k n m : Nat} {t x y z : Word}

theorem first_ones (b n : Nat) (x : Word) :
    R clear (B b (E n x)) (start b 0 (D n x)) :=
  .one ((first (D n x)).shift (2*b+2))

theorem acc_of_return (p : R clear x y) (h : Acc Step y) : Acc Step x := by
  constructor
  intro z g
  rw [outer_unique g.2 p]
  exact h

theorem acc_odd (k x) : Acc Step (zeros (2*k+1) (I :: x)) := by
  constructor
  intro y g
  obtain ⟨r,t,e⟩ := domain g.2
  obtain ⟨u,_⟩ := zeros_unique e
  exfalso
  omega

theorem positive_acc (p : 0 < k) (h : ∀ a, Acc Step (start a b t)) :
    Acc Step (zeros k (B b t)) := by
  by_cases e : k % 2 = 1
  · rw [show k = 2*(k/2)+1 by omega]
    exact acc_odd _ _
  · rw [show k = 2*(k/2-1)+2 by omega]
    exact h _

theorem Restricted.after (h : Restricted) (p : Rich y) : Acc Step y := by
  cases p with
  | @even n x k b g =>
    cases k with
    | zero => exact acc_of_return (first_ones b n x) (h.2 _ _ _ g)
    | succ k => exact positive_acc (by omega) (fun a => h.1 a _ _ _ g)
  | odd k g => exact positive_acc (b := 0) (by omega) (fun a => h.2 a _ _ g)

theorem Restricted.start_acc (h : Restricted) (a b t) : Acc Step (start a b t) := by
  constructor
  intro y p
  exact h.after (rich p.2)

theorem restricted_iff : Restricted ↔ Termination := by
  constructor
  · intro h a b t
    cases a with
    | succ a => exact h.start_acc a b t
    | zero =>
      constructor
      intro y p
      have g : R clear (I :: E b t) y := p.2
      cases g with
      | one j =>
        obtain ⟨v,f,rfl⟩ := inner_run (k := 2*b+2) j
        obtain ⟨k,d,u,rfl⟩ := shape f
        rw [← zeros_add]
        exact positive_acc (b := d) (by omega) (fun a => h.start_acc a d u)
  · intro h
    exact ⟨fun a b _ _ _ => h (a+1) b _,fun a _ _ _ => h (a+1) 0 _⟩

theorem decided_of_restricted (h : Restricted) :
    MachineDecidedBy (TM.ofCode 4 2 254484561) (decider (restricted_iff.mp h)) :=
  decided_of_termination _

end Decidability.M4N2.Gliders.M6
