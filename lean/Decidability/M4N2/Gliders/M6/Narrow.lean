import Decidability.M4N2.Gliders.M6.Short

/-!
# The five kinds of starting words left on M6

R starts at a positive even run of zeros. The run of
single ones can end at an even block, or at an odd block
and then an even block. When a one follows that last
delimiter we only need one parity of each train length.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

structure Narrow : Prop where
  plainRun : ∀ a b n x, Fits n (I :: x) → Acc Step (start a b (tail n x))
  evenShort : ∀ a s n x, Acc Step (short a (2*s+2) n x)
  oddShort : ∀ a s n x, OddStart x → OddPair (D n x) → Acc Step (short a (2*s+1) n x)
  evenLong : ∀ a s b n x, OddStart x → OddPair (D n x) →
    Acc Step (start a 0 (train (2*s) (B b (E n x))))
  oddLong : ∀ a s b n x, OddPair (E b (E n x)) →
    Acc Step (start a 0 (train (2*s+1) (B b (E n x))))

theorem Gaps.hasOne {x} (p : Gaps x) : ∃ t, x = I :: t := by
  cases p <;> exact ⟨_,rfl⟩

theorem Narrow.lines (h : Narrow) : OddLines := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a prev =>
    intro s b n x
    apply afterOdd a s (x := E b (tail n x))
    · exact h.oddLong a s b n (I :: x)
    · intro r d m t eq
      by_cases e : r % 2 = 1
      · rw [show r = 2*(r/2)+1 by omega]
        exact prev _ (by omega) _ _ _ _
      · rw [show r = 2*(r/2) by omega]
        exact evenEndAcc _ _ _ _ _

theorem Narrow.small (h : Narrow) (a r n x) (p : 0 < r) : Acc Step (short a r n x) := by
  by_cases e : r % 2 = 1
  · rw [show r = 2*(r/2)+1 by omega]
    exact h.lines.afterShort _ _ _ (fun e => h.oddShort _ _ _ _ (oddPairD e) e)
  · rw [show r = 2*(r/2-1)+2 by omega]
    exact h.evenShort _ _ _ _

theorem Narrow.large (h : Narrow) (a r b n x) :
    Acc Step (start a 0 (train r (B b (E n x)))) := by
  by_cases e : r % 2 = 1
  · rw [show r = 2*(r/2)+1 by omega]
    exact afterOdd _ _ (x := E b (E n x)) (h.oddLong _ _ _ _ _)
      (fun _ _ _ _ _ => h.lines.all _ _ _ _ _)
  · rw [show r = 2*(r/2) by omega]
    exact h.lines.afterLong _ _ _ _ (fun e => h.evenLong _ _ _ _ _ (oddPairD e) e)

theorem Narrow.afterTrain (h : Narrow) {t} (g : Gaps t) (a r) :
    Acc Step (start a 0 (train (r+1) t)) := by
  induction g generalizing r with
  | even n x => exact h.small _ _ _ _ (by omega)
  | odd b n x => exact h.large _ _ _ _ _
  | add g ih =>
    rw [← train_snoc]
    exact ih _

theorem Narrow.restricted (h : Narrow) : Restricted := by
  constructor
  · intro a b n x f
    obtain ⟨t,rfl⟩ := f.1.hasOne
    exact h.plainRun a b n t f
  · intro a n x f
    cases n with
    | zero => exact h.afterTrain f.1 a 0
    | succ n =>
      obtain ⟨m,y,rfl⟩ := f.2 (Nat.succ_ne_zero _)
      exact h.large a 0 n m y

theorem narrow_iff : Narrow ↔ Termination := by
  refine ⟨fun h => restricted_iff.mp h.restricted,fun h => ?_⟩
  have g := (restricted_iff.mpr h).start_acc
  exact ⟨fun _ _ _ _ _ => g _ _ _,fun _ _ _ _ => g _ _ _,fun _ _ _ _ _ _ => g _ _ _,
    fun _ _ _ _ _ _ _ => g _ _ _,fun _ _ _ _ _ _ => g _ _ _⟩

theorem decided_of_narrow (h : Narrow) :
    MachineDecidedBy (TM.ofCode 4 2 254484561) (decider (narrow_iff.mp h)) :=
  decided_of_termination _

end Decidability.M4N2.Gliders.M6
