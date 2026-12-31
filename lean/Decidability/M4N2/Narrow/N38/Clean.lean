import Decidability.M4N2.Narrow.N38.Wall
import Decidability.M4N2.Triples

/-!
# Projection before the first 111

When a paired return preserves the triple count, the same rules run
on the prefix before the first triple. The cut is used only at ties.
-/

namespace Decidability.M4N2.Narrow.N38

open Decidability.M4N2.Triples Decidability.M4N2.BDScan Variant Mode Utmost

theorem noGlide {x} (h : glide swap x = false) : glide swap (cut x) = false := by
  obtain ⟨t,ht⟩ := suffix x
  rw [← ht] at h
  unfold glide
  split
  · rename_i he
    rw [he] at h
    contradiction
  · rfl

theorem badPush (t x) : bad (push t x) = bad x := by cases t <;> rfl
theorem cutPush (t x) : cut (push t x) = push t (cut x) := by cases t <;> rfl

theorem noTriple {x y} (h : bad y ≤ bad x) (g : bad y = bad (I :: x)) :
    bad y = bad x ∧ cut (I :: x) = I :: cut x := by
  rw [bad] at g
  rw [cut]
  cases t : triple (I :: x) with
  | false =>
    rw [t] at g
    exact ⟨g,rfl⟩
  | true =>
    rw [t] at g
    exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le h) g)

theorem project {x t y} (h : W x t y) :
    bad y ≤ bad x ∧ (bad y = bad x → W (cut x) t (cut y)) := by
  induction h with
  | @hit x =>
    change bad x ≤ bad (I :: x) ∧ (bad x = bad (I :: x) →
      W (O :: cut (I :: x)) go (C (cut x)))
    refine ⟨by rw [bad]; exact Nat.le_add_right _ _,fun p => ?_⟩
    rw [(noTriple (Nat.le_refl _) p).2]
    exact .hit
  | @one x t y _ ih =>
    rw [badPush,cutPush]
    refine ⟨by rw [bad]; exact Nat.le_trans ih.1 (Nat.le_add_right _ _),fun p => ?_⟩
    obtain ⟨u,v⟩ := noTriple ih.1 p
    rw [v]
    exact .one (ih.2 u)
  | wait _ ih => exact ⟨ih.1,fun p => .wait (ih.2 p)⟩
  | emit _ ih => exact ⟨ih.1,fun p => .emit (ih.2 p)⟩
  | @call x y t z _ _ ih jh =>
    rw [badPush,cutPush]
    refine ⟨Nat.le_trans jh.1 ih.1,fun p => ?_⟩
    change bad z = bad x at p
    have a := ih.1
    have b := jh.1
    exact .call (ih.2 (by omega)) (jh.2 (by omega))

def CleanTermination := ∀ x, Blocks x → bad x = 0 → Acc Jump x

theorem cleanAll (h : CleanTermination) (x) (hx : bad x = 0) : Acc Jump x := by
  constructor
  intro y p
  apply h _ (blocks p.2)
  exact Nat.eq_zero_of_le_zero (hx ▸ (project p.2).1)

theorem clean_iff : CleanTermination ↔ Remaining swap := by
  refine ⟨fun h => ?_,fun h x _ _ => accPair (h x)⟩
  apply block_iff.mp
  suffices ∀ n, ∀ x, bad x < n → Acc Jump x from fun x _ => this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    suffices ∀ a, Acc Jump a → ∀ x, cut x = a → bad x < n+1 → Acc Jump x from
      fun x => this _ (cleanAll h _ (clean x)) x rfl
    intro a ha
    induction ha with
    | intro a _ jh =>
      intro x hx hn
      subst a
      constructor
      intro y p
      have g := project p.2
      rcases Nat.lt_or_eq_of_le g.1 with h | h
      · exact ih y (by omega)
      exact jh _ ⟨noGlide p.1,g.2 h⟩ y rfl (by omega)

theorem decided_of_clean (h : CleanTermination) :
    MachineDecidedBy (TM.ofCode 4 2 263038418) (decider (clean_iff.mp h)) :=
  decided38 _

end Decidability.M4N2.Narrow.N38
