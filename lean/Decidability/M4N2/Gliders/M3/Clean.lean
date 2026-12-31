import Decidability.M4N2.Gliders.M3.Reduction

/-!
# Removing triples of ones from M3

Count overlapping triples. A scan can lose triples but creates none.
At unchanged count it commutes with cutting the input just before its
first triple. Thus only clean normal words need an accessibility proof.
-/

namespace Decidability.M4N2.Gliders.M3

open Utmost Tag

def triple : Word → Bool
  | 1 :: 1 :: 1 :: _ => true
  | _ => false

def bad : Word → Nat
  | [] => 0
  | i :: x => bad x + (triple (i :: x)).toNat

def cut : Word → Word
  | [] => []
  | i :: x => if triple (i :: x) then [] else i :: cut x

theorem suffix (x) : ∃ t, cut x ++ t = x := by
  induction x with
  | nil => exact ⟨[],rfl⟩
  | cons i x ih =>
    obtain ⟨t,h⟩ := ih
    rw [cut]
    split
    · exact ⟨_,rfl⟩
    exact ⟨t,congrArg (i :: ·) h⟩

theorem clean (x) : bad (cut x) = 0 := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    rw [cut]
    cases h : triple (i :: x) with
    | true => rfl
    | false =>
      have g : triple (i :: cut x) = false := by
        obtain ⟨t,ht⟩ := suffix x
        rw [← ht] at h
        unfold triple
        split
        · rename_i he
          change triple ((i :: cut x) ++ t) = false at h
          rw [he] at h
          contradiction
        · rfl
      change bad (i :: cut x) = 0
      rw [bad, ih, g]
      rfl

theorem noGlide {x} (h : glide x = false) : glide (cut x) = false := by
  obtain ⟨t,ht⟩ := suffix x
  rw [← ht] at h
  unfold glide
  split
  · rename_i he
    rw [he] at h
    contradiction
  · rfl

theorem project {x q y} (h : Eval x q y) :
    bad y ≤ bad x ∧ (bad y = bad x → Eval (cut x) q (cut y)) := by
  induction h with
  | @hit x =>
    change bad x ≤ bad (I :: x) ∧ (bad x = bad (I :: x) →
      Eval (O :: cut (I :: x)) b (H (cut x)))
    rw [bad]
    refine ⟨Nat.le_add_right _ _,fun h => ?_⟩
    rw [cut]
    cases g : triple (I :: x) with
    | false => exact .hit
    | true =>
      rw [g] at h
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) h)
  | @one x q y _ ih =>
    change bad y ≤ bad (I :: x) ∧ (bad y = bad (I :: x) →
      Eval (cut (I :: x)) (flip q) (O :: cut y))
    rw [bad]
    refine ⟨Nat.le_trans ih.1 (Nat.le_add_right _ _),fun h => ?_⟩
    rw [cut]
    cases g : triple (I :: x) with
    | false =>
      rw [g] at h
      exact .one (ih.2 h)
    | true =>
      rw [g] at h
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le ih.1) h)
  | pair h ih =>
    obtain ⟨_,rfl,_⟩ := shape h
    exact ⟨ih.1,fun e => .pair (ih.2 e)⟩
  | @nested x y q z _ _ ih jh =>
    refine ⟨Nat.le_trans jh.1 ih.1,fun e => ?_⟩
    change bad z = bad x at e
    have i := ih.1
    have j := jh.1
    exact .nested (ih.2 (by omega)) (jh.2 (by omega))

def CleanTermination := ∀ x, Normal x → bad x = 0 → Acc Next x

theorem cleanAll (h : CleanTermination) (x) (hx : bad x = 0) : Acc Next x := by
  constructor
  intro y p
  apply h _ (shape p.2)
  exact Nat.eq_zero_of_le_zero (hx ▸ (project p.2).1)

theorem remaining_of_clean (h : CleanTermination) : Remaining := by
  suffices ∀ n, ∀ x, bad x < n → Acc Next x from fun x => this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    suffices ∀ a, Acc Next a → ∀ x, cut x = a → bad x < n+1 → Acc Next x from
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
    MachineDecidedBy (TM.ofCode 4 2 263041597) (decider (remaining_of_clean h)) :=
  decided_of _

end Decidability.M4N2.Gliders.M3
