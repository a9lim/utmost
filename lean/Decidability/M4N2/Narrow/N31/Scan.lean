/-!
# Right scans of #31

Start on 0w in B. Record the state and the new right word
on the first return to the left half. A return preserves the
length of 0w, and a B return always starts with 1. Only a
scan on 0v can need a recursive call of the same length, and
that call starts with 1.
-/

namespace Decidability.M4N2.Narrow.N31

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (w : Word) : Word := O :: I :: O :: w

inductive Phase where
  | b | c | d
  deriving DecidableEq, Repr

inductive Out where
  | stop
  | ret (q : Phase) (w : Word)
  deriving DecidableEq, Repr

open Phase Out

inductive Scan : Word → Out → Prop where
  | nil : Scan [] stop
  | single : Scan [I] stop
  | pair : Scan (I :: I :: w) (ret d (P w))
  | end1 : Scan (O :: w) stop → Scan (I :: O :: w) stop
  | ic : Scan (O :: w) (ret c x) → Scan (I :: O :: w) stop
  | ib : Scan (O :: w) (ret b x) → Scan (I :: O :: w) (ret c (O :: x))
  | id : Scan (O :: w) (ret d x) → Scan (I :: O :: w) (ret d (O :: x))
  | end0 : Scan w stop → Scan (O :: w) stop
  | oc : Scan w (ret c x) → Scan (O :: w) (ret d (I :: x))
  | od : Scan w (ret d x) → Scan (O :: w) (ret b (I :: x))
  | again : Scan w (ret b x) → Scan x t → Scan (O :: w) t

variable {w x : Word} {t : Out}

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def Size (w : Word) : Out → Prop
  | stop => True
  | ret q x => x.length = w.length + 1 ∧ (q = b → ∃ t, x = I :: t)

theorem Scan.size (p : Scan w t) : Size w t := by
  induction p with
  | nil | single | end0 | end1 | ic => trivial
  | pair => exact ⟨rfl, by intro h; cases h⟩
  | ib _ ih | id _ ih | oc _ ih =>
    exact ⟨congrArg Nat.succ ih.1, by intro h; cases h⟩
  | od _ ih => exact ⟨congrArg Nat.succ ih.1, fun _ => ⟨_, rfl⟩⟩
  | @again w x t _ _ ih ig =>
    cases t with
    | stop => trivial
    | ret =>
      have l : x.length = w.length + 1 := ih.1
      exact ⟨ig.1.trans (congrArg Nat.succ l), ig.2⟩

theorem Scan.b_head (p : Scan w (ret b x)) :
    ∃ t : Word, x = I :: t ∧ t.length = w.length := by
  obtain ⟨l, h⟩ := p.size
  obtain ⟨t, rfl⟩ := h rfl
  exact ⟨_, rfl, Nat.succ.inj l⟩

theorem scans_one (w) (ih : ∀ z : Word, z.length ≤ w.length → ∃ t, Scan z t) :
    ∃ t, Scan (I :: w) t := by
  match w with
  | [] => exact ⟨_, .single⟩
  | i :: w =>
    rcases bit i with rfl | rfl
    · obtain ⟨u, p⟩ := ih (O :: w) (Nat.le_refl _)
      cases u with
      | stop => exact ⟨_, .end1 p⟩
      | ret q =>
        cases q with
        | c => exact ⟨_, .ic p⟩
        | b => exact ⟨_, .ib p⟩
        | d => exact ⟨_, .id p⟩
    · exact ⟨_, .pair⟩

theorem scans (w : Word) : ∃ t, Scan w t := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    match w with
    | [] => exact ⟨_, .nil⟩
    | i :: w =>
      have a : w.length + 1 = n := he
      have ih := fun z (h : List.length z ≤ w.length) => prev _ (by omega) z rfl
      rcases bit i with rfl | rfl
      · obtain ⟨u, p⟩ := ih w (Nat.le_refl _)
        cases u with
        | stop => exact ⟨_, .end0 p⟩
        | ret q x =>
          cases q with
          | c => exact ⟨_, .oc p⟩
          | d => exact ⟨_, .od p⟩
          | b =>
            obtain ⟨t, rfl, l⟩ := p.b_head
            obtain ⟨_, g⟩ := scans_one t (by rw [l]; exact ih)
            exact ⟨_, .again p g⟩
      · exact scans_one w ih

end Decidability.M4N2.Narrow.N31
