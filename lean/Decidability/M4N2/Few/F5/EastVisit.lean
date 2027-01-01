import Decidability.M4N2.Few.F5.East

/-!
# Blank-frontier visits in #5

For any left stack, a scan either settles or returns one cell
to its left. Induction on the stack leaves only B on a blank
with an empty left stack.
-/

namespace Decidability.M4N2.Few.F5.East

open Utmost

open Exit

abbrev Visit (x w : Word) : Prop := Scan w (b x)

theorem aBlank (x) : Settles (start [] x) := by
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2
    (Mitm.wellFormed_of_check machineClosed_check)
  have h : ∀ i : Fin 6, machineClosed.nonhalt 0 0 0 i.val = true := by decide +kernel
  exact ⟨0, h ⟨_, machineClosed.classR_lt hr hd x⟩⟩

theorem entry_of_away (l w)
    (ha : ∀ x, Settles (start l x))
    (hb : ∀ x, Visit x w → Settles (away l (b x))) : Settles (entry l w) := by
  by_cases eq : w = [I]
  · subst w
    exact Rank.reaches_of_reaches (c' := start l [O, O, I])
      ⟨5, by cases l <;> rfl⟩ (ha _)
  rcases Scan.total w eq with s | ⟨t, g⟩
  · exact s l
  apply Rank.reaches_of_reaches (g.back l)
  cases t with
  | a x => exact ha _
  | b x => exact hb _ g

theorem frontier {w} (h : Acc Visit w) : Settles (entry [] w) := by
  induction h with
  | intro w _ ih => exact entry_of_away [] w aBlank ih

theorem stacks (all : ∀ w, Acc Visit w) (l) :
    (∀ x, Settles (start l x)) ∧ (∀ x, Settles (away l (b x))) := by
  induction l with
  | nil => exact ⟨aBlank, fun x => frontier (all x)⟩
  | cons i l ih =>
    have bit : ∀ i : Fin 2, i = O ∨ i = I := by decide
    rcases bit i with rfl | rfl
    · exact ⟨fun x => Rank.reaches_of_reaches (startZero l x) (ih.1 _),
        fun x => entry_of_away l x ih.1 (fun _ _ => ih.2 _)⟩
    · exact ⟨fun x => Rank.reaches_of_reaches
          (c' := away l (b (O :: x))) ⟨1, by cases l <;> rfl⟩ (ih.2 _),
        fun x => Rank.reaches_of_reaches
          (c' := start l (O :: x)) ⟨1, by cases l <;> rfl⟩ (ih.1 _)⟩

theorem settles (all : ∀ w, Acc Visit w) (conf) : Settles conf := by
  have b (l r) : Settles (.running 1 (Tape.atR l r)) := by
    cases r with
    | nil => exact (stacks all (O :: l)).2 []
    | cons i r => exact (stacks all (i :: l)).2 r
  have a (l r) : Settles (.running 0 (Tape.atR l r)) := by
    cases r with
    | nil => exact (stacks all (O :: l)).1 []
    | cons i r => exact (stacks all (i :: l)).1 r
  have d (l r) : Settles (.running 3 (Tape.atR l r)) := by
    rcases split r with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact Rank.reaches_of_reaches ⟨1, rfl⟩ (b (one l) [])
    · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (b (one l) r)
    · exact ⟨1, rfl⟩
  match conf with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have states : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases states q with rfl | rfl | rfl | rfl
    · exact a l (i :: r)
    · exact b l (i :: r)
    · have bit : ∀ i : Fin 2, i = O ∨ i = I := by decide
      rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (d (O :: l) r)
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (a (one l) r)
    · exact d l (i :: r)

end Decidability.M4N2.Few.F5.East
