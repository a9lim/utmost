import Decidability.M4N2.Few.F5.Scan

/-!
# Returning left from a right scan of #5

The entry point is B on a zero with a finite right word. A successful
return brings the head one cell further left. In A the returned tape
starts with a zero, which we omit from the payload.

All scans are finite up to the checked closed set. A return in A
through a pending 101 starts another scan, but its argument is one
cell shorter than the original. The glider on the last one is treated
separately so the length count never needs padding.
-/

namespace Decidability.M4N2.Few.F5.East

open Utmost

inductive Exit (α : Type) where
  | a (x : α)
  | b (x : α)
  deriving Repr, DecidableEq

open Exit

def Exit.map {α β} (f : α → β) : Exit α → Exit β
  | a x => a (f x)
  | b x => b (f x)

def Exit.val {α} : Exit α → α
  | a x | b x => x

def Exit.flip {α} (push : α → α) : Exit α → Exit α
  | a x => b (push x)
  | b x => a x

abbrev X0 (w : Word) := O :: O :: w
abbrev Y0 (w : Word) := O :: I :: O :: w
abbrev M := Exit.flip X0
abbrev Z (w : Word) := O :: O :: O :: w

inductive Scan : Word → Exit Word → Prop where
  | first : Scan (I :: O :: w) (a (O :: I :: w))
  | both : Scan (I :: I :: w) (b (Z w))
  | merge : Scan (X0 w) t → Scan (O :: O :: I :: w) (M t)
  | pass : Scan w (b x) → Scan (Z w) (b (Y0 x))
  | again : Scan w (a x) → Scan (X0 x) t → Scan (Z w) (M t)

def size : Exit Word → Nat
  | a x => x.length + 1
  | b x => x.length

variable {w x : Word} {t : Exit Word}

theorem size_M (t) : size (M t) = size t + 1 := by
  cases t <;> rfl

theorem Scan.size_eq (s : Scan w t) : size t = w.length + 1 := by
  induction s with
  | first | both => rfl
  | merge _ ih => rw [size_M, ih]; rfl
  | pass _ ih => simp only [size, Y0, Z, List.length_cons] at *; omega
  | again _ _ ih ig =>
    rw [size_M, ig]
    simp only [size, X0, Z, List.length_cons] at *
    omega

def entry (l w : Word) : Config 4 2 := .running 1 ⟨l, O, w⟩
def away (l : Word) : Exit Word → Config 4 2
  | a x => .running 0 (Tape.atL l (O :: x))
  | b x => .running 1 (Tape.atL l x)

theorem flip_step (l t) : Reaches machine (away (one l) t) (away l (M t)) :=
  ⟨1, by cases t <;> cases l <;> rfl⟩

theorem merge_step (l w) : Reaches machine
    (entry l (O :: O :: I :: w)) (entry (one l) (X0 w)) := ⟨5, rfl⟩

theorem stride (l w) : Reaches machine (entry l (Z w)) (entry (block l) w) :=
  ⟨3, rfl⟩

theorem restart (l x) : Reaches machine
    (away (block l) (a x)) (entry (one l) (X0 x)) := ⟨1, rfl⟩

theorem Scan.back (h : Scan w t) (l) : Reaches machine (entry l w) (away l t) := by
  induction h generalizing l with
  | first | both => exact ⟨5, by cases l <;> rfl⟩
  | merge _ ih => exact (merge_step l _).trans ((ih _).trans (flip_step l _))
  | pass _ ih =>
    exact (stride l _).trans ((ih _).trans ⟨3, by cases l <;> rfl⟩)
  | again _ _ ih ig =>
    exact (stride l _).trans ((ih _).trans
      ((restart l _).trans ((ig _).trans (flip_step l _))))

def Stops (w : Word) : Prop := ∀ l, Settles (entry l w)

private theorem known (w : Word) (h : ∀ i : Fin 9,
    machineClosed.nonhalt i.val 1 0 (machineClosed.classR w) = true) : Stops w := by
  intro l
  obtain ⟨hl, _, hd, _⟩ := machineClosed.wellFormed_spec 2
    (Mitm.wellFormed_of_check machineClosed_check)
  exact ⟨0, h ⟨_, machineClosed.classL_lt hl hd l⟩⟩

theorem blank : Stops [] := known _ (by decide +kernel)
theorem lastZero : Stops [O] := known _ (by decide +kernel)
theorem lastPair : Stops [O, O] := known _ (by decide +kernel)
theorem glider : Stops [O, O, O, I] := known _ (by decide +kernel)

theorem split (w : Word) : w = [] ∨ (∃ x, w = O :: x) ∨ ∃ x, w = I :: x := by
  cases w with
  | nil => exact .inl rfl
  | cons i w =>
    have bit : ∀ i : Fin 2, i = O ∨ i = I := by decide
    rcases bit i with rfl | rfl
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr ⟨_, rfl⟩)

theorem Scan.total (w : Word) (h : w ≠ [I]) : Stops w ∨ ∃ t, Scan w t := by
  induction w using WellFounded.induction (measure (fun w : Word => w.length)).wf with
  | h w ih =>
    rcases split w with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact .inl blank
    · rcases split w with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact .inl lastZero
      · rcases split w with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact .inl lastPair
        · by_cases eq : w = [I]
          · subst w; exact .inl glider
          rcases ih w (by simp_wf; omega) eq with s | ⟨t, g⟩
          · exact .inl fun l => Rank.reaches_of_reaches (stride l _) (s _)
          cases t with
          | b y => exact .inr ⟨_, g.pass⟩
          | a y =>
            have len := g.size_eq
            simp only [size, Nat.add_right_cancel_iff] at len
            rcases ih (X0 y) (by simp_wf; simp [len]) (by simp [X0]) with s | ⟨u, f⟩
            · exact .inl fun l => Rank.reaches_of_reaches
                ((stride l _).trans ((g.back _).trans (restart l _))) (s _)
            · exact .inr ⟨_, g.again f⟩
        · rcases ih (X0 w) (by simp_wf) (by simp [X0]) with s | ⟨u, f⟩
          · exact .inl fun l => Rank.reaches_of_reaches (merge_step l _) (s _)
          · exact .inr ⟨_, f.merge⟩
      · exact .inl fun l => ⟨3, rfl⟩
    · rcases split w with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact (h rfl).elim
      · exact .inr ⟨_, .first⟩
      · exact .inr ⟨_, .both⟩

end Decidability.M4N2.Few.F5.East
