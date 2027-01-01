import Decidability.M4N2.Narrow.N42.Tape

/-!
# The right half-tape at #42's blank left end

Only two explicit representations of the blank left tail arise.
A B or D return starts a new scan directly on its payload. A C
return puts one extra zero in front. An A return halts.
-/

namespace Decidability.M4N2.Narrow.N42

open Tag

open Utmost

def Empty (l : Word) := l = [] ∨ l = [O]

theorem frontier (all : Terminates) (x) {l} (e : Empty l) :
    Settles (start (I :: l) x) := by
  induction all x generalizing l with
  | intro x _ ih =>
    rcases total x with f | ⟨q,y,g⟩
    · exact f _
    apply Rank.reaches_of_reaches (g.sound _)
    cases q with
    | b =>
      exact Rank.reaches_of_reaches ⟨7,by rcases e with rfl | rfl <;> rfl⟩
        (ih _ (.b g) (Or.inr rfl))
    | d =>
      exact Rank.reaches_of_reaches ⟨2,by rcases e with rfl | rfl <;> rfl⟩
        (ih _ (.d g) (Or.inl rfl))
    | c =>
      exact Rank.reaches_of_reaches ⟨4,by rcases e with rfl | rfl <;> rfl⟩
        (ih _ (.c g) (Or.inr rfl))
    | a => exact ⟨1,rfl⟩

theorem drift (q) (h : q = b ∨ q = c) (l) :
    Settles (.running (state q) (Tape.atR l [])) := by
  obtain ⟨hl,_,hd,_⟩ := closed.wellFormed_spec 2 (Mitm.wellFormed_of_check closed_check)
  have f : closed.classL l < 1 := closed.classL_lt hl hd _
  refine ⟨0,?_⟩
  change closed.nonhalt (closed.classL l) (state q).val 0 0 = true
  rw [show closed.classL l = 0 by omega]
  rcases h with rfl | rfl <;> rfl

theorem baseC (all : Terminates) (w) {l} (e : Empty l) :
    Settles (exit c (Z l) w) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨1,rfl⟩ (drift b (.inl rfl) (I :: l))
  | i :: w =>
    rcases bit i with rfl | rfl
    case inr =>
      exact Rank.reaches_of_reaches ⟨4,by rcases e with rfl | rfl <;> rfl⟩
        (frontier all w (Or.inl rfl))
    match w with
    | [] => exact Rank.reaches_of_reaches ⟨2,rfl⟩ (drift c (.inr rfl) (Z (I :: l)))
    | j :: w =>
      rcases bit j with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1,rfl⟩ (frontier all w e)
      · exact Rank.reaches_of_reaches ⟨11,by rcases e with rfl | rfl <;> rfl⟩
          (frontier all (T w) (Or.inr rfl))

theorem baseB (all : Terminates) (w) : Settles (exit b [] w) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨1,rfl⟩ (drift c (.inr rfl) [O])
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1,rfl⟩ (baseC all w (Or.inr rfl))
    · exact Rank.reaches_of_reaches ⟨4,rfl⟩ (baseC all (Z w) (Or.inr rfl))

end Decidability.M4N2.Narrow.N42
