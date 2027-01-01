import Decidability.M4N2.Narrow.N42.Frontier

/-!
# All starts of #42 given termination of the restarts
-/

namespace Decidability.M4N2.Narrow.N42

open Tag

open Utmost

def Left (l : Word) := ∀ q w, Settles (exit q l w)

theorem Left.fromC {l} (ih : Left l) (w) : Settles (exit c (Z l) w) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨1,rfl⟩ (drift b (.inl rfl) (I :: l))
  | i :: w =>
    rcases bit i with rfl | rfl
    case inr =>
      exact Rank.reaches_of_reaches ⟨3,by cases l <;> rfl⟩ (ih c (T w))
    match w with
    | [] => exact Rank.reaches_of_reaches ⟨2,rfl⟩ (drift c (.inr rfl) (Z (I :: l)))
    | j :: w =>
      rcases bit j with rfl | rfl
      case inr =>
        exact Rank.reaches_of_reaches ⟨5,by cases l <;> rfl⟩ (ih d (Z (T w)))
      rcases next (total w) with f | ⟨_,r,y,g,t⟩
      · exact Rank.reaches_of_reaches ⟨1,rfl⟩ (f l)
      · exact Rank.reaches_of_reaches
          (Reaches.trans ⟨1,rfl⟩ ((g.sound _).trans (cross t _ _))) (ih r (pad r y))

theorem Left.fromB {l} (ih : Left l) (w) : Settles (exit b (Z l) w) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨1,rfl⟩ (drift c (.inr rfl) (Z l))
  | i :: w =>
    rcases bit i with rfl | rfl
    case inr =>
      exact Rank.reaches_of_reaches ⟨3,by cases l <;> rfl⟩ (ih b (T w))
    match w with
    | [] => exact Rank.reaches_of_reaches ⟨2,rfl⟩ (drift b (.inl rfl) (P l))
    | j :: w =>
      rcases bit j with rfl | rfl
      case inr => exact Rank.reaches_of_reaches ⟨4,rfl⟩ (ih.fromC (T w))
      match w with
      | [] => exact Rank.reaches_of_reaches ⟨3,rfl⟩ (drift c (.inr rfl) (Z (P l)))
      | k :: w =>
        rcases bit k with rfl | rfl
        case inr =>
          exact Rank.reaches_of_reaches ⟨7,by cases l <;> rfl⟩ (ih b (I :: Z (T w)))
        rcases total w with f | ⟨q,y,g⟩
        · exact Rank.reaches_of_reaches ⟨2,rfl⟩ (f (P l))
        apply Rank.reaches_of_reaches (Reaches.trans ⟨2,rfl⟩ (g.sound (P l)))
        cases q with
        | a => exact ⟨1,rfl⟩
        | b => exact Rank.reaches_of_reaches ⟨2,by cases l <;> rfl⟩ (ih b (P y))
        | c => exact Rank.reaches_of_reaches ⟨2,by cases l <;> rfl⟩ (ih b (Q y))
        | d => exact Rank.reaches_of_reaches ⟨1,rfl⟩ (ih.fromC (T y))

theorem left (all : Terminates) (l) : Left l := by
  induction l with
  | nil =>
    intro q w
    cases q with
    | b => exact baseB all w
    | c => exact baseC all w (Or.inl rfl)
    | d => exact Rank.reaches_of_reaches ⟨1,rfl⟩ (baseB all (I :: w))
    | a => exact Rank.reaches_of_reaches ⟨1,rfl⟩ (baseB all (Z w))
  | cons i l ih =>
    intro q w
    rcases bit i with rfl | rfl
    · cases q with
      | b => exact ih.fromB w
      | c => exact ih.fromC w
      | d => exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih b (I :: w))
      | a => exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih b (Z w))
    · cases q with
      | b => exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih d (Z w))
      | c => exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih a (Z w))
      | d => exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih c (Z w))
      | a => exact ⟨1,rfl⟩

theorem settles (all : Terminates) (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have states : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases states q with rfl | rfl | rfl | rfl
    · exact left all (i :: l) a r
    · exact left all (i :: l) b r
    · exact left all (i :: l) c r
    · exact left all (i :: l) d r

def decideWith (all : Terminates) : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches closed machine (settles all)

theorem code_eq : machine.code = 831019673 := by decide +kernel

theorem decided_of_termination (all : Terminates) :
    MachineDecidedBy (TM.ofCode 4 2 831019673) (decideWith all) := by
  rw [← code_eq,TM.ofCode_code]
  exact machineDecidedBy_of_reaches closed_check (settles all)

end Decidability.M4N2.Narrow.N42
