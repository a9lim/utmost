import Decidability.M4N2.Narrow.N22.Tape

/-!
# #22 on arbitrary finite tapes

At the blank right end a D return after starting in C produces
a new C frontier. A C return starts a rightward walk on blanks.
For starts in the interior, induct on the remaining right word.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

open Utmost

theorem frontier (x) : Settles (C (P x) []) := by
  induction jumpAcc x with
  | intro x _ ih =>
    apply Rank.reaches_of_reaches (show Reaches machine (C (P x) []) (A (P x) [I]) from ⟨1,rfl⟩)
    rcases total (P x) with f | ⟨a,g⟩
    · exact f _
    apply Rank.reaches_of_reaches ((g.sound _).trans (cross _ []))
    cases a with
    | c => exact right _
    | d => exact ih _ g

structure Returns (r : Word) : Prop where
  fromC : ∀ x, Settles (C x r)
  fromD : ∀ x, Settles (D x r)

theorem Returns.fromA {r} (h : Returns r) (x) : Settles (A x r) := by
  rcases total x with f | ⟨a,g⟩
  · exact f _
  apply Rank.reaches_of_reaches (g.sound _)
  cases a with
  | c => exact h.fromC _
  | d => exact h.fromD _

theorem returns (r) : Returns r := by
  induction r with
  | nil =>
    refine ⟨?_,right⟩
    intro x
    apply Rank.reaches_of_reaches (show Reaches machine (C x []) (A x [I]) from
      ⟨1,by cases x <;> rfl⟩)
    rcases total x with f | ⟨a,g⟩
    · exact f _
    apply Rank.reaches_of_reaches ((g.sound _).trans (cross _ []))
    cases a with
    | c => exact right _
    | d => exact frontier _
  | cons i r ih =>
    have one : Returns (I :: r) :=
      ⟨fun x => Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (ih.fromD (O :: x)),
       fun x => Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (ih.fromC (I :: x))⟩
    rcases bit i with rfl | rfl
    · exact ⟨fun x => Rank.reaches_of_reaches ⟨1,by cases x <;> rfl⟩ (one.fromA x),
        fun x => Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (ih.fromD (O :: x))⟩
    · exact one

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have states : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases states q with rfl | rfl | rfl | rfl
    · exact (returns r).fromA (i :: l)
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩
          ((returns (l.headD O :: O :: r)).fromC l.tail)
      · exact ⟨1,rfl⟩
    · exact (returns (i :: r)).fromC l
    · exact (returns (i :: r)).fromD l

def decider : Fin 4 → Tape 2 → Bool := Rank.decideOfReaches closed machine settles

theorem code_eq : machine.code = 3745629446 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 3745629446) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches closed_check settles

end Decidability.M4N2.Narrow.N22
