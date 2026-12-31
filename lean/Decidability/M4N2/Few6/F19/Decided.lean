import Decidability.M4N2.Few6.F19.Tail

/-!
# Reduction of #19 for arbitrary tapes

Return from D using the two waiting ones. Rightward steps consume
a cell of the original right word. The newly inserted zeros can be
handled uniformly even when a leftward sweep has arbitrary length.
-/

namespace Decidability.M4N2.Few6.F19

open Utmost Decidability.M4N2.BDScan Variant

abbrev exit (q : Fin 4) (l r : Word) : Config 4 2 := .running q (Tape.atR l r)

structure Right (r : Word) : Prop where
  b : ∀ l, Ends (exit 1 l r)
  c : ∀ l, Ends (exit 2 l r)

theorem Right.zero {r} (h : Right r) : Right (O :: r) :=
  ⟨fun l => Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (h.c (I :: l)),
    fun l => Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (h.b (O :: l))⟩

theorem Right.leftB {r} (h : Right r) (w) : Ends (enter .b w r) := by
  induction w generalizing r with
  | nil => exact Rank.reaches_of_reaches (bNil _) (h.c _)
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches (bZero _ _) (h.c _)
    exact Rank.reaches_of_reaches (consume keep .b _ _) (ih h.zero)

theorem Right.leftD {r} (h : Right r) (total : Totality) (w) :
    Ends (enter .d w r) := by
  induction w generalizing r with
  | nil => exact ⟨2,rfl⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact ⟨2,rfl⟩
      | j :: w =>
        rcases bit j with rfl | rfl
        · exact ⟨2,rfl⟩
        obtain ⟨t,g⟩ := allPass total w
        apply Rank.reaches_of_reaches (dZero _ _)
        cases t with
        | none => exact g _
        | some => exact Rank.reaches_of_reaches (show Goes _ (B _ r) from g r) (h.b _)
    exact Rank.reaches_of_reaches (consume keep .d _ _) (ih h.zero)

theorem right (total : Totality) (r) : Right r := by
  induction r with
  | nil => exact ⟨fun _ => ⟨0,rfl⟩,fun _ => ⟨1,rfl⟩⟩
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · exact ih.zero
    exact ⟨fun l => Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih.zero.leftB l),
      fun l => Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih.zero.leftD total l)⟩

theorem settles (total : Totality) (s) : Ends s := by
  match s with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact ⟨1,rfl⟩
      exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ ((right total (I :: r)).leftB l)
    · exact (right total (i :: r)).b l
    · exact (right total (i :: r)).c l
    exact (right total r).leftD total (i :: l)

def deciderOfTotal (h : Totality) := decideByStop M (perpetual keep) (settles h)

theorem decided_of_total (h : Totality) :
    MachineDecidedBy (TM.ofCode 4 2 262871378) (deciderOfTotal h) := by
  rw [← code19, TM.ofCode_code]
  exact machineDecidedBy_of_stop (perpetual_sound _) (settles h)

end Decidability.M4N2.Few6.F19
