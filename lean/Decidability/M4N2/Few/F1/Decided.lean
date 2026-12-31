import Decidability.M4N2.Few.F1.Frontier
import Utmost.Cell

/-!
# Decidability of #1, `---0LB_1RC1LC_0RD0LD_1LA1RD`

In D, a zero starts a left scan in A. A return advances the
frontier by one cell to the right. Induct on the
unprocessed right cells, using the repeated e scans at the end.
-/

namespace Decidability.M4N2.Few.F1

open Utmost Phase

variable {s : Config 4 2} {r w x : Word} {u : Result}

def Ready (r) := ∀ l, Settles (enter l r)

theorem Ready.finish (h : Ready r) (p : Arrive s r u) : Settles s := by
  cases u with
  | none => exact p
  | some => exact Rank.reaches_of_reaches p (h _)

theorem Ready.one (h : Ready r) : Ready (I :: r) :=
  fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h (I :: l))

theorem Ready.a (h : Ready r) (w) : Settles (start Phase.a w r) := by
  obtain ⟨v, p⟩ := scans w
  exact h.finish (p.sound (s := start Phase.a w r) (r := r) ⟨0, rfl⟩)

theorem Ready.zero (h : Ready r) : Ready (O :: r) := by
  intro l
  match l with
  | [] => exact ⟨2, rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact ⟨2, rfl⟩
    · exact Rank.reaches_of_reaches ⟨1, rfl⟩ (h.one.a _)

theorem ready_nil : Ready [] := by
  intro l
  match l with
  | [] => exact ⟨2, rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact ⟨2, rfl⟩
    match l with
    | [] => exact ⟨0, by decide +kernel⟩
    | j :: l =>
      rcases bit j with rfl | rfl
      · let f := machineClosed.dL
        have b : ∀ i : Fin 16, machineClosed.nonhalt (f (f i.val 0) 1) 3 0 0 = true :=
          by decide +kernel
        exact ⟨0, b ⟨_, leftClass l⟩⟩
      · exact frontier _

theorem ready (r) : Ready r := by
  induction r with
  | nil => exact ready_nil
  | cons i r h =>
    rcases bit i with rfl | rfl
    · exact h.zero
    · exact h.one

theorem c_settles (l r : Word) (i : Fin 2) :
    Settles (.running 2 ⟨l, i, r⟩) := by
  rcases bit i with rfl | rfl
  · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ready r (O :: l))
  match l with
  | [] => exact ⟨3, rfl⟩
  | j :: l =>
    rcases bit j with rfl | rfl
    · match l with
      | [] => exact ⟨3, rfl⟩
      | k :: l =>
        rcases bit k with rfl | rfl
        · exact ⟨3, rfl⟩
        · exact Rank.reaches_of_reaches ⟨2, rfl⟩ ((ready (I :: O :: r)).a l)
    · exact Rank.reaches_of_reaches ⟨2, rfl⟩ (ready (O :: r) (I :: l))

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact (ready r).a _
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩
          (c_settles (I :: l) r.tail (r.headD O))
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩
          (c_settles l.tail (I :: r) (l.headD O))
    · exact c_settles l r i
    · exact ready (i :: r) l

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine settles

theorem code_eq : machine.code = 70532353 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 70532353) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches machineClosed_check settles

end Decidability.M4N2.Few.F1
