import Decidability.M4N2.Heavy.H63.Tape
import Decidability.M4N2.Heavy.H63.Termination

/-!
# Deciding #63 by terminating the three-letter process

At the blank right frontier, C writes a 1 before invoking A.
That waiting 1 sends a D result to the next visit with Kx on
the left. A C result instead gives Jx, whose next return is in D.
-/

namespace Decidability.M4N2.Heavy.H63

open Utmost Out

def Front (w : Word) : Prop := Settles (enter sC w [])

variable {w x : Word}

theorem Front.of_stop (p : Scan w stop) : Front w :=
  Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (p.sound [I])

theorem Front.of_d (p : Scan w (d x)) (h : Front (K x)) : Front w :=
  Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩
    (Rank.reaches_of_reaches (p.sound [I]) (Rank.reaches_of_reaches ⟨1, rfl⟩ h))

theorem Front.of_c (p : Scan w (c x)) (h : Front (J x)) : Front w :=
  Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩
    (Rank.reaches_of_reaches (p.sound [I]) (Rank.reaches_of_reaches ⟨2, rfl⟩ h))

theorem frontK (h : Termination) (w) : Front (K w) := by
  refine h.induct (fun x => Front (K x)) ?_ w
  intro x ih
  obtain ⟨u, p⟩ := scans (K x)
  cases u with
  | stop => exact .of_stop p
  | c => cases p
  | d => exact .of_d p (ih _ p.pass)

theorem frontJ (h : Termination) (w) : Front (J w) := by
  obtain ⟨u, p⟩ := scans (K w)
  cases u with
  | stop => exact .of_stop (.z (.z p))
  | c => cases p
  | d => exact .of_d (.z (.z p)) (frontK h _)

theorem frontier (h : Termination) (w) : Front w := by
  obtain ⟨u, p⟩ := scans w
  cases u with
  | stop => exact .of_stop p
  | c => exact .of_c p (frontJ h _)
  | d => exact .of_d p (frontK h _)

structure Right (r : Word) : Prop where
  c : ∀ l, Settles (enter sC l r)
  d : ∀ l, Settles (enter sD l r)

theorem Right.finish {r} (h : Right r) (l) : Settles (start l r) := by
  obtain ⟨u, p⟩ := scans l
  cases u with
  | stop => exact p.sound r
  | c => exact Rank.reaches_of_reaches (p.sound r) (h.c _)
  | d => exact Rank.reaches_of_reaches (p.sound r) (h.d _)

theorem Right.one {r} (h : Right r) : Right (I :: r) :=
  ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (L l)),
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.c (I :: l))⟩

theorem right (h : Termination) (r) : Right r := by
  induction r with
  | nil => exact ⟨frontier h, fun l => Rank.reaches_of_reaches ⟨1, rfl⟩ (frontier h (L l))⟩
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · exact ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.one.finish l),
        fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih.c (L l))⟩
    · exact ih.one

theorem settles (h : Termination) (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (right h r).finish (i :: l)
    · rcases bit i with rfl | rfl
      · match l with
        | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right h (O :: O :: r)).c [])
        | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right h (j :: O :: r)).c l)
      · exact ⟨1, rfl⟩
    · exact (right h (i :: r)).c l
    · exact (right h (i :: r)).d l

def decideWith (h : Termination) : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine (settles h)

theorem decided_of_termination (h : Termination) :
    MachineDecidedBy (TM.ofCode 4 2 3938729981) (decideWith h) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches machineClosed_check _

/-- It suffices that iteration of the three-letter transduction
in `Digits.lean` terminates on finite words. -/
theorem decided_of_digits (h : DigitTermination) :
    MachineDecidedBy (TM.ofCode 4 2 3938729981)
      (decideWith (termination_iff_digits.mpr h)) :=
  decided_of_termination _

def decider : Fin 4 → Tape 2 → Bool :=
  decideWith (termination_iff_digits.mpr Context.termination)

theorem decided : MachineDecidedBy (TM.ofCode 4 2 3938729981) decider :=
  decided_of_digits Context.termination

end Decidability.M4N2.Heavy.H63
