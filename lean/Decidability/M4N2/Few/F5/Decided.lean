import Utmost.Cell
import Decidability.M4N2.Few.F5.Region

/-!
# Reduction of #5 to termination of the two-letter recursion

The right part is read one bit at a time. At the end B, C and D on
a blank belong to the closed set. A return in A has a fixed prefix
at the left of the head, also in the closed set on a blank right.
-/

namespace Decidability.M4N2.Few.F5

open Utmost

def enter (q : Fin 4) (x r : Word) : Config 4 2 :=
  .running q (Tape.atR x r)

structure Right (r : Word) : Prop where
  a : ∀ x, Settles (enter 0 x r)
  b : ∀ x, Settles (enter 1 x r)
  c : ∀ x, Settles (enter 2 x r)
  d : ∀ x, Settles (enter 3 x r)

theorem finish {r} (all : Total)
    (a : ∀ x, Settles (retA x r)) (b : ∀ x, Settles (enter 1 x r))
    (c : ∀ x, Settles (enter 2 x r)) (d : ∀ x, Settles (enter 3 x r)) (w) :
    Settles (start w r) := by
  obtain ⟨_, s⟩ := scans all w
  cases s with
  | stop v => exact v r
  | b v => exact Rank.reaches_of_reaches (v r) (b _)
  | c v => exact Rank.reaches_of_reaches (v r) (c _)
  | d v => exact Rank.reaches_of_reaches (v r) (d _)
  | again v _ => exact Rank.reaches_of_reaches (v r) (a _)

theorem rightBlank (all : Total) : Right [] := by
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hl, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have ha : ∀ i : Fin 9, machineClosed.nonhalt
      (machineClosed.dL (machineClosed.dL (machineClosed.dL (machineClosed.dL
        i.val 0) 1) 1) 1) 0 0 0 = true := by decide +kernel
  have hb : ∀ i : Fin 9, machineClosed.nonhalt i.val 1 0 0 = true := by decide +kernel
  have hc : ∀ i : Fin 9, machineClosed.nonhalt i.val 2 0 0 = true := by decide +kernel
  have hd' : ∀ i : Fin 9, machineClosed.nonhalt i.val 3 0 0 = true := by decide +kernel
  have a : ∀ x, Settles (retA x []) :=
    fun x => ⟨0, ha ⟨_, machineClosed.classL_lt hl hd (one x)⟩⟩
  have b : ∀ x, Settles (enter 1 x []) :=
    fun x => ⟨0, hb ⟨_, machineClosed.classL_lt hl hd x⟩⟩
  have c : ∀ x, Settles (enter 2 x []) :=
    fun x => ⟨0, hc ⟨_, machineClosed.classL_lt hl hd x⟩⟩
  have d : ∀ x, Settles (enter 3 x []) :=
    fun x => ⟨0, hd' ⟨_, machineClosed.classL_lt hl hd x⟩⟩
  exact ⟨fun w => finish all a b c d (zero w), b, c, d⟩

theorem Right.scan {r} (h : Right r) (all : Total) (w) : Settles (start w r) :=
  finish all (fun x => h.a (two (block x))) h.b h.c h.d w

theorem Right.zero {r} (h : Right r) (all : Total) : Right (O :: r) :=
  ⟨fun w => h.scan all (O :: w),
    fun w => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.c (one w)),
    fun w => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (O :: w)),
    fun w => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.b (one w))⟩

theorem right (all : Total) (r) : Right r := by
  induction r with
  | nil => exact rightBlank all
  | cons i r h =>
    have bit : ∀ i : Fin 2, i = O ∨ i = I := by decide
    rcases bit i with rfl | rfl
    · exact h.zero all
    · exact ⟨fun w => h.scan all (one w),
        fun w => Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ ((h.zero all).scan all w),
        fun w => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.a (one w)),
        fun _ => ⟨1, rfl⟩⟩

theorem settles (all : Total) (conf) : Settles conf := by
  match conf with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    have h := right all (i :: r)
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact h.a l
    · exact h.b l
    · exact h.c l
    · exact h.d l

def decider (all : Total) : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine (settles all)

theorem decided_of_total (all : Total) : MachineDecidedBy machine (decider all) :=
  machineDecidedBy_of_reaches machineClosed_check (settles all)

theorem code_eq : machine.code = 3762747870 := by decide +kernel

theorem code_decided_of_total (all : Total) :
    MachineDecidedBy (TM.ofCode 4 2 3762747870) (decider all) := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_of_total all

end Decidability.M4N2.Few.F5
