import Decidability.M4N2.Gliders.T19M7.Control.T19Paired
import Decidability.M4N2.Gliders.T19M7.Shared.T19Sister
import Decidability.M4N2.Gliders.T19M7.Control.T19Branch

/-!
# Comparing physical T19 and M7

The two machines interchange bits and move states by two places
modulo four. They disagree on which side can supply unbounded
additional working space for halting runs.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Twin

open Utmost Paired Sister

def shift (i : Fin 4) : Fin 4 := i + 2
def swap : Action 4 2 → Action 4 2
  | .halt => .halt
  | .step b dir j => .step (neg b) dir (shift j)

theorem table (q : Fin 4) (b : Fin 2) :
    machine.trans (shift q) (neg b) = swap (Live.M.trans q b) :=
  (by decide +kernel : ∀ i c, machine.trans (shift i) (neg c) = swap (Live.M.trans i c)) q b

def invert (t : Tape 2) : Tape 2 := ⟨Sister.flip t.left,neg t.head,Sister.flip t.right⟩

def dual : Config 4 2 → Config 4 2
  | .halted t => .halted (invert t)
  | .running q t => .running (shift q) (invert t)

theorem interior (q : Fin 4) (t : Tape 2) (l : t.left ≠ []) (r : t.right ≠ []) :
    step machine (dual (.running q t)) = dual (step Live.M (.running q t)) := by
  obtain ⟨a,i,b⟩ := t
  cases a with
  | nil => exact (l rfl).elim
  | cons j a =>
    cases b with
    | nil => exact (r rfl).elim
    | cons k b =>
      simp only [dual,invert,step,table]
      cases Live.M.trans q i with
      | halt => rfl
      | step v d u => cases d <;> rfl

theorem no_blank_right (q : Fin 4) (l : Word) (i : Fin 2)
    (a : HaltsFrom machine q ⟨l,i,[]⟩) {b j} (d : machine.trans q i = .step b .R j) :
    False := by
  have t := halts_of_halts_run _ 1 _ a
  change Halts machine (step machine (.running q ⟨l,i,[]⟩)) at t
  rw [step,d] at t
  have h : j = 2 ∨ j = 3 := by
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl <;> rcases bit i with rfl | rfl <;>
      cases d <;> decide
  rcases h with rfl | rfl
  · exact CDScan.walks .turn (I :: b :: l) (halts_of_halts_run _ 1 _ t)
  · exact CDScan.walks .turn (b :: l) t

theorem safe (c : Config 4 2) (h : Halts machine c) (u : Word) :
    step machine (Paired.bump c u) = Paired.bump (step machine c) u := by
  cases c with
  | halted => rfl
  | running q t =>
    obtain ⟨l,i,r⟩ := t
    simp only [Paired.bump,extend,step]
    cases a : machine.trans q i with
    | halt => rfl
    | step b dir j =>
      cases dir with
      | L => cases l <;> rfl
      | R =>
        cases r with
        | nil => exact (no_blank_right q l i h a).elim
        | cons => rfl

theorem preserve {c : Config 4 2} (h : Halts machine c) (n : Nat) (u : Word) :
    run machine n (Paired.bump c u) = Paired.bump (run machine n c) u := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [run,run,safe c h]
    exact ih (halts_of_halts_run _ 1 c h)

theorem right {q : Fin 4} {t : Tape 2} (h : HaltsFrom M q t) (u : Word) :
    HaltsFrom M q (extend t u) := by
  rw [machine_eq] at h ⊢
  obtain ⟨n,g⟩ := h
  change Halts machine (Paired.bump (.running q t) u)
  exact ⟨n,by rw [preserve ⟨n,g⟩,halt_bump,g]⟩

theorem branching {k : Nat} {α : Type} (q : Fin k) (acc : Fin k → Bool)
    (ls : List (Branch.Level α k)) (v : α → Bool) (x : Word) :
    HaltsFrom M 0 (input (wrap (FIFO.packed Timer.startState (Branch.program q acc ls v) x))) ↔
      acc (Branch.run v q ls) = true := by
  rw [fifo,Branch.result]

end Decidability.M4N2.Gliders.Scan.T19.Power.Twin
