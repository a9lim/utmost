import Utmost.Margin
import Utmost.Cell

/-!
# A second translated cycle for #14

Start on the first bit of 11111000010010000100010001 in B with
blanks beyond the final one. The word first changes shape and
moves one cell to the right in 405 steps, then moves one more
cell to the right and recovers its shape in 33 steps. Both shifts
leave a blank. The tape to the left is unrestricted.
-/

namespace Decidability.M4N2.Few2.F14

open Utmost

/-- Standard-format TM (4, 2): `1LA0RB_1LC1RA_0LD---_0LA0LC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | _, _ => .halt

theorem code_eq : machine.code = 3854597343 := by decide +kernel

abbrev Word := List (Fin 2)

def leftPhase : Tape 2 :=
  ⟨[], 1, [1,1,1,1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,1]⟩

def rightPhase : Tape 2 :=
  ⟨[], 1, [1,1,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,1]⟩

def extend (t : Tape 2) (l : Word) : Tape 2 := {t with left := t.left ++ l}

def start (l : Word) : Config 4 2 := .running 1 (extend leftPhase l)
def mid (l : Word) : Config 4 2 := .running 1 (extend rightPhase l)

open Utmost.Margin

private theorem extend_run {n q t r u}
    (h : vrun machine n q t = .more r u) (l : Word) :
    run machine n (.running q (extend t l)) = .running r (extend u l) := by
  induction n generalizing q t with
  | zero =>
    simp [vrun] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    cases t with
    | mk a i b =>
      cases e : machine.trans q i with
      | halt => simp [vrun, vstep, e] at h
      | step w d p =>
        cases d with
        | R =>
          simp only [vrun, vstep, e] at h
          rw [run]
          refine Eq.trans (congrArg (run machine n) ?_) (ih h)
          cases b <;> simp [extend, step, e, Tape.move, Tape.moveRight]
        | L =>
          cases a with
          | nil => simp [vrun, vstep, e] at h
          | cons z a =>
            simp only [vrun, vstep, e] at h
            rw [run]
            refine Eq.trans (congrArg (run machine n) ?_) (ih h)
            simp [extend, step, e, Tape.move, Tape.moveLeft]

def result (n : Nat) (t : Tape 2) : Option (Config 4 2) :=
  match vrun machine n 1 t with
  | .more q u => some (.running q u)
  | _ => none

private theorem shift {n t u} (h : result n t = some (.running 1 (extend u [0])))
    (l : Word) : run machine n (.running 1 (extend t l)) = .running 1 (extend u (0 :: l)) := by
  unfold result at h
  cases e : vrun machine n 1 t <;> simp [e] at h
  obtain ⟨rfl, rfl⟩ := h
  simpa [extend] using extend_run e l

set_option maxRecDepth 8192 in
theorem first (l) : run machine 405 (start l) = mid (0 :: l) :=
  shift (t := leftPhase) (u := rightPhase) (n := 405) (by decide +kernel) l

theorem second (l) : run machine 33 (mid l) = start (0 :: l) :=
  shift (t := rightPhase) (u := leftPhase) (n := 33) (by decide +kernel) l

theorem period (l) : run machine 438 (start l) = start (0 :: 0 :: l) :=
  (run_add machine 405 33 _).trans (by rw [first, second])

theorem running (i : Nat) (l : Word) : ∃ t, run machine (438*i) (start l) = start t := by
  induction i generalizing l with
  | zero => exact ⟨l, rfl⟩
  | succ i ih =>
    rw [Nat.mul_succ, Nat.add_comm, run_add, period]
    exact ih _

theorem never (l : Word) : ¬ Halts (TM.ofCode 4 2 3854597343) (start l) := by
  rw [← code_eq, TM.ofCode_code]
  rintro ⟨k, hk⟩
  obtain ⟨t, h⟩ := running k l
  rw [show 438*k = k + 437*k by omega, run_add] at h
  cases e : run machine k (start l) with
  | running => rw [e] at hk; contradiction
  | halted => rw [e, run_halted] at h; contradiction

end Decidability.M4N2.Few2.F14
