import Decidability.M4N2.Narrow.DScan.Growing

/-!
# Realizing the growing-gap rules to the right on #48

Start in D on zero with a 1 waiting on the left. The scan
includes crossing that 1 and reaching the next cell in C.
The output on the right has an extra leading zero.
-/

namespace Decidability.M4N2.Narrow.N48

open Utmost
open DScan (Word O I bit)
open DScan.Growing

/-- Standard-format TM (4, 2): `0LA1RB_1LC1RC_1RD0LC_0RA---`. -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step O .L 0
  | 0, 1 => .step I .R 1
  | 1, 0 => .step I .L 2
  | 1, 1 => .step I .R 2
  | 2, 0 => .step I .R 3
  | 2, 1 => .step O .L 2
  | 3, 0 => .step O .R 0
  | _, _ => .halt

theorem code_eq : machine.code = 765215441 := by decide +kernel

def escape (q : Fin 4) (t : Tape 2) : Bool :=
  t.head == O && ((q == 0 && t.left.isEmpty) || (q == 3 && t.right == [I]))

abbrev Settles (s) := Rank.Reaches machine (stopAt escape) s

def enter (w l : Word) : Config 4 2 := .running 2 (Tape.atL l w)
def start (w l : Word) : Config 4 2 := .running 3 ⟨I :: l, O, w⟩

theorem a_runs (k : Nat) (r) :
    (run machine k (.running 0 ⟨[], O, r⟩)).isHalted = false := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => exact ih (O :: r)

theorem d_runs (k : Nat) (l) :
    (run machine k (.running 3 ⟨l, O, [I]⟩)).isHalted = false := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h : run machine 5 (.running 3 ⟨l, O, [I]⟩) = .running 3 ⟨I :: l, O, [I]⟩ := rfl
    have a := ih (I :: l)
    rw [← h, ← run_add, Nat.add_comm, show k+5 = k+1+4 by omega, run_add] at a
    cases e : run machine (k+1) (.running 3 ⟨l, O, [I]⟩) with
    | running => rfl
    | halted => rw [e, run_halted] at a; contradiction

theorem escape_sound (q t) (h : escape q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [escape, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Bool.false_ne_true ((a_runs k r).symm.trans hk)
  · exact Bool.false_ne_true ((d_runs k l).symm.trans hk)

variable {w x : Word}

theorem gap (w l) :
    Reaches machine (start (I :: O :: w) l) (start (I :: w) (I :: l)) := ⟨5, rfl⟩

theorem inner (w l) :
    Reaches machine (start (block 0 w) l) (start w (I :: I :: O :: I :: l)) := ⟨4, rfl⟩

theorem returns (p : Returns w x) (l) : Reaches machine (start w l) (enter (O :: x) l) := by
  induction p generalizing l with
  | nil | zero => exact ⟨6, by cases l <;> rfl⟩
  | gap _ ih => exact ((gap _ l).trans (ih _)).trans ⟨1, by cases l <;> rfl⟩
  | triple => exact ⟨14, by cases l <;> rfl⟩
  | endNil | endO => exact ⟨20, by cases l <;> rfl⟩
  | nested _ ih => exact ((inner _ l).trans (ih _)).trans ⟨10, by cases l <;> rfl⟩

theorem ends (p : Ends w) (l) : Settles (start w l) := by
  induction p generalizing l with
  | lone => exact ⟨0, rfl⟩
  | halt => exact ⟨5, rfl⟩
  | gap _ ih => exact Rank.reaches_of_reaches (gap _ l) (ih _)
  | nested _ ih => exact Rank.reaches_of_reaches (inner _ l) (ih _)

end Decidability.M4N2.Narrow.N48
