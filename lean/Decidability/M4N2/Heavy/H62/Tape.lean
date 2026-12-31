import Decidability.M4N2.Heavy.H62.Scan
import Utmost.Sweep
import Utmost.Exempt
import Utmost.Cell

/-!
# Realizing the D excursions on the tape of #62

Two steps on `i1w` enter the excursion on `w`, with 0 and i to
its left. The only nested case is a return in A when i is 1.
The next excursion then starts with 01, so it exits in C or D.
-/

namespace Decidability.M4N2.Heavy.H62

open Utmost Phase

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- Standard-format TM (4, 2): `0LB---_1LC0RD_0LD1LA_0RB1RB`. -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step O .L sB
  | 1, 0 => .step I .L sC
  | 1, 1 => .step O .R sD
  | 2, 0 => .step O .L sD
  | 2, 1 => .step I .L sA
  | 3, _ => .step s .R sB
  | _, _ => .halt

theorem code_eq : machine.code = 836986310 := by decide +kernel

def state : Phase → Fin 4
  | a => sA
  | c => sC
  | d => sD

def start (l w : Word) : Config 4 2 := .running sD (Tape.atR l w)
def exit (q : Fin 4) (l w : Word) : Config 4 2 := .running q (Tape.atL l w)

theorem enter (l w i) :
    Reaches machine (start l (i :: I :: w)) (start (O :: i :: l) w) :=
  ⟨2, by cases w <;> rfl⟩

theorem F.not_a {q x y} (p : F (O :: I :: x) q y) : q = c ∨ q = d := by
  cases p with
  | oa => exact .inl rfl
  | oc | od => exact .inr rfl

theorem F.sound {w q x} (p : F w q x) (l) :
    Reaches machine (start l w) (exit (state q) l (first q :: x)) := by
  induction p generalizing l with
  | nil | o | i | oo | io => exact ⟨3, by cases l <;> rfl⟩
  | oa _ h => exact (enter _ _ _).trans ((h _).trans ⟨2, by cases l <;> rfl⟩)
  | oc _ h | ic _ h => exact (enter _ _ _).trans ((h _).trans ⟨4, by cases l <;> rfl⟩)
  | od _ h | id _ h => exact (enter _ _ _).trans ((h _).trans ⟨6, by cases l <;> rfl⟩)
  | ia _ g h u =>
    refine (enter _ _ _).trans ((h _).trans (Reaches.trans ⟨2, ?_⟩ ((u (O :: l)).trans ?_)))
    · rfl
    · rcases g.not_a with rfl | rfl
      · exact ⟨1, by cases l <;> rfl⟩
      · exact ⟨3, by cases l <;> rfl⟩

end Decidability.M4N2.Heavy.H62
