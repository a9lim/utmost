import Decidability.M4N2.Narrow.N56.Pass
import Utmost.Exempt
import Utmost.Sweep
import Utmost.Cell

/-!
# Realizing the pass of #56

Put a 1 immediately before the input. On that 1 both C and D move
left into D, writing respectively 0 and 1. This realizes the extra
bit that records the return state in `pass`.
-/

namespace Decidability.M4N2.Narrow.N56

open Utmost

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- Standard-format TM (4, 2): `---0LB_1RB0RC_0RA0LD_1LC1LD`. -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 1 => .step O .L sB
  | 1, 0 => .step I .R sB
  | 1, 1 => .step O .R sC
  | 2, 0 => .step O .R sA
  | 2, 1 => .step O .L sD
  | 3, 0 => .step I .L sC
  | 3, 1 => .step I .L sD
  | _, _ => .halt

theorem code_eq : machine.code = 68763703 := by decide +kernel

/-- B on a blank with only blanks to the right. -/
def closed : Mitm := Mitm.ofTables 4 2 1 2 [0, 0] [0, 1, 1, 1] 16

theorem closed_check : closed.check machine = true := by decide +kernel

abbrev Settles (s) := Rank.Reaches machine (Rank.settled closed) s

def exit (q : Fin 4) (l w : Word) : Config 4 2 := .running q (Tape.atL l w)

def start (l w : Word) : Config 4 2 := .running sB (Tape.atR (I :: l) w)

def Arrive (s : Config 4 2) (l : Word) : Input → Prop
  | none => Settles s
  | some x => Reaches machine s (exit sD l x)

theorem escape (l) : Settles (start l []) := by
  obtain ⟨hl, _, h, _, _⟩ := closed.wellFormed_spec 2
    (Mitm.wellFormed_of_check closed_check)
  have f : closed.classL (I :: l) < 1 := closed.classL_lt hl h _
  have g : closed.classL (I :: l) = 0 := by omega
  refine ⟨0, ?_⟩
  change closed.nonhalt (closed.classL (I :: l)) 1 0 0 = true
  rw [g]
  rfl

theorem pass_sound (w l) : Arrive (start l w) l (pass w) := by
  induction w using pass.induct generalizing l with
  | case1 w ih =>
    have g : Reaches machine (start l (O :: w)) (start (I :: l) w) :=
      ⟨1, by cases w <;> rfl⟩
    have h := ih (I :: l)
    rw [pass]
    cases e : pass w with
    | none => rw [e] at h; exact Rank.reaches_of_reaches g h
    | some x =>
      rw [e] at h
      exact g.trans (Reaches.trans h ⟨1, by cases l <;> rfl⟩)
  | case2 w ih =>
    have g : Reaches machine (start l (I :: O :: I :: w)) (start (I :: O :: I :: l) w) :=
      ⟨5, by cases w <;> rfl⟩
    have h := ih (I :: O :: I :: l)
    rw [pass]
    cases e : pass w with
    | none => rw [e] at h; exact Rank.reaches_of_reaches g h
    | some x =>
      rw [e] at h
      exact g.trans (Reaches.trans h ⟨3, by cases l <;> rfl⟩)
  | case3 => exact ⟨4, by cases l <;> rfl⟩
  | case4 w h0 h101 h11 =>
    match w with
    | [] => exact escape _
    | a :: w =>
      rcases bit a with rfl | rfl
      · exact (h0 _ rfl).elim
      · match w with
        | [] => exact ⟨3, rfl⟩
        | b :: w =>
          rcases bit b with rfl | rfl
          · match w with
            | [] => exact ⟨3, rfl⟩
            | c :: w =>
              rcases bit c with rfl | rfl
              · exact ⟨3, rfl⟩
              · exact (h101 _ rfl).elim
          · exact (h11 _ rfl).elim

end Decidability.M4N2.Narrow.N56
