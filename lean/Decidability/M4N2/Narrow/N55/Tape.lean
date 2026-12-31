import Decidability.M4N2.Narrow.N55.Pass
import Utmost.Exempt
import Utmost.Sweep
import Utmost.Cell

/-!
# Realizing the left pass of #55

A on the first cell of w has a 1 immediately to its right.
The return includes crossing this 1 into D. The operation f
keeps precisely the word left behind up to that point.
-/

namespace Decidability.M4N2.Narrow.N55

open Utmost

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- Standard-format TM (4, 2): `1LA0LB_0LC0RD_0RA---_0RB1RD`. -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step I .L sA
  | 0, 1 => .step O .L sB
  | 1, 0 => .step O .L sC
  | 1, 1 => .step O .R sD
  | 2, 0 => .step O .R sA
  | 3, 0 => .step O .R sB
  | 3, 1 => .step I .R sD
  | _, _ => .halt

theorem code_eq : machine.code = 3746275617 := by decide +kernel

/-- A on a blank with only blanks to the left. -/
def closed : Mitm := Mitm.ofTables 4 2 2 1 [0, 1, 1, 1] [0, 0] 1

theorem closed_check : closed.check machine = true := by decide +kernel

abbrev Settles (s) := Rank.Reaches machine (Rank.settled closed) s

def enter (q : Fin 4) (w r : Word) : Config 4 2 := .running q (Tape.atR w r)
def start (w r : Word) : Config 4 2 := .running sA (Tape.atL w (I :: r))

def Arrive (s : Config 4 2) (r : Word) : Input → Prop
  | none => Settles s
  | some x => Reaches machine s (enter sD x r)

theorem escape (r) : Settles (start [] r) := by
  obtain ⟨_, hr, _, h, _, _⟩ := closed.wellFormed_spec 2
    (Mitm.wellFormed_of_check closed_check)
  have f : closed.classR (I :: r) < 1 := closed.classR_lt hr h _
  have g : closed.classR (I :: r) = 0 := by omega
  refine ⟨0, ?_⟩
  change closed.nonhalt 0 0 0 (closed.classR (I :: r)) = true
  rw [g]
  rfl

theorem pass_sound (w r) : Arrive (start w r) r (pass w) := by
  induction w using pass.induct generalizing r with
  | case1 w ih =>
    have g : Reaches machine (start (O :: w) r) (start w (I :: r)) :=
      ⟨1, by cases w <;> rfl⟩
    have h := ih (I :: r)
    rw [pass]
    cases e : pass w with
    | none => rw [e] at h; exact Rank.reaches_of_reaches g h
    | some x =>
      rw [e] at h
      exact g.trans (Reaches.trans h ⟨1, by cases r <;> rfl⟩)
  | case2 w ih =>
    have g : Reaches machine (start (I :: O :: O :: w) r) (start w (I :: O :: I :: r)) :=
      ⟨5, by cases w <;> rfl⟩
    have h := ih (I :: O :: I :: r)
    rw [pass]
    cases e : pass w with
    | none => rw [e] at h; exact Rank.reaches_of_reaches g h
    | some x =>
      rw [e] at h
      exact g.trans (Reaches.trans h ⟨3, by cases r <;> rfl⟩)
  | case3 => exact ⟨4, by cases r <;> rfl⟩
  | case4 w a b c =>
    rw [pass] <;> first | exact a | exact b | exact c | skip
    match w with
    | [] => exact escape _
    | j :: w =>
      rcases bit j with rfl | rfl
      · exact (a _ rfl).elim
      · match w with
        | [] => exact Rank.reaches_of_reaches ⟨5, rfl⟩ (escape (I :: O :: I :: r))
        | k :: w =>
          rcases bit k with rfl | rfl
          · match w with
            | [] => exact Rank.reaches_of_reaches ⟨5, rfl⟩ (escape (I :: O :: I :: r))
            | l :: w =>
              rcases bit l with rfl | rfl
              · exact (b _ rfl).elim
              · exact ⟨3, rfl⟩
          · exact (c _ rfl).elim

end Decidability.M4N2.Narrow.N55
