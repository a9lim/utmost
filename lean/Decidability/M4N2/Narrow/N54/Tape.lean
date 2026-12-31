import Decidability.M4N2.Narrow.N54.Scan
import Utmost.Local
import Utmost.Sweep

/-!
# Realizing the right scans of #54

The two nonhalting tests recognize the right escape and a family
of growing words at A on a blank left end. Their soundness is
proved in `Glider.lean`.
-/

namespace Decidability.M4N2.Narrow.N54

open Utmost Out

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- Standard-format TM (4, 2): `0LB---_0LC1LA_1RD0LA_0RC0RD`. -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step O .L sB
  | 1, 0 => .step O .L sC
  | 1, 1 => .step I .L sA
  | 2, 0 => .step I .R sD
  | 2, 1 => .step O .L sA
  | 3, 0 => .step O .R sC
  | 3, 1 => .step O .R sD
  | _, _ => .halt

def stripe : Word → Bool
  | 1 :: 0 :: 0 :: 0 :: 0 :: w => stripe w
  | 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: _ => true
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  (q == sD && t.head == O && t.right.isEmpty) ||
  (q == sA && t.head == O && t.left.isEmpty && stripe t.right)

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (l w : Word) : Config 4 2 := .running q (Tape.atL l w)
def start (l w : Word) : Config 4 2 := .running sD (Tape.atR l w)
def front (w : Word) := enter sA [] w

def Arrive (s : Config 4 2) (l : Word) : Out → Prop
  | stop => Settles s
  | a x => Reaches machine s (enter sA l x)
  | b x => Reaches machine s (enter sB l (O :: x))
  | c x => Reaches machine s (enter sC l (Z x))

variable {s s' : Config 4 2} {l w x : Word} {u : Out}

theorem Arrive.before (p : Arrive s' l u) (h : Reaches machine s s') :
    Arrive s l u := by
  cases u with
  | stop => exact Rank.reaches_of_reaches h p
  | a | b | c => exact h.trans p

theorem Arrive.waitOne (p : Arrive s (I :: l) u) : Arrive s l (N54.waitOne u) := by
  cases u with
  | stop => exact p
  | a => exact Rank.reaches_of_reaches p ⟨1, rfl⟩
  | b | c => exact Reaches.trans p ⟨1, by cases l <;> rfl⟩

theorem Scan.sound (p : Scan w u) (l) : Arrive (start l w) l u := by
  induction p generalizing l with
  | nil => exact ⟨0, rfl⟩
  | zero => exact ⟨2, rfl⟩
  | base => exact ⟨3, by cases l <;> rfl⟩
  | @two w u _ h =>
    have e : Reaches machine (start l (Z w)) (start (I :: O :: l) w) :=
      ⟨2, by cases w <;> rfl⟩
    have g := ((h _).before e).waitOne
    cases u with
    | stop | a => exact g
    | b | c => exact Reaches.trans g ⟨1, by cases l <;> rfl⟩
  | @cut w _ h =>
    exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (h (O :: l))
  | @ia w _ _ h | @ib w _ _ h =>
    exact Reaches.trans ⟨1, by cases w <;> rfl⟩
      (Reaches.trans (h (O :: l)) ⟨1, by cases l <;> rfl⟩)
  | @ic w _ _ _ _ g h =>
    exact (h (I :: l)).waitOne.before (Reaches.trans ⟨1, by cases w <;> rfl⟩
      (Reaches.trans (g (O :: l)) ⟨1, rfl⟩))

end Decidability.M4N2.Narrow.N54
