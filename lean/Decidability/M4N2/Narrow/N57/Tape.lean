import Decidability.M4N2.Narrow.N57.Invariant
import Utmost.Local
import Utmost.Sweep
import Utmost.Cell

/-!
# Realizing the passes on #57

Enter C on a 1 with a 1 waiting on the right. A successful
pass returns across the waiting 1 in B. Include just the cells
to the left of the first 1 in the input and output words.
-/

namespace Decidability.M4N2.Narrow.N57

open Utmost Mode

/-- Standard-format TM (4, 2): `0LB---_1LC1RB_0RD0LD_1LA0RB`. -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step O .L 1
  | 1, 0 => .step I .L 2
  | 1, 1 => .step I .R 1
  | 2, 0 => .step O .R 3
  | 2, 1 => .step O .L 3
  | 3, 0 => .step I .L 0
  | 3, 1 => .step O .R 1
  | _, _ => .halt

theorem code_eq : machine.code = 837505686 := by decide +kernel

def safe : Word → Bool
  | [] => false
  | 0 :: _ => true
  | 1 :: w => infinite w

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  (q == 1 && t.head == O && t.right.isEmpty && safe t.left) ||
  (q == 2 && t.head == I && t.left == [O,O,O] && t.right.head? == some I)

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (w r : Word) : Config 4 2 := .running q (Tape.atR w r)
def front (w) := enter 1 w []
def start (w r : Word) : Config 4 2 := .running 2 ⟨w, I, I :: r⟩

def Arrive (s : Config 4 2) (r : Word) : Out → Prop
  | none => Settles s
  | some x => Reaches machine s (enter 1 (I :: x) r)

def G (w : Word) (x : Out) := ∀ r, Arrive (start w r) r x

def Next : Out → Out → Prop
  | none, y => y = none
  | some x, y => G x y

def Twice (w : Word) (y : Out) := ∃ x, G w x ∧ Next x y

def Spec : Mode → Word → Out → Prop
  | g, w, x => G w x
  | l, w, x => G (O :: O :: O :: w) (put [I] x)
  | p, w, x => Twice w x

variable {w : Word} {x y : Out}

theorem gNil : G [] none := fun _ => ⟨11, rfl⟩
theorem gO : G [O] none := fun _ => ⟨11, rfl⟩
theorem gOO : G [O,O] none := fun _ => ⟨11, rfl⟩
theorem gOOO : G [O,O,O] none := fun _ => ⟨0, rfl⟩
theorem gOI : G (O :: I :: w) none := fun _ => ⟨3, rfl⟩
theorem gI : G (I :: w) (some (O :: O :: w)) := fun r => ⟨6, by cases r <;> rfl⟩

theorem G.pair (d : G w x) : G (O :: O :: I :: w) (put [I,O,O] x) := by
  intro r
  have a : Reaches machine (start (O :: O :: I :: w) r) (start w (I :: O :: I :: r)) :=
    ⟨5, rfl⟩
  cases x with
  | none => exact Rank.reaches_of_reaches a (d _)
  | some v => exact (a.trans (d _)).trans ⟨9, by cases r <;> rfl⟩

theorem G.more (d : G (O :: O :: O :: w) x) :
    G (O :: O :: O :: O :: w) (put [I] x) := by
  intro r
  have a : Reaches machine (start (O :: O :: O :: O :: w) r)
      (start (O :: O :: O :: w) (I :: r)) := ⟨11, rfl⟩
  cases x with
  | none => exact Rank.reaches_of_reaches a (d _)
  | some v => exact (a.trans (d _)).trans ⟨1, by cases r <;> rfl⟩

theorem Twice.before (d : Twice w y) :
    G (O :: O :: O :: I :: w) (put [I] (put [O,O] y)) := by
  obtain ⟨x, e, f⟩ := d
  intro r
  have a : Reaches machine (start (O :: O :: O :: I :: w) r)
      (start w (O :: I :: O :: I :: r)) := ⟨4, rfl⟩
  cases x with
  | none =>
    change y = none at f
    subst y
    exact Rank.reaches_of_reaches a (e _)
  | some x =>
    change G x y at f
    have b : Reaches machine (start (O :: O :: O :: I :: w) r) (start x (I :: O :: I :: r)) :=
      (a.trans (e _)).trans ⟨1, rfl⟩
    cases y with
    | none => exact Rank.reaches_of_reaches b (f _)
    | some z => exact (b.trans (f _)).trans ⟨9, by cases r <;> rfl⟩

theorem realize {m} (e : Eval m w x) : Spec m w x := by
  induction e with
  | gNil => exact gNil
  | gO => exact gO
  | gOO => exact gOO
  | gOI => exact gOI
  | gI => exact gI
  | gOOI _ ih => exact G.pair ih
  | gOOO _ ih => exact ih
  | lNil => exact gOOO
  | lO _ ih => exact G.more ih
  | lI _ ih => exact Twice.before ih
  | pNil => exact ⟨_, gNil, rfl⟩
  | pO => exact ⟨_, gO, rfl⟩
  | pI => exact ⟨_, gI, gOO⟩
  | pOO => exact ⟨_, gOO, rfl⟩
  | pOI => exact ⟨_, gOI, rfl⟩
  | pII _ ih => exact ⟨_, gI, G.pair ih⟩
  | pIO _ ih => exact ⟨_, gI, ih⟩
  | @pOOI w x _ ih =>
    refine ⟨_, G.pair ih, ?_⟩
    cases x with
    | none => rfl
    | some _ => exact gI
  | @pOOO w x _ ih =>
    refine ⟨_, ih, ?_⟩
    cases x with
    | none => rfl
    | some _ => exact gI

end Decidability.M4N2.Narrow.N57
