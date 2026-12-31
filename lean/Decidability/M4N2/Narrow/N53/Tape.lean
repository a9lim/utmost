import Decidability.M4N2.Narrow.N53.Cover
import Utmost.Local
import Utmost.Sweep
import Utmost.Cell

/-!
# Realizing the five operations on #53

T starts at B on 1, R at A on 0, and F at B with a 1
waiting on the right. All successful returns are in D.
The operations U and K are T with one and two zeros
prepended to the input.
-/

namespace Decidability.M4N2.Narrow.N53

open Utmost

/-- Standard-format TM (4, 2): `0LB---_0RC0LC_1LA0RD_1LB1RD`. -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step O .L 1
  | 1, 0 => .step O .R 2
  | 1, 1 => .step O .L 2
  | 2, 0 => .step I .L 0
  | 2, 1 => .step O .R 3
  | 3, 0 => .step I .L 1
  | 3, 1 => .step I .R 3
  | _, _ => .halt

theorem code_eq : machine.code = 830913623 := by decide +kernel

def safe : Word → Bool
  | [] => false
  | 0 :: _ => true
  | 1 :: v => wall.isPrefixOf v

def escape (q : Fin 4) (t : Tape 2) : Bool :=
  t.head == O && ((q == 0 && t.left.isEmpty) ||
    (q == 3 && t.right.isEmpty && safe t.left))

abbrev Settles (s) := Rank.Reaches machine (stopAt escape) s

def enter (w b : Word) : Config 4 2 := .running 3 (Tape.atR w b)
def main (w b : Word) : Config 4 2 := .running 1 ⟨w, I, b⟩
def aux (w b : Word) : Config 4 2 := .running 0 ⟨w, O, b⟩
def wait (w b : Word) : Config 4 2 := .running 1 (Tape.atL w (I :: b))

def Pass (s : Word → Word → Config 4 2) (w x : Word) : Prop :=
  ∀ b, Reaches machine (s w b) (enter x b)

def Action : Op → Word → Word → Prop
  | .t => Pass main
  | .u => fun w => Pass main (O :: w)
  | .k => fun w => Pass main (O :: O :: w)
  | .r => Pass aux
  | .f => Pass wait

def Actions : Stack → Word → Word → Prop
  | [] => fun w x => w = x
  | o :: s => fun w x => ∃ y, Action o w y ∧ Actions s y x

variable {w x y z : Word}

theorem tI : Pass main (I :: w) (O :: O :: w) :=
  fun b => ⟨5, by cases b <;> rfl⟩

theorem fO : Pass wait (O :: w) (O :: O :: w) :=
  fun b => ⟨2, by cases b <;> rfl⟩

theorem fI (h : Pass main w x) : Pass wait (I :: w) (I :: x) :=
  fun b => (h (I :: b)).trans ⟨1, by cases b <;> rfl⟩

theorem more (w b) : Reaches machine (aux (O :: w) b) (aux w (I :: b)) := ⟨3, rfl⟩

theorem rO (h : Pass aux w x) : Pass aux (O :: w) (I :: x) :=
  fun b => ((more w b).trans (h _)).trans ⟨1, by cases b <;> rfl⟩

theorem launch (x b) : Reaches machine (enter x (O :: b)) (wait x b) :=
  ⟨1, by cases x <;> rfl⟩

theorem rI (h : Pass main w x) (g : Pass wait x y) : Pass aux (I :: w) y := by
  intro b
  have a : Reaches machine (aux (I :: w) b) (main w (O :: b)) := ⟨1, rfl⟩
  exact ((a.trans (h _)).trans (launch _ _)).trans (g _)

theorem toAux (w b) :
    Reaches machine (main (O :: O :: w) b) (aux w (I :: O :: b)) := ⟨2, rfl⟩

theorem toMain (x b) :
    Reaches machine (enter x (I :: O :: b)) (main x (I :: b)) := ⟨2, rfl⟩

theorem tPair (h : Pass aux w x) (g : Pass main x y) :
    Pass main (O :: O :: w) (I :: y) := by
  intro b
  exact ((((toAux w b).trans (h _)).trans (toMain _ _)).trans (g _)).trans
    ⟨1, by cases b <;> rfl⟩

theorem rule_sound {o i v s} (a : rule o i = some (v, s)) (e : Actions s w x) :
    Action o (i :: w) (v ++ x) := by
  cases o <;> rcases bit i with rfl | rfl <;> cases a
  · obtain ⟨y, h, rfl : y = x⟩ := e
    exact h
  · change w = x at e
    exact e ▸ tI
  · obtain ⟨y, h, rfl : y = x⟩ := e
    exact h
  · obtain ⟨y, h, rfl : y = x⟩ := e
    exact tPair (rO h) tI
  · obtain ⟨_, h, _, b, y, d, rfl : y = x⟩ := e
    exact tPair (rI h b) d
  · obtain ⟨y, h, rfl : y = x⟩ := e
    exact rO h
  · obtain ⟨_, h, y, b, rfl : y = x⟩ := e
    exact rI h b
  · change w = x at e
    exact e ▸ fO
  · obtain ⟨y, h, rfl : y = x⟩ := e
    exact fI h

theorem Eval.actions {s} (e : Eval s w x) : Actions s w x := by
  induction e with
  | nil => rfl
  | step a _ _ ih ih' => exact ⟨_, rule_sound a ih, ih'⟩

theorem Eval.tape (e : Eval [.t] w x) : Pass main w x := by
  obtain ⟨y, h, g⟩ := e.actions
  change y = x at g
  exact g ▸ h

end Decidability.M4N2.Narrow.N53
