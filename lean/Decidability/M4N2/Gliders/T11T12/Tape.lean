import Utmost.Local
import Utmost.Sweep
import Decidability.M4N2.Gliders.T11T12.Check

/-!
# Tape identities for two gliders

T11 is `0LB---_0LC0RC_0RD1LA_1RB0RB` and T12 is `0LB---_0LC0RC_0RD1LA_1RB0RD`.
The parameter tail selects T12. Only D on 1 differs. G starts
in B with 10 pending on the left. J uses the target of D on 1
with a single 0 pending. Left and right words are nearest first.
-/

namespace Decidability.M4N2.Gliders.T11T12

def machine (tail : Bool) : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step 0 .R (if tail then 3 else 1)
  | _, _ => .halt

open Utmost Letter

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev X (w : Word) := O :: w
abbrev Y (w : Word) := O :: I :: w
abbrev P (w : Word) := O :: I :: O :: w
abbrev H (w : Word) := I :: O :: w

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def attach : Stack → Word → Word
  | [], l => l
  | s :: w, l => X (attach w l)
  | u :: w, l => P (attach w l)

inductive Tag where
  | b | c

open Tag

def F (w l : Word) : Config 4 2 := .running 1 (Tape.atR l w)
def G (w l : Word) := F w (H l)
def J (tail : Bool) (w l : Word) : Config 4 2 :=
  .running (if tail then 3 else 1) (Tape.atR (X l) w)

def out : Tag → Word → Word → Config 4 2
  | b, x, l => .running 1 (Tape.atL l (Y x))
  | c, x, l => .running 2 (Tape.atL l (X x))

def wall (w l) := out b [O] (attach w l)

variable (d : Bool)

theorem j0 (w l) : Reaches (machine d) (J d (X w) l) (G w l) :=
  by cases d
     · exact ⟨3, by cases w <;> rfl⟩
     · exact ⟨1, by cases w <;> rfl⟩

theorem g0 (w l) : Reaches (machine d) (G (X w) l) (out b (X w) l) :=
  ⟨3, by cases l <;> rfl⟩
theorem g100 (w l) : Reaches (machine d) (G (I :: O :: O :: w) l) (G w (P l)) :=
  ⟨3, by cases w <;> rfl⟩
theorem g101 (w l) : Reaches (machine d) (G (I :: O :: I :: w) l)
    (J d w (X (P l))) := ⟨3, by cases w <;> rfl⟩
theorem g11 (w l) : Reaches (machine d) (G (I :: I :: w) l)
    (J d w (X (X (X l)))) := ⟨6, by cases w <;> rfl⟩

theorem bS (x l) : Reaches (machine d) (out b x (X l)) (out c (Y x) l) :=
  ⟨1, by cases l <;> rfl⟩
theorem cS (x l) : Reaches (machine d) (out c (X x) (X l)) (out b (X x) l) :=
  ⟨5, by cases l <;> rfl⟩
theorem bU (x l) : Reaches (machine d) (out b x (P l)) (out b (X (Y x)) l) :=
  ⟨3, by cases l <;> rfl⟩
theorem cU (x l) : Reaches (machine d) (out c (X x) (P l))
    (J d (X x) (X (X (X l)))) := ⟨8, rfl⟩
theorem bOne (x l) : Reaches (machine d) (out b x (I :: l))
    (J d x (X (X l))) := ⟨3, by cases x <;> rfl⟩

theorem bV (x l) : Reaches (machine d) (out b x (X (P l)))
    (J d (Y x) (X (X (X l)))) := (bS d _ _).trans (cU d _ _)
theorem cV (x l) : Reaches (machine d) (out c (X x) (X (P l)))
    (out b (X (Y (X x))) l) := (cS d _ _).trans (bU d _ _)

theorem yy (x l) : Reaches (machine d) (J d (Y (Y x)) l)
    (J d x (X (P l))) := (j0 d _ _).trans (g101 d _ _)
theorem yx (x l) : Reaches (machine d) (J d (Y (X (X x))) l)
    (G x (P l)) := (j0 d _ _).trans (g100 d _ _)

end Decidability.M4N2.Gliders.T11T12
