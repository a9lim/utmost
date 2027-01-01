import Decidability.M4N2.Few2.F8.Scan

/-!
# A second reduction of #8, scanning to the left

G starts in C reading the nearest cell of a finite left word.
A return tag specifies the state over the cell just beyond it.
The two possible returns preserve length. Under either tag the
rightmost changed digit of this word (last in list order) goes
from one to zero.
-/

namespace Decidability.M4N2.Few2.F8

abbrev X (w : Word) := O :: I :: O :: w
abbrev Y (w : Word) := I :: O :: I :: w
abbrev Z (w : Word) := O :: I :: I :: w

inductive Tag where
  | b (x : Word)
  | d (x : Word)
  | halt
  deriving DecidableEq, Repr

open Tag

inductive G : Word → Tag → Prop where
  | nil : G [] halt
  | zero : G [O] halt
  | zeros : G (O :: O :: w) halt
  | short : G [O,I] halt
  | hit : G (Z w) (d (X w))
  | skip : G w halt → G (X w) halt
  | onB : G w (b x) → G (X w) (d (X x))
  | onD : G w (d x) → G (X w) (b (Y x))
  | end1 : G w halt → G (I :: w) halt
  | pass : G w (d x) → G (I :: w) (d (I :: x))
  | cut : G w (b x) → G x halt → G (I :: w) halt
  | backB : G w (b x) → G x (b y) → G (I :: w) (d (O :: y))
  | backD : G w (b x) → G x (d y) → G (I :: w) (b (I :: y))

def bits : Word → Nat
  | [] => 0
  | i :: w => 2 * bits w + i.val

def Falls (w x : Word) : Prop := x.length = w.length ∧ bits x < bits w

variable {w x y : Word} {r : Tag}

theorem Falls.cons (h : Falls w x) (i j) : Falls (i :: w) (j :: x) := by
  obtain ⟨hl, hb⟩ := h
  exact ⟨congrArg Nat.succ hl, by simp only [bits]; omega⟩

theorem Falls.trans (h : Falls w x) (g : Falls x y) : Falls w y :=
  ⟨g.1.trans h.1,Nat.lt_trans g.2 h.2⟩

def BoundG (w : Word) : Tag → Prop
  | halt => True
  | b x | d x => Falls w x

theorem G.falls (p : G w r) : BoundG w r := by
  induction p with
  | nil | zero | zeros | short | skip | end1 | cut => trivial
  | @hit v =>
    have h : Falls (I :: v) (O :: v) := ⟨rfl, Nat.lt_succ_self _⟩
    exact (h.cons I I).cons O O
  | onB _ ih | onD _ ih => exact Falls.cons (Falls.cons (Falls.cons ih _ _) _ _) _ _
  | pass _ ih => exact Falls.cons ih _ _
  | backB _ _ ih jh | backD _ _ ih jh => exact Falls.cons (Falls.trans ih jh) _ _

def turn : Tag → Tag
  | halt => halt
  | b x => d (X x)
  | d x => b (Y x)

def back : Tag → Tag
  | halt => halt
  | b y => d (O :: y)
  | d y => b (I :: y)

def runG : Nat → Word → Tag
  | 0, _ | _, [] => halt
  | n+1, i :: w =>
    if i = I then
      match runG n w with
      | halt => halt
      | d x => d (I :: x)
      | b x => back (runG n x)
    else
      match w with
      | j :: k :: v =>
        if j = O then halt else if k = I then d (X v) else turn (runG n v)
      | _ => halt

theorem runG_sound (n : Nat) (w : Word) (le : w.length ≤ n) : G w (runG n w) := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact .nil
    | cons => exact False.elim (Nat.not_succ_le_zero _ le)
  | succ n ih =>
    match w with
    | [] => exact .nil
    | i :: w =>
      have l := Nat.le_of_succ_le_succ le
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact .zero
        | j :: v =>
          rcases bit j with rfl | rfl
          · cases v <;> exact .zeros
          match v with
          | [] => exact .short
          | k :: v =>
            rcases bit k with rfl | rfl
            · change G (X v) (turn (runG n v))
              have g := ih v (by simp only [List.length_cons] at l; omega)
              cases e : runG n v <;> rw [e] at g
              all_goals first | exact .skip g | exact .onB g | exact .onD g
            · exact .hit
      · simp only [runG, if_true]
        have g := ih w l
        cases e : runG n w <;> rw [e] at g
        · rename_i x
          change G (I :: w) (back (runG n x))
          have le' : x.length ≤ n := Nat.le_trans (Nat.le_of_eq g.falls.1) l
          have f := ih x le'
          cases e' : runG n x <;> rw [e'] at f
          · exact .backB g f
          · exact .backD g f
          · exact .cut g f
        · exact .pass g
        · exact .end1 g

end Decidability.M4N2.Few2.F8
