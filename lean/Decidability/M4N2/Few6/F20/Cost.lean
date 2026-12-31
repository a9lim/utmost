/-!
# The two parity classes for #20 (M2)

Use the left word nearest cell first. X is 1 and Y is 01. A scan
in D can also leave 01 or 1 pending on the right, the modes j and h.
The color of a word is the parity of its initial run of ones.

The credit table gives a lower bound for the drop from the cost of
a request (including the mode) to that of the returned payload.
-/

namespace Decidability.M4N2.Few6.F20

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev X (w : Word) : Word := I :: w
abbrev Y (w : Word) : Word := O :: I :: w
abbrev E (w : Word) := Y (X (Y w))
abbrev L (w : Word) := X (X (X (Y w)))

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Mode where
  | f
  | j
  | h

inductive Exit where
  | c
  | b
  | d

open Mode Exit

def odd : Word → Bool
  | [] => false
  | i :: w => if i = I then !odd w else false

def cost : Word → Nat
  | [] => 0
  | [i] => if i = I then 2 else 0
  | i :: k :: w =>
    if i = I then cost (k :: w) + (if odd (k :: w) then 3 else 2)
    else if k = I then cost w + (if odd w then 0 else 5)
    else cost (k :: w)

theorem odd_X (w) : odd (X w) = !odd w := by rfl
theorem odd_Y (w) : odd (Y w) = false := by rfl
theorem odd_O (w) : odd (O :: w) = false := by rfl

theorem cost_X (w) : cost (X w) = cost w + (if odd w then 3 else 2) := by
  cases w <;> rfl

theorem cost_Y (w) : cost (Y w) = cost w + (if odd w then 0 else 5) := by rfl

theorem cost_OO (w) : cost (O :: O :: w) = cost (O :: w) := by rfl

def fee : Mode → Bool → Nat
  | f, _ => 0
  | j, false => 3
  | h, false => 4
  | _, true => 2

def row (ee eo oe oo : Nat) (i o : Bool) : Nat :=
  if i then (if o then oo else oe) else (if o then eo else ee)

def credit : Mode → Exit → Bool → Bool → Nat
  | f, c => row 5 0 10 5
  | f, b => row 13 8 7 2
  | f, d => row 10 5 12 7
  | j, c => row 3 3 4 2
  | j, b => row 11 6 12 7
  | j, d => row 8 3 9 7
  | h, c => row 1 4 4 7
  | h, b => row 9 4 9 4
  | h, d => row 6 4 9 4

def fuel (m : Mode) (w : Word) := cost w + fee m (odd w)

def Bound (m : Mode) (w : Word) (q : Exit) (x : Word) :=
  cost x + credit m q (odd w) (odd x) ≤ fuel m w

/-- At the right boundary D on the blank followed by 1101x
starts the request f(E x). -/
def wall (x : Word) := cost x + (if odd x then 0 else 3)

theorem wall_lt {x y} (p : Bound f (E x) d y) : wall y < wall x := by
  unfold Bound fuel at p
  unfold wall
  change cost y + credit f d false (odd y) ≤ cost (Y (X (Y x))) + 0 at p
  rw [cost_Y, cost_X, cost_Y] at p
  change cost y + row 10 5 12 7 false (odd y) ≤
    cost x + (if odd x then 0 else 5) + 2 + 0 + 0 at p
  cases hx : odd x <;> cases hy : odd y <;>
    simp only [hx, hy, row, Bool.false_eq_true, ↓reduceIte] at p ⊢ <;> omega

end Decidability.M4N2.Few6.F20
