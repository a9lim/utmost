/-!
# A rank for the left scans of #27

Count odd-length runs after dropping the leading zeros. Peeling a
pair of 1s leaves the parity of that run unchanged. If it exposes
zeros, their parity still has to be counted.
-/

namespace Decidability.M4N2.Narrow.N27

abbrev Word := List (Fin 2)
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
def Z (w : Word) := O :: O :: w
def P (w : Word) := I :: I :: w
def T (w : Word) := O :: Z w

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def odd : Word → Nat
  | [] => 0
  | i :: w => if i = O then 1 - odd w else 0

theorem odd_le (w) : odd w ≤ 1 := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons i w =>
    rcases bit i with rfl | rfl
    · exact Nat.sub_le 1 _
    · exact Nat.zero_le _

theorem odd_O (w) : odd (O :: w) = 1 - odd w := by rw [odd, if_pos rfl]
theorem odd_P (w) : odd (P w) = 0 := rfl
theorem odd_Z (w) : odd (Z w) = odd w := by
  rw [Z, odd_O, odd_O]
  have := odd_le w
  omega

def cost : Word → Nat
  | [] => 0
  | [i] => i.val
  | i :: j :: w =>
    if i = O then cost (j :: w)
    else if j = O then cost w + 1 + odd (O :: w)
    else cost w + odd w

theorem cost_O (w) : cost (O :: w) = cost w := by cases w <;> rfl
theorem cost_Z (w) : cost (Z w) = cost w := by rw [Z, cost_O, cost_O]
theorem cost_T (w) : cost (T w) = cost w := by rw [T, cost_O, cost_Z]
theorem cost_P (w) : cost (P w) = cost w + odd w := rfl
theorem cost_P_I (w) : cost (P (I :: w)) = cost (I :: w) := rfl
theorem cost_IO (w) : cost (I :: O :: w) = cost w + 1 + odd (O :: w) := rfl

inductive Out where
  | stop
  | c (x : Word)
  | d (x : Word)

open Out

def turn : Out → Out
  | stop => stop
  | d x => c x
  | c x => d (Z x)

end Decidability.M4N2.Narrow.N27
