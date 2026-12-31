import Decidability.M4N2.Few6.F20.Cost

/-!
# Decrease along the four kinds of call

In each frame first run f on the suffix w. A return in C or B
finishes the frame directly. On a D return with payload x make
one more call, on E x or L x. The table pays for that call and
also for the final return to the parent.
-/

namespace Decidability.M4N2.Few6.F20

open Mode Exit

inductive Frame where
  | x
  | yx
  | wait01
  | wait1

namespace Frame

def mode : Frame → Mode
  | x | yx => f
  | wait01 => j
  | wait1 => h

def word : Frame → Word → Word
  | x, w => X w
  | yx, w => Y (X w)
  | _, w => w

def retry : Frame → Mode
  | x | wait1 => f
  | yx => j
  | wait01 => h

def input : Frame → Word → Word
  | wait1, v => L v
  | _, v => E v

def cExit : Frame → Exit
  | x => b
  | wait01 => d
  | _ => c

def cWord : Frame → Word → Word
  | yx, v => X (Y v)
  | wait1, v => X v
  | _, v => v

def bExit : Frame → Exit
  | x | wait01 => c
  | _ => d

def bWord : Frame → Word → Word
  | wait01, v => X (Y v)
  | wait1, v => v
  | _, v => Y v

theorem first_lt (a : Frame) (w) : fuel f w < fuel a.mode (a.word w) := by
  cases a <;> cases hw : odd w <;>
    simp [mode, word, fuel, cost_X, cost_Y, odd_X, odd_Y, hw, fee] <;> omega

theorem base : Bound f (Y []) c (X []) := by unfold Bound; decide +kernel

theorem leaf (w : Word) : Bound f (Y (O :: w)) c (X w) := by
  cases w with
  | nil => unfold Bound; decide +kernel
  | cons i w =>
    rcases bit i with rfl | rfl
    · simp [Bound, fuel, cost_X, cost_Y, cost_OO, odd_X, odd_O, credit, row, fee]
    · change Bound f (Y (Y w)) c (X (X w))
      cases hw : odd w <;>
        simp [Bound, fuel, cost_X, cost_Y, odd_X, odd_Y, credit, row, fee, hw] <;> omega

theorem b_bound (a : Frame) {w v} (p : Bound f w b v) :
    Bound a.mode (a.word w) a.bExit (a.bWord v) := by
  cases a <;> cases hw : odd w <;> cases hv : odd v <;>
    simp [Bound, fuel, mode, word, bExit, bWord, cost_X, cost_Y, odd_X, odd_Y,
      hw, hv, credit, row, fee] at p ⊢ <;> omega

theorem c_bound (a : Frame) {w v} (p : Bound f w c v) :
    Bound a.mode (a.word w) a.cExit (a.cWord v) := by
  cases a <;> cases hw : odd w <;> cases hv : odd v <;>
    simp [Bound, fuel, mode, word, cExit, cWord, cost_X, cost_Y, odd_X, odd_Y,
      hw, hv, credit, row, fee] at p ⊢ <;> omega

theorem retry_lt (a : Frame) {w v} (p : Bound f w d v) :
    fuel a.retry (a.input v) < fuel a.mode (a.word w) := by
  cases a <;> cases hw : odd w <;> cases hv : odd v <;>
    simp [Bound, fuel, mode, word, retry, input, E, L, cost_X, cost_Y, odd_X, odd_Y,
      hw, hv, credit, row, fee] at p ⊢ <;> omega

theorem retry_bound (a : Frame) {w v q y} (p : Bound f w d v)
    (r : Bound a.retry (a.input v) q y) : Bound a.mode (a.word w) q y := by
  cases a <;> cases q <;> cases hw : odd w <;> cases hv : odd v <;> cases hy : odd y <;>
    simp [Bound, fuel, mode, word, retry, input, E, L, cost_X, cost_Y, odd_X, odd_Y,
      hw, hv, hy, credit, row, fee] at p r ⊢ <;> omega

end Frame

end Decidability.M4N2.Few6.F20
