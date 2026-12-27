import Utmost.CounterToWord.Sizes

/-!
# Placing the 17 fixed words and 16 controls

What a packet appends is, in order: the output of its first address, then 17
*fixed words* with a *control* after each of the first 16, then the output of
its second address. All lengths in this file are in multiples of `h`.

- `width j` is the length of fixed word `j`, and `start a j` is where it
  begins when the packet has displacement `a` and number 0: `base j` when all
  controls are short, plus one unit for every long control before it. Control
  `j` is long (2 units) when `j < 8 * a.code` and short (1 unit) otherwise.
- The bits of the next packets that this output must supply lie just after
  the grid points `8 * n + 4`; `covers_grid` says each grid point is strictly
  inside a fixed word. The address displaces the words by less than one unit
  and the samples of a packet span less than one unit, so the open intervals
  leave room for both.
- `weight j` is the number of letters of a tile of fixed word `j`, and
  `stripPrice j` is the number of letters of word `j` and its control, in
  multiples of `g`; they sum to `1760 = 110 * 16` (`fixed_cost`).

These are finite checks, independent of the alphabet and of the table.

Port of `UTMs/Binary14/Schedule.lean` in `haskallcurry/UTMs`.
-/

namespace Utmost

namespace CounterQueue

open List

/-- Where each fixed word begins when all controls are short, counting the
    unit of the first address. Entry 17 is the cut just after the last
    word. -/
def base (j : Nat) : Nat :=
  [1, 9, 17, 30, 38, 42, 49, 57, 65, 73, 81, 94, 102, 106, 113, 121, 129, 134][j]?.getD 0

/-- The length of fixed word `j`. -/
def width (j : Nat) : Nat :=
  [7, 7, 12, 7, 3, 6, 7, 7, 7, 7, 12, 7, 3, 6, 7, 7, 5][j]?.getD 0

/-- Where fixed word `j` begins for a packet of displacement `a`. -/
def start (a : Shift) (j : Nat) : Nat := base j + min j (8 * a.code)

/-- The bit at control `j`: `false` on the first `8 * a.code` controls. -/
def control (a : Shift) (j : Nat) : Bool := decide (8 * a.code ≤ j)

/-- The length of what control `j` appends. -/
def controlLen (a : Shift) (j : Nat) : Nat :=
  if j < 16 then (if control a j then 1 else 2) else 0

/-- The fixed words whose tiles have 12 letters. -/
def exceptional (j : Nat) : Bool := j == 0 || j == 1 || j == 4

/-- The number of letters of a tile of fixed word `j`. -/
def weight (j : Nat) : Nat := if exceptional j then 12 else 13

theorem start_zero (a : Shift) : start a 0 = 1 := by cases a <;> decide

theorem start_end (a : Shift) : start a 17 = 134 + 8 * a.code := by cases a <;> decide

theorem start_next (a : Shift) {j : Nat} (hj : j < 17) :
    start a (j + 1) = start a j + width j + controlLen a j := by
  have h : ∀ i : Fin 17, start a (i.val + 1) =
      start a i.val + width i.val + controlLen a i.val := by cases a <;> decide
  exact h ⟨j, hj⟩

theorem start_pos (a : Shift) {j : Nat} (hj : j ≤ 17) : 0 < start a j := by
  have h : ∀ i : Fin 18, 0 < start a i.val := by cases a <;> decide
  exact h ⟨j, Nat.lt_succ_of_le hj⟩

/-- Every grid point lies strictly inside one fixed word. -/
theorem covers_grid (a : Shift) {n : Nat} (hn : n < 17 + a.code) :
    ∃ j : Fin 17, start a j.val < 8 * n + 4 ∧ 8 * n + 4 < start a j.val + width j.val := by
  have h : ∀ k : Fin 19, k.val < 17 + a.code →
      ∃ j : Fin 17, start a j.val < 8 * k.val + 4 ∧
        8 * k.val + 4 < start a j.val + width j.val := by
    cases a <;> decide
  exact h ⟨n, by have := a.bound; omega⟩ hn

/-- The grid point of the `t`-th appended packet when the counter is `q`. -/
def grid (q t : Nat) : Nat := 17 + 18 * t - q

theorem grid_lt {a : Shift} {q t : Nat} (ht : t < countOut q a) :
    grid q t < 17 + a.code := by
  unfold grid countOut at *
  omega

theorem grid_eq {q : Nat} (hq : q < 18) (t : Nat) :
    q * 8 + (8 * grid q t + 4) = 144 * t + 140 := by unfold grid; omega

/-- The number of letters of fixed word `j` and its control, in multiples of
    `g`. -/
def stripPrice (j : Nat) : Nat := width j * weight j + if j < 16 then 16 else 0

theorem fixed_cost : ((range 17).map stripPrice).sum = 1760 := by decide

end CounterQueue

end Utmost
