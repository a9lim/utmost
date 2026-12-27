import Utmost.CounterToWord.Lookup

/-!
# Printing a requested bit in a tile of constant size

A tile is a word of 12 or 13 letters that appends 16 bits on a `1`, the first
of them freely chosen: four `1`s and eight `0`s in fixed words 0, 1 and 4,
three `1`s and ten `0`s in the others, with the `1`s or the `0`s first. This
separates the layout of the lookup table from the cost of the program.

`T.waveInst j` is the site of fixed word `j`: `width j * g` tiles, the `k`-th
with first bit `T.lookup j k`. `T.wave j` is what it appends on a `1`, of
length `width j * h` (`wave_length`), and its bit at `16 * k` is
`T.lookup j k` (`wave_at`).

Port of `UTMs/Binary14/Tiles.lean` in `haskallcurry/UTMs`.
-/

namespace Utmost

namespace CounterQueue

open List WordQueue

theorem split_flat {β : Type} (f : Nat → List β) {k n : Nat} (hk : k < n) :
    ∃ ys, (range n).flatMap f = (range k).flatMap f ++ (f k ++ ys) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hm, range_add, range_succ, flatMap_append, flatMap_append, flatMap_singleton,
    append_assoc]
  exact ⟨_, rfl⟩

theorem get_inside {β : Type} {xs ys zs : List β} {i j : Nat} (hi : i < ys.length)
    (hj : j = xs.length + i) : (xs ++ (ys ++ zs))[j]? = ys[i]? := by
  rw [getElem?_append_right (by omega), show j - xs.length = i by omega,
    getElem?_append_left hi]

theorem uniform_length {α β : Type} {f : α → List β} {m : Nat}
    (h : ∀ i, (f i).length = m) (xs : List α) :
    (xs.flatMap f).length = m * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [flatMap_cons, length_append, h, ih, length_cons, Nat.mul_succ, Nat.add_comm]

/-- A word of `weight j` letters that appends 16 bits on a `1`, the first of
    them `b`. -/
def tile (j : Nat) (b : Bool) : Word :=
  let zeros := if exceptional j then replicate 8 false else replicate 10 false
  let ones := if exceptional j then replicate 4 true else replicate 3 true
  if b then ones ++ zeros else zeros ++ ones

theorem tile_length (j : Nat) (b : Bool) : (tile j b).length = weight j := by
  unfold tile weight
  cases exceptional j <;> cases b <;> rfl

theorem tile_size (j : Nat) (b : Bool) : (emit true (tile j b)).length = 16 := by
  unfold tile
  cases exceptional j <;> cases b <;> rfl

theorem tile_head (j : Nat) (b : Bool) : (emit true (tile j b))[0]? = some b := by
  unfold tile
  cases exceptional j <;> cases b <;> rfl

namespace Table

variable {α : Type} [DecidableEq α] (T : Table α)

/-- The site of fixed word `j`: one tile for every index `k`. -/
def waveInst (j : Nat) : Word :=
  (range (width j * T.g)).flatMap fun k => tile j (T.lookup j k)

/-- Fixed word `j`: what its site appends on a `1`. -/
def wave (j : Nat) : Word := emit true (T.waveInst j)

theorem waveInst_length (j : Nat) :
    (T.waveInst j).length = width j * weight j * T.g := by
  rw [waveInst, uniform_length (m := weight j) (fun _ => tile_length _ _), length_range,
    ← Nat.mul_assoc, Nat.mul_comm (weight j)]

theorem wave_eq (j : Nat) :
    T.wave j = (range (width j * T.g)).flatMap fun k => emit true (tile j (T.lookup j k)) := by
  rw [wave, waveInst, emit, flatMap_assoc]
  rfl

theorem wave_length (j : Nat) : (T.wave j).length = width j * T.h := by
  rw [wave_eq, uniform_length (m := 16) (fun _ => tile_size _ _), length_range, h,
    Nat.mul_left_comm]

theorem wave_at {j k : Nat} (hk : k < width j * T.g) :
    (T.wave j)[16 * k]? = some (T.lookup j k) := by
  obtain ⟨ys, he⟩ := split_flat (fun z => emit true (tile j (T.lookup j z))) hk
  rw [wave_eq, he, get_inside (i := 0) (by rw [tile_size]; decide)
    (by rw [uniform_length (m := 16) (fun _ => tile_size _ _), length_range, Nat.add_zero]),
    tile_head]

end Table

end CounterQueue

end Utmost
