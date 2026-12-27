import Utmost.CounterQueue
import Utmost.CounterToWord.Sites

/-!
# Sizes for the compiler of a counter table

The scales of the compiler from a counter queue (`Utmost/CounterQueue.lean`)
to a word queue. For a table over an alphabet of `letters.length` packets:

- `r`, a power of two with `letters.length ≤ r`;
- `samples = 2 * r + 33`, the number of sites of a packet that carry
  information;
- `spacing` (`J` in the guide), a power of two with `samples < spacing`;
- `g = r * spacing`, `h = 16 * g`, `unitSize = 8 * h` (`d`), and
  `period = 18 * unitSize = 144 * h` (`P`), the number of bits of one packet.

The program will have `period` sites and `112 * h` letters, so its price is
`256 * h = 2 ^ costExp` (`cost_power`).

`number x` is the position of the packet `x` in the list of the alphabet.

Port of the second half of `UTMs/Binary14/Counter.lean` in
`haskallcurry/UTMs`. There `rank` and `logJ` are `Nat.clog 2 _`, which is
Mathlib's; here they are `Nat.log2 _ + 1`, which is in core. `logJ` is the
same number, the least exponent with `samples < 2 ^ logJ`. `rank` is the
least exponent with `letters.length < 2 ^ rank`, one more than the source's
when the size of the alphabet is 0 or a power of two, and `r` is then twice
the source's. Everything after this file uses only that `r` and `spacing`
are powers of two with `letters.length ≤ r` and `samples < spacing`.
-/

namespace Utmost

namespace CounterQueue

/-- The element at the position where `List.idxOf` finds a member. -/
theorem getElem?_idxOf_of_mem {α : Type} [DecidableEq α] {l : List α} {x : α} (h : x ∈ l) :
    l[l.idxOf x]? = some x := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.idxOf_cons]
    by_cases hy : y = x
    · simp [hy]
    · have hx : x ∈ l := by
        cases h with
        | head => exact absurd rfl hy
        | tail _ h => exact h
      have hb : (y == x) = false := by simp [hy]
      rw [hb]
      exact ih hx

/-- `List.idxOf` finds a member inside the list. Core has this as
    `List.idxOf_lt_length_iff`, proved there with `Classical.choice`. -/
theorem idxOf_lt_length_of_mem {α : Type} [DecidableEq α] {l : List α} {x : α} (h : x ∈ l) :
    l.idxOf x < l.length := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.idxOf_cons]
    by_cases hy : y = x
    · simp [hy]
    · have hx : x ∈ l := by
        cases h with
        | head => exact absurd rfl hy
        | tail _ h => exact h
      have hb : (y == x) = false := by simp [hy]
      rw [hb]
      exact Nat.succ_lt_succ (ih hx)

namespace Table

variable {α : Type} (T : Table α)

/-- The exponent of `r`. -/
def rank : Nat := T.letters.length.log2 + 1

/-- A power of two that bounds the size of the alphabet. -/
def r : Nat := 2 ^ T.rank

/-- The number of sample sites of a packet: two addresses of `r` sites and
    33 sites between them. -/
def samples : Nat := 2 * T.r + 33

/-- The exponent of `spacing`. -/
def logJ : Nat := T.samples.log2 + 1

/-- A power of two above the number of sample sites. -/
def spacing : Nat := 2 ^ T.logJ

def g : Nat := T.r * T.spacing

def h : Nat := 16 * T.g

/-- The number of bits of one packet. -/
def period : Nat := 144 * T.h

/-- The number of bits of one unit of the counter. -/
def unitSize : Nat := 8 * T.h

/-- The exponent of the price of the program. -/
def costExp : Nat := 8 + (4 + (T.rank + T.logJ))

theorem r_pos : 0 < T.r := Nat.pow_pos (by decide)

theorem bound_letters : T.letters.length ≤ T.r := Nat.le_of_lt Nat.lt_log2_self

theorem spacing_gt : T.samples < T.spacing := Nat.lt_log2_self

theorem spacing_pos : 0 < T.spacing := Nat.lt_of_le_of_lt (Nat.zero_le _) T.spacing_gt

theorem g_pos : 0 < T.g := Nat.mul_pos T.r_pos T.spacing_pos

theorem spacing_le : T.spacing ≤ T.g := Nat.le_mul_of_pos_left _ T.r_pos

theorem samples_fit : 16 * T.samples < T.h := by
  have := T.spacing_gt
  have := T.spacing_le
  unfold h
  omega

theorem h_pos : 0 < T.h := Nat.lt_of_le_of_lt (Nat.zero_le _) T.samples_fit

theorem period_pos : 0 < T.period := Nat.mul_pos (by decide) T.h_pos

theorem cost_power : 256 * T.h = 2 ^ T.costExp := by
  rw [costExp, Nat.pow_add, Nat.pow_add 2 4, Nat.pow_add 2 T.rank]
  rfl

variable [DecidableEq α]

/-- The position of a packet in the list of the alphabet. -/
def number (x : α) : Nat := T.letters.idxOf x

theorem number_lt (x : α) : T.number x < T.r :=
  Nat.lt_of_lt_of_le (idxOf_lt_length_of_mem (T.covers x)) T.bound_letters

theorem get_number (x : α) : T.letters[T.number x]? = some x :=
  getElem?_idxOf_of_mem (T.covers x)

theorem addr_fit (x : α) : T.number x * T.spacing + T.spacing ≤ T.g := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right T.spacing (T.number_lt x)

end Table

end CounterQueue

end Utmost
