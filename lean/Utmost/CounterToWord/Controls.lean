import Utmost.CounterToWord.Tiles

/-!
# The two addresses and the sixteen length controls

The sites of a packet that carry information, in order (`T.sites`):

- `r` sites `0 ^ (16 * spacing)` for the first address. A site of `0`s
  appends one bit per letter on a `1` and two on a `0`, so on the address of
  `x` they append `h + 16 * number x * spacing` bits (`addrOut_first`): this
  places the fixed words.
- 17 sites for the fixed words (`T.waveInst j`), with a control `0 ^ h`
  after each of the first 16 (`T.strip j`). Only the controls change the
  total length: `strip_length`, `mid_length`.
- `r` sites for the second address, the same as the first. On the
  complemented address they append `2 * h - 16 * number x * spacing` bits
  (`addrOut_last`), which cancels the displacement.

`T.raw x` is everything the packet `x` appends, `read_sites` says the sites
append it when they read `T.code x`, and its length is `17 + (move x).code`
units of the counter (`raw_length`). The sites have `samples` words and
`112 * h` letters (`sites_length`, `sites_cost`).

Port of `UTMs/Binary14/Controls.lean` in `haskallcurry/UTMs`.
-/

namespace Utmost

namespace CounterQueue

open List WordQueue

/-- `k` zeros. -/
def zeros (k : Nat) : Word := replicate k false

theorem emit_zeros (n : Nat) (b : Bool) :
    (emit b (zeros n)).length = if b then n else 2 * n := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [zeros, replicate_succ, emit_cons, length_append, ← zeros, ih]
    cases b
    · change 2 + 2 * n = 2 * (n + 1)
      omega
    · change 1 + n = n + 1
      omega

namespace Table

variable {α : Type} (T : Table α)

/-- The site of one position of an address. -/
def addrInst : Word := zeros (16 * T.spacing)

/-- The sites of an address. -/
def addrProg : Program := replicate T.r T.addrInst

theorem addrProg_length : T.addrProg.length = T.r := length_replicate

theorem addrProg_cost : T.addrProg.flatten.length = T.h := by
  change (copies T.r T.addrInst).length = _
  rw [length_copies, addrInst, zeros, length_replicate, h, g, Nat.mul_left_comm]

variable [DecidableEq α]

/-- What the sites of an address append on the address of `x`. -/
def addrOut (x : α) (b : Bool) : Word :=
  copies (T.number x) (emit b T.addrInst) ++
  copies (T.r - T.number x) (emit (!b) T.addrInst)

theorem read_address (x : α) (b : Bool) :
    Reads T.addrProg (T.address x b) (T.addrOut x b) := by
  have t := (Reads.repeat_site T.addrInst b (T.number x)).append
    (Reads.repeat_site T.addrInst (!b) (T.r - T.number x))
  rw [replicate_append_replicate, Nat.add_sub_of_le (Nat.le_of_lt (T.number_lt x))] at t
  exact t

theorem addrOut_first (x : α) :
    (T.addrOut x false).length = T.h + 16 * (T.number x * T.spacing) := by
  have hs := Nat.sub_add_cancel (Nat.le_of_lt (T.number_lt x))
  have hm := congrArg (· * T.spacing) hs
  rw [Nat.add_mul] at hm
  simp only [addrOut, length_append, length_copies, addrInst, emit_zeros, Bool.false_eq_true,
    ↓reduceIte, Bool.not_false, h, g]
  rw [Nat.mul_left_comm (T.number x) 2, Nat.mul_left_comm (T.number x) 16,
    Nat.mul_left_comm (T.r - T.number x) 16]
  omega

theorem addrOut_last (x : α) :
    (T.addrOut x true).length + 16 * (T.number x * T.spacing) = 2 * T.h := by
  have hm := congrArg (· * T.spacing) (Nat.sub_add_cancel (Nat.le_of_lt (T.number_lt x)))
  rw [Nat.add_mul] at hm
  simp only [addrOut, length_append, length_copies, addrInst, emit_zeros, Bool.false_eq_true,
    ↓reduceIte, Bool.not_true, h, g]
  rw [Nat.mul_left_comm (T.number x) 16, Nat.mul_left_comm (T.r - T.number x) 2,
    Nat.mul_left_comm (T.r - T.number x) 16]
  omega

/-- The site of fixed word `j`, and its control. -/
def strip (j : Nat) : Program := T.waveInst j :: if j < 16 then [zeros T.h] else []

/-- What control `j` appends. -/
def tailOut (a : Shift) (j : Nat) : Word :=
  if j < 16 then emit (control a j) (zeros T.h) else []

/-- Fixed word `j`, and what its control appends. -/
def stripOut (a : Shift) (j : Nat) : Word := T.wave j ++ T.tailOut a j

theorem read_strip (a : Shift) (j : Nat) :
    Reads (T.strip j) (signals a j) (T.stripOut a j) := by
  rw [strip, signals, stripOut, wave, tailOut]
  apply Reads.cons
  split
  · exact .single _ _
  · exact .nil

theorem strip_length (a : Shift) (j : Nat) :
    (T.stripOut a j).length = (width j + controlLen a j) * T.h := by
  rw [stripOut, length_append, wave_length, Nat.add_mul, tailOut, controlLen]
  by_cases hj : j < 16
  · rw [if_pos hj, if_pos hj, emit_zeros]; cases control a j <;> simp
  · simp [hj]

theorem strip_cost (j : Nat) : (T.strip j).flatten.length = stripPrice j * T.g := by
  rw [strip, flatten_cons, length_append, waveInst_length, stripPrice, Nat.add_mul]
  split <;> simp [zeros, h]

/-- The 33 sites between the two addresses. -/
def middle : Program := (range 17).flatMap T.strip

/-- The first `n` fixed words with what their controls append. -/
def midOut (a : Shift) (n : Nat) : Word := (range n).flatMap (T.stripOut a)

theorem read_middle (a : Shift) : Reads T.middle (middleCode a) (T.midOut a 17) :=
  Reads.many _ _ _ _ (fun j _ => T.read_strip a j)

theorem middle_length : T.middle.length = 33 := by
  rw [← (T.read_middle .same).lengths, middleCode_length]

theorem mid_cost (n : Nat) :
    ((range n).flatMap T.strip).flatten.length = ((range n).map stripPrice).sum * T.g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, flatMap_append, flatMap_singleton, flatten_append, length_append, ih,
      strip_cost, map_append, map_singleton, sum_append, sum_singleton, Nat.add_mul]

theorem middle_cost : T.middle.flatten.length = 110 * T.h := by
  rw [middle, mid_cost, fixed_cost, h]; omega

theorem mid_length {n : Nat} (a : Shift) (hn : n ≤ 17) :
    T.h + (T.midOut a n).length = start a n * T.h := by
  induction n with
  | zero =>
    simp only [start_zero, Nat.one_mul, midOut, range_zero, flatMap_nil, length_nil,
      Nat.add_zero]
  | succ n ih =>
    rw [midOut, range_succ, flatMap_append, flatMap_singleton, length_append, ← midOut,
      ← Nat.add_assoc, ih (by omega), strip_length, start_next a (by omega),
      ← Nat.add_mul, Nat.add_assoc]

/-- The sites of a packet that are not empty. -/
def sites : Program := T.addrProg ++ T.middle ++ T.addrProg

/-- What the packet `x` appends. -/
def raw (x : α) : Word :=
  T.addrOut x false ++ T.midOut (T.move x) 17 ++ T.addrOut x true

theorem read_sites (x : α) : Reads T.sites (T.code x) (T.raw x) :=
  ((T.read_address x false).append (T.read_middle (T.move x))).append (T.read_address x true)

theorem sites_length : T.sites.length = T.samples := by
  rw [sites, length_append, length_append, addrProg_length, middle_length, samples]; omega

theorem sites_cost : T.sites.flatten.length = 112 * T.h := by
  rw [sites, flatten_append, flatten_append, length_append, length_append, addrProg_cost,
    middle_cost]; omega

theorem raw_length (x : α) : (T.raw x).length = (17 + (T.move x).code) * T.unitSize := by
  have hm := T.mid_length (T.move x) (Nat.le_refl 17)
  rw [start_end, Nat.add_mul, Nat.mul_assoc 8] at hm
  rw [raw, length_append, length_append, addrOut_first, unitSize, Nat.add_mul,
    Nat.mul_left_comm (T.move x).code 8]
  have := T.addrOut_last x
  omega

end Table

end CounterQueue

end Utmost
