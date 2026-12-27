import Utmost.CounterToWord.Schedule

/-!
# Decoding a request inside a fixed word

A packet `x` is encoded by `samples` bits, `T.code x`: its number in unary
(`address x false`), the 33 bits `middleCode` that select the fixed words and
set the controls from the displacement of `x`, and the number again with the
bits complemented (`address x true`).

A fixed word is made of tiles, and only the first bit of a tile is ever
asked for. The index `k` of a tile in fixed word `j` tells which packet `x`
displaced the word, which counter `q` was there, which appended packet `t` is
being written, and which of its sample sites `i`: `k + number x * spacing`
is `a * g + i` with `i < spacing`, so `k / spacing` is `-number x` modulo `r`
(`decode`), and then `a` gives `q` and `t`. `lookup j k` computes the bit of
one tile this way, without listing the requests of the whole alphabet, and
`lookup_eq` says that at every requested tile it is the prescribed bit of
`T.code (T.write x q t)`.

Port of `UTMs/Binary14/Lookup.lean` in `haskallcurry/UTMs`.
-/

namespace Utmost

namespace CounterQueue

open List WordQueue

/-- The bits at fixed word `j` and at its control. -/
def signals (a : Shift) (j : Nat) : Word :=
  true :: if j < 16 then [control a j] else []

/-- The 33 bits of a packet between its two addresses. -/
def middleCode (a : Shift) : Word := (range 17).flatMap (signals a)

theorem middleCode_length (a : Shift) : (middleCode a).length = 33 := by
  cases a <;> decide

/-- Two small numbers whose sum vanishes modulo `r` determine one another. -/
theorem inverse_mod {r u x : Nat} (hx : x < r) (h : (u + x) % r = 0) :
    (r - u % r) % r = x := by
  rw [← Nat.mod_add_mod] at h
  have hu := Nat.mod_lt u (by omega : 0 < r)
  by_cases hh : u % r + x < r
  · rw [Nat.mod_eq_of_lt hh] at h
    rw [show u % r = 0 by omega, Nat.sub_zero, Nat.mod_self]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    rw [show r - u % r = x by omega, Nat.mod_eq_of_lt hx]

namespace Table

variable {α : Type} [DecidableEq α] (T : Table α)

/-- The number of `x` in unary: `number x` copies of `b`, then the
    complement up to `r` bits. -/
def address (x : α) (b : Bool) : Word :=
  replicate (T.number x) b ++ replicate (T.r - T.number x) (!b)

/-- The bits of a packet at its sample sites. The first address and its
    complement occupy the two ends. -/
def code (x : α) : Word :=
  T.address x false ++ middleCode (T.move x) ++ T.address x true

theorem address_length (x : α) (b : Bool) : (T.address x b).length = T.r := by
  rw [address, length_append, length_replicate, length_replicate]
  have := T.number_lt x
  omega

@[simp] theorem code_length (x : α) : (T.code x).length = T.samples := by
  rw [code, length_append, length_append, address_length, address_length, middleCode_length,
    samples]
  omega

/-- The number of the packet that asks for tile `k`. -/
def decode (k : Nat) : Nat := (T.r - (k / T.spacing) % T.r) % T.r

/-- The first bit of tile `k` of fixed word `j`. A tile that no packet asks
    for can print `false`. -/
def lookup (j k : Nat) : Bool :=
  match T.letters[T.decode k]? with
  | none => false
  | some x =>
    let w := (k + T.number x * T.spacing) / T.g + start (T.move x) j
    let t := w / 144
    let q := (140 + 144 * t - w) / 8
    (T.code (T.write x q t))[k % T.spacing]?.getD false

theorem decode_eq {x : α} {k a i : Nat} (hi : i < T.samples)
    (hk : k + T.number x * T.spacing = a * T.g + i) :
    T.decode k = T.number x ∧ k % T.spacing = i ∧
    (k + T.number x * T.spacing) / T.g = a := by
  have hi' := Nat.lt_trans hi T.spacing_gt
  refine ⟨?_, ?_, ?_⟩
  · apply inverse_mod (T.number_lt x)
    rw [← Nat.add_mul_div_right _ _ T.spacing_pos, hk, g, ← Nat.mul_assoc,
      Nat.add_comm _ i, Nat.add_mul_div_right _ _ T.spacing_pos, Nat.div_eq_of_lt hi',
      Nat.zero_add, Nat.mul_mod_left]
  · rw [← Nat.add_mul_mod_self_right k (T.number x) T.spacing, hk, g, ← Nat.mul_assoc,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi']
  · rw [hk, Nat.add_comm, Nat.add_mul_div_right _ _ T.g_pos,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hi' T.spacing_le), Nat.zero_add]

/-- At every requested tile, the decoded instruction is the prescribed
    bit. -/
theorem lookup_eq {x : α} {q t j k i : Nat} (hq : q < 18) (hi : i < T.samples)
    (hs : start (T.move x) j < 8 * grid q t + 4)
    (hk : k + T.number x * T.spacing =
      (8 * grid q t + 4 - start (T.move x) j) * T.g + i) :
    some (T.lookup j k) = (T.code (T.write x q t))[i]? := by
  obtain ⟨hx, hx', hw⟩ := T.decode_eq hi hk
  have h := grid_eq hq t
  have ht : (8 * grid q t + 4) / 144 = t := by omega
  have hq' : (140 + 144 * t - (8 * grid q t + 4)) / 8 = q := by omega
  rw [lookup, hx, get_number]
  simp only [hw, Nat.sub_add_cancel (Nat.le_of_lt hs), ht, hq', hx']
  rw [getElem?_eq_getElem (by rw [code_length]; exact hi)]
  rfl

end Table

end CounterQueue

end Utmost
