import Upstream.M7N3.Packet

/-!
# Copying the common field

The last 48w units in a slot supply two output units each. A probe
may move left by a small number of units and still see a clear unit.
The marked units of the output are specified by the probes themselves.
-/

namespace Upstream.M7N3

open UTMs.Binary13 (Cell Rule slot_lt slot_le)

namespace Layout

variable (S : Layout)

def col (i : ℕ) := S.pump + i/(48*S.w)
def sub (i : ℕ) := 16*S.w + i%(48*S.w)

theorem sub_bound (i : ℕ) : 16*S.w ≤ S.sub i ∧ S.sub i < S.u := by
  have := S.wide
  have := Nat.mod_lt i (by omega : 0 < 48*S.w)
  unfold sub u; omega

theorem col_bound {j : ℕ} (hj : j < S.middle) :
    S.pump ≤ S.col (j/48) ∧ S.col (j/48) < S.last := by
  have hw := S.wide
  have ha := Nat.mul_le_mul_right S.w S.space.le
  have hb := Nat.div_add_mod (j/48) (48*S.w)
  have hc : S.slots*S.u ≤ S.r*S.u := slot_le (Nat.sub_le _ _)
  have hd := Nat.div_add_mod j 48
  unfold middle u at hj
  unfold u at hc
  unfold col
  refine ⟨Nat.le_add_right _ _, ?_⟩
  by_contra! h
  have := Nat.mul_le_mul_right S.w h
  linarith [Nat.zero_le (j % 48), Nat.zero_le (j/48 % (48*S.w))]

theorem col_order {i j : ℕ} (h : i < j) : S.col i*S.u+S.sub i < S.col j*S.u+S.sub j := by
  rcases Nat.eq_or_lt_of_le (Nat.div_le_div_right h.le (c := 48*S.w)) with e|e
  · have hi := Nat.div_add_mod i (48*S.w)
    have hj := Nat.div_add_mod j (48*S.w)
    rw [e] at hi
    unfold col sub
    rw [e]; omega
  · exact slot_lt (by unfold col; omega) (S.sub_bound _).2

end Layout

namespace Address

variable {S : Layout} {A E : Type} (K : Address S A E) (f : Rule A E)

def offset (j : ℕ) := 32*(j/24%2) + tap (K.ink f (j/24)) (j%24)

theorem offset_lt (j : ℕ) : K.offset f j < 64 := by
  have := tap_lt (K.ink f (j/24)) (Nat.mod_lt j (by decide : 0 < 24))
  unfold offset; omega

theorem offset_order {i j : ℕ} (h : i < j) (he : i/48 = j/48) :
    K.offset f i < K.offset f j := by
  unfold offset
  by_cases hd : i/24 = j/24
  · rw [hd]
    exact Nat.add_lt_add_left (tap_mono _ (by omega) (by omega)) _
  · have hi := tap_lt (K.ink f (i/24)) (Nat.mod_lt i (by decide : 0 < 24))
    omega

theorem offset_correct {j : ℕ} (h : j < S.middle) :
    phase (raw (unit clear)) (K.offset f j) = phase (K.body f) (j+1) := by
  have hi : j/24 < S.slots*S.u := by unfold Layout.middle at h; omega
  rw [body, show j+1 = 24*(j/24) + (j%24+1) by omega, strip_phase _ hi (by omega)]
  exact print_unit _ (by omega) _ (by omega)

end Address

end Upstream.M7N3
