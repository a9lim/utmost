import Upstream.Parity.Packet

/-!
# Copying the common field

The last 48w units in a slot supply two output units each. A probe
may move left by a small number of units and still see a clear unit.
The marked units of the output are specified by the probes themselves.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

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
    S.pump ≤ S.col (j/(2*rate)) ∧ S.col (j/(2*rate)) < S.last := by
  have hw := S.wide
  have ha := Nat.mul_le_mul_right S.w S.space.le
  have hb := Nat.div_add_mod (j/(2*rate)) (48*S.w)
  have hc : S.slots*S.u ≤ S.r*S.u := slot_le (Nat.sub_le _ _)
  unfold middle u at hj
  have hdiv : 2*(j/(2*rate)) < S.slots*(64*S.w) := by
    rcases rates with hr | hr | hr <;> rw [hr] at hj ⊢ <;> omega
  unfold u at hc
  unfold col
  refine ⟨Nat.le_add_right _ _, ?_⟩
  by_contra! h
  have := Nat.mul_le_mul_right S.w h
  linarith [Nat.zero_le (j/(2*rate) % (48*S.w))]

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

def offset (j : ℕ) := half*(j/rate%2) + tap (K.ink f (j/rate)) (j%rate)

theorem offset_lt (j : ℕ) : K.offset f j < width := by
  have := tap_lt (K.ink f (j/rate)) (Nat.mod_lt j rate_pos)
  unfold offset width
  rw [Nat.mul_comm half]
  exact slot_lt (j := 0) (Nat.mod_lt (j/rate) (by decide : 0 < 2)) this

theorem offset_allowed (j : ℕ) : allowed (K.offset f j) :=
  tap_allowed _ (Nat.mod_lt j rate_pos)

theorem offset_order {i j : ℕ} (h : i < j) (he : i/(2*rate) = j/(2*rate)) :
    K.offset f i < K.offset f j := by
  unfold offset
  by_cases hd : i/rate = j/rate
  · rw [hd]
    exact Nat.add_lt_add_left (tap_mono _ (by
      rcases rates with hr | hr | hr <;> rw [hr] at hd ⊢ <;> omega) (Nat.mod_lt j rate_pos)) _
  · have hi := tap_lt (K.ink f (i/rate)) (Nat.mod_lt i rate_pos)
    have ho : i/rate%2 < j/rate%2 := by
      rcases rates with hr | hr | hr <;> rw [hr] at hd he ⊢ <;> omega
    rw [Nat.mul_comm half, Nat.mul_comm half]
    exact slot_lt ho hi

theorem offset_correct {j : ℕ} (h : j < S.middle) :
    Parity.read (raw (unit clear)) (K.offset f j) = some (signature (K.body f) (j+1)) := by
  have hi : j/rate < S.slots*S.u := by
    rw [Nat.div_lt_iff_lt_mul rate_pos,Nat.mul_comm]
    exact h
  rw [body, show j+1 = rate*(j/rate) + (j%rate+1) by rw [← add_assoc,Nat.div_add_mod],
    strip_phase _ hi (Nat.mod_lt j rate_pos) (Nat.succ_pos _)]
  exact print_unit _ (Nat.mod_lt j rate_pos) _ (by omega)

end Address

end Upstream.Parity
