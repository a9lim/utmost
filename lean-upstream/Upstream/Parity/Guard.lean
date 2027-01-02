import Upstream.Parity.Layout

/-!
# Keeping the drain answers visible at every alignment

The drain is shorter than a program by one slot. All slots therefore
come under the same probes in turn. The first band of each slot holds
the control answers. A gap between this band and the ordinary units
used for copying accommodates changes in physical length.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Layout

variable [fmt : Mode]

open List
open UTMs.Binary13 (copies copies_succ' slot_le)

variable (S : Layout)

def Zone (t : ℕ) := (S.w ≤ t ∧ t < 2*S.w) ∨ (16*S.w ≤ t ∧ t < S.u)

def stamp (t : ℕ) := both (decide (S.w+1024 ≤ t ∧ t ≤ S.w+1792))

def Guard (x : Word) (k d : ℕ) :=
  ∀ s t, s < k → S.Zone t → At x (s*S.u+t-d) (S.stamp t)

def head := strip (3*S.w) S.stamp ++ copies 2048 long ++ ground (S.u-3*S.w-16384)

def panel (d a : ℕ) := strip (3*S.w-d) (fun i => S.stamp (i+d)) ++
  copies a short ++ ground (S.u-3*S.w-7*a)

def tail := S.panel 2048 2048 ++ copies 128 (S.panel 0 S.w)

variable {S} {t d a : ℕ}

theorem Zone.lower (h : S.Zone t) : S.w ≤ t := by unfold Zone at h; omega
theorem Zone.upper (h : S.Zone t) : t < S.u := by unfold Zone u at *; omega

theorem off (h : 2*S.w ≤ t) : S.stamp t = clear := by
  have := S.wide
  simp [stamp, show ¬t ≤ S.w+1792 by omega, both, clear]

theorem head_shape (S : Layout) : Shape S.head (S.u+2048) S.u := by
  have := S.wide
  apply (((strip_shape _ _).append (long_shape.many _)).append (ground_shape _)).cast
  all_goals unfold u; omega

theorem head_guard (S : Layout) : S.Guard S.head 1 0 := by
  intro s t hs ht
  rw [show s = 0 by omega, zero_mul, zero_add, Nat.sub_zero, head]
  rcases ht with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · exact ((strip_at S.stamp (show t < 3*S.w by omega)).left _).left _
  · rw [off (by omega)]
    have := S.wide
    have h : t-3*S.w-18432 < S.u-3*S.w-16384 := by omega
    exact ((ground_at h).right ((strip_shape _ _).append (long_shape.many _))).cast (by omega)

theorem panel_shape (hd : d ≤ S.w) (ha : a ≤ S.w) :
    Shape (S.panel d a) (S.u-d) (S.u-d+a) := by
  apply (((strip_shape _ _).append (short_shape.many _)).append (ground_shape _)).cast
  all_goals unfold u; omega

theorem panel_guard (hd : d ≤ S.w) (ha : a ≤ S.w) :
    S.Guard (S.panel d a) 1 d := by
  intro s t hs ht
  rw [show s = 0 by omega, zero_mul, zero_add, panel]
  rcases ht with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · have h := strip_at (fun i => S.stamp (i+d)) (show t-d < 3*S.w-d by omega)
    rw [Nat.sub_add_cancel (by omega : d ≤ t)] at h
    exact (h.left _).left _
  · rw [off (by omega)]
    have h : t-3*S.w-7*a < S.u-3*S.w-7*a := by omega
    exact ((ground_at h).right ((strip_shape _ _).append (short_shape.many _))).cast (by omega)

namespace Guard

variable {x y : Word} {k l m : ℕ}

theorem append (h : S.Guard x k d) (g : S.Guard y l 0)
    (hx : Shape x (k*S.u-d) m) (hd : d ≤ k*S.u) : S.Guard (x ++ y) (k+l) d := by
  intro s t hs ht
  by_cases hk : s < k
  · exact (h s t hk ht).left _
  · apply ((g (s-k) t (by omega) ht).right hx).cast
    rw [Nat.sub_mul]
    have := slot_le (U := S.u) (show k ≤ s by omega)
    omega

theorem many (h : S.Guard x 1 0) (hx : Shape x S.u m) (k : ℕ) :
    S.Guard (copies k x) k 0 := by
  induction k with
  | zero => intro s _ hs; omega
  | succ k ih =>
    rw [copies_succ']
    exact ih.append h (by simpa only [Nat.sub_zero] using hx.many k) (by omega)

end Guard

theorem tail_shape (S : Layout) : Shape S.tail (129*S.u-2048) (131*S.u) := by
  have hw : 2048 ≤ S.w := by have := S.wide; omega
  apply ((panel_shape hw hw).append
    ((panel_shape (d := 0) (by omega) (le_refl S.w)).many 128)).cast
  all_goals unfold u; omega

theorem tail_guard (S : Layout) : S.Guard S.tail 129 2048 := by
  have hw : 2048 ≤ S.w := by have := S.wide; omega
  have hr := panel_shape (d := 0) (by omega) (le_refl S.w)
  rw [Nat.sub_zero] at hr
  exact (panel_guard hw hw).append ((panel_guard (by omega) (le_refl S.w)).many hr 128)
    (by simpa only [one_mul] using panel_shape hw hw) (by unfold u; omega)

end Upstream.Parity.Layout
