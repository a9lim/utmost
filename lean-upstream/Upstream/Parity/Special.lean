import Upstream.Parity.Answer

/-!
# Answers along a growing or shrinking row

In a train of growers, a control probe in slot s sees its special mark
just when it reads slot s+1 of a packet. In a row of drains every slot
answers alike.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open List Utmost.M7N3
open UTMs.Binary13 (Cell Rule plain slot_le)

variable {S : Layout} {A E : Type} (K : Address S A E) (f : Rule A E)

namespace Address

theorem grow_at {s t : ℕ} (hs : s < S.r+1) (ht : t < S.u)
    (out : s = 0 ∨ S.slots < s → K.mark f s t = clear) :
    At (K.packet f .grow) (s*S.u+t) (K.mark f s t) := by
  have he := S.slots_eq
  by_cases hz : s = 0
  · rw [out (.inl hz),hz,zero_mul,zero_add]
    exact ((ground_at ht).left _).left _
  by_cases hl : S.slots < s
  · rw [out (.inr hl)]
    have hi : s*S.u+t < S.slots*S.u+132*S.u := by
      have hh := UTMs.Binary13.slot_lt (j := 0) hs ht
      rw [← he, Nat.add_mul,Nat.add_mul] at hh
      omega
    have hh := slot_le (U := S.u) hl
    rw [Nat.succ_mul] at hh
    have h : s*S.u+t-(S.u+S.slots*S.u) < 131*S.u := by omega
    exact ((ground_at h).right ((K.pre_shape .grow).append (K.body_shape f))).cast
      (by rw [start]; omega)
  apply (K.inside f .grow (show 1 ≤ s by omega) (by omega) ht).cast
  rw [start,Nat.sub_mul,one_mul]
  have := slot_le (U := S.u) (show 1 ≤ s by omega)
  rw [one_mul] at this
  omega

theorem drain_at {s t : ℕ} {z : Mark} (hs : s < S.r-1) (ht : S.Zone t)
    (hm : K.mark f s (t-2048) = z) (hg : S.stamp t = z) :
    At (K.packet f .drain) (s*S.u+t) z := by
  have := S.wide
  have hl := ht.lower
  have hh := ht.upper
  have he := S.slots_eq
  by_cases hz : s = 0
  · rw [← hg]
    exact ((S.head_guard s t (by omega) ht).left _).left _
  by_cases hu : S.slots < s
  · rw [← hg]
    have h := S.tail_guard (s-(S.slots+1)) t (by omega) ht
    apply (h.right ((K.pre_shape .drain).append (K.body_shape f))).cast
    rw [start,Nat.sub_mul,Nat.succ_mul]
    have := slot_le (U := S.u) hu
    rw [Nat.succ_mul] at this
    omega
  rw [← hm]
  apply (K.inside f .drain (show 1 ≤ s by omega) (by omega) (show t-2048 < S.u by omega)).cast
  rw [start,Nat.sub_mul,one_mul]
  have := slot_le (U := S.u) (show 1 ≤ s by omega)
  rw [one_mul] at this
  omega

theorem grow_last {s : ℕ} (hs : s < S.r+1) :
    At (K.packet f .grow) (s*S.u+(S.u-1)) clear := by
  have := S.wide
  have he := K.clean f s (show 3*S.w ≤ S.u-1 by unfold Layout.u; omega)
  rw [← he]
  exact K.grow_at f hs (by have := S.pos; omega) (fun _ => he)

theorem drain_last {s : ℕ} (hs : s < S.r-1) :
    At (K.packet f .drain) (s*S.u+(S.u-1)) clear := by
  have := S.wide
  have hu : S.u = 64*S.w := rfl
  exact K.drain_at f hs (.inr ⟨by omega,by omega⟩) (K.clean f _ (by omega)) (Layout.off (by omega))

end Address

namespace Site

theorem grow (p : Bool) (a : Site S) {s : ℕ} (hs : s < S.r+1) :
    Answer K f p .grow (if s = a.slot+1 then plain .pad else plain .blank)
      (s*S.u+a.pos K) a := by
  cases a with
  | copy j hj =>
    have hh := S.sub_bound (j/(2*rate))
    have h := K.clean f s (show 3*S.w ≤ S.sub (j/(2*rate)) by omega)
    have g := K.grow_at f hs hh.2 (fun _ => h)
    rw [h] at g
    exact g
  | field q =>
    have g : s = 0 ∨ S.slots < s → K.mark f s (q.pos K) = clear := by
      intro hx
      have := q.range
      have hh (p : Bool) : (K.mark f s (q.pos K)).get p = false := by
        rw [K.on_grow f s q p,ite_eq_right (by omega)]
      exact congrArg₂ Upstream.M7N3.Mark.mk (hh false) (hh true)
    refine ⟨_,K.grow_at f hs (q.zone K).upper g,?_⟩
    rw [pos,K.on_grow]
    simp only [slot,Query.flip,Query.base]
    by_cases he : s = q.slot+1 <;> simp [he]

theorem drain (p : Bool) (a : Site S) {s : ℕ} (hs : s < S.r-1) :
    Answer K f p .drain .drain (s*S.u+a.pos K) a := by
  cases a with
  | copy j hj =>
    have := S.wide
    have hh := S.sub_bound (j/(2*rate))
    exact K.drain_at f (t := S.sub (j/(2*rate))) hs (.inr hh) (K.clean f _ (by omega)) (Layout.off (by omega))
  | field q =>
    have eq : K.mark f s (q.pos K-2048) = both (q.down K) :=
      congrArg₂ Upstream.M7N3.Mark.mk (K.on_drain f s q false) (K.on_drain f s q true)
    exact ⟨_,K.drain_at f hs (q.zone K) eq (q.stamp K),by cases p <;> rfl⟩

end Site

end Upstream.Parity
