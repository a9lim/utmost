import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedRay

/-!
# Every live M7 orbit has a live suffix starting on a reflected seed

There is no gap or width hypothesis on this reduction.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

theorem growing_window (h : LiveAt (clip m n)) (i) :
    nth i (clip m n)=clip (m+i) (nth i n) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have u := (h.tail i).next
    rw [ih] at u
    rw [nth_sum,nth,nth,ih,← Nat.add_assoc,← (clip_next u).1,nth_sum,nth,nth]

theorem fails (h : LiveAt n) (p : ¬ LiveAt (clip m n)) :
    ∃ i, F (clip (m+i) (nth i n))=0 := by
  classical
  by_cases a : ∃ i, F (clip (m+i) (nth i n))=0
  · exact a
  have t : ∀ i, 0<F (clip (m+i) (nth i n)) :=
    fun i => Nat.pos_of_ne_zero (fun e => a ⟨_,e⟩)
  have f : ∀ i, nth i (clip m n)=clip (m+i) (nth i n) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [nth_sum,nth,nth,ih,← Nat.add_assoc,← (clip_next (t i)).1,nth_sum,nth,nth]
  apply False.elim
  apply p
  intro i
  rw [f,clip_bit]
  exact ⟨positive_input (t i),(h i).2⟩

theorem top_step (p : 0<F (clip (m+1) n)) (a : F (clip m n)=0) :
    ∃ s, Generated s ∧ F (clip (m+1) n)+s=2^(m+2) := by
  rcases split_clip n m with e|e
  · rw [e,a] at p; contradiction
  rw [e] at p ⊢
  obtain ⟨s,o,u⟩ := bridge (clip_lt m n) a p
  exact ⟨s,o.gen,u⟩

theorem live_seed_at (h : LiveAt (clip m n)) :
    ∃ i l s, Generated s ∧ clip l (nth i n)+s=2^(l+1) ∧ LiveAt (clip l (nth i n)) := by
  classical
  induction m with
  | zero =>
    have u : 0<clip 0 n ∧ clip 0 n%2=0 := h 0
    have := clip_lt 0 n
    exfalso; omega
  | succ m ih =>
    by_cases b : LiveAt (clip m n)
    · exact ih b
    obtain ⟨i,f⟩ := fails h.extend b
    have e := growing_window h i
    rw [show m+1+i=m+i+1 by omega] at e
    have u := (h.tail i).next
    rw [e] at u
    obtain ⟨s,g,d⟩ := top_step u f
    have t : F (clip (m+i+1) (nth i n)) < 2^(m+i+2) := by
      have := g.pos; omega
    have z : clip (m+i+1) (nth (i+1) n) = F (clip (m+i+1) (nth i n)) := by
      rw [nth_sum,nth,nth,produced u,clip_id t]
    exact ⟨i+1,m+i+1,s,g,by rw [z]; exact d,by rw [z,←e]; exact (h.tail i).tail 1⟩

theorem live_seed (h : LiveAt n) :
    ∃ i l s, Generated s ∧ clip l (nth i n)+s=2^(l+1) ∧ LiveAt (clip l (nth i n)) := by
  have g : n<2^(n+1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  exact live_seed_at (m:=n) (by rwa [clip_id g])

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
