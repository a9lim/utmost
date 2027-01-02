import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeed

/-!
# Reducing truncated cycles to generated seeds
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

theorem split_clip (n m) : clip (m+1) n=clip m n ∨
    clip (m+1) n=clip m n+2^(m+1) := by
  have t := clip_smaller (j:=m+1) (m:=m) (by omega) n
  have f := clip_lt (m+1) n
  rw [Nat.pow_succ 2 (m+1)] at f
  let u := clip (m+1) n
  change clip m u=clip m n at t
  change u<2^(m+1)*2 at f
  by_cases a : u<2^(m+1)
  · rw [clip_id a] at t; exact .inl t
  · have l : clip m u=u-2^(m+1) := by
      unfold clip
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    right; change u=_; omega

theorem need (h : LiveAt n) (b : ¬Safe m n) : ∃ i, F (clip m (nth i n))=0 := by
  by_cases d : ∃ i, i<2^m ∧ F (clip m (nth i n))=0
  · obtain ⟨i,_,a⟩ := d; exact ⟨i,a⟩
  have t : ∀ i, i<2^m → 0<F (clip m (nth i n)) := by
    intro i l
    exact Nat.pos_of_ne_zero (fun q => d ⟨_,l,q⟩)
  have f : ∀ i, i<2^m → atBit m i n=clip m (nth i n) := by
    intro i l
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [atBit,ih (by omega),←produced (t i (by omega)),nth_sum,nth,nth]
  apply False.elim
  apply b
  apply Segment.safe
  intro i l
  rw [f i l,clip_bit]
  exact ⟨positive_input (t i l),(h i).2⟩

theorem never_zero (n) : ¬Safe 0 n := by
  intro h
  have g : clip 0 n=n%2 := rfl
  rw [h.even] at g
  have l : 0<clip 0 n := (h 0).1
  omega

theorem seed_clip (h : Safe (m+1) n) (a : F (clip m n)=0) :
    ∃ s, Generated s ∧ clip (m+1) (F n)+s=2^(m+2) := by
  have p := (cut_positive _ _).mpr (h.enough 0)
  rw [nth] at p
  have b := produced p
  rcases split_clip n m with e|e
  · rw [e,a] at p; contradiction
  rw [e] at p b
  obtain ⟨s,o,u⟩ := bridge (clip_lt m n) a p
  have := o.gen.pos
  change F (clip m n+2^(m+1))+s=2^(m+2) at u
  have t : F (clip m n+2^(m+1))<2^(m+2) := by omega
  rw [clip_id t] at b
  exact ⟨s,o.gen,by rw [b]; exact u⟩

theorem seed_visited (h : Safe m n) :
    ∃ l i s, l≤m ∧ Generated s ∧ Safe l n ∧ clip l (nth i n)+s=2^(l+1) := by
  induction m with
  | zero => exact (never_zero n h).elim
  | succ m ih =>
    by_cases b : testClip m n=true
    · obtain ⟨l,i,s,u,g,v,y⟩ := ih ((testClip_spec _ _).mp b)
      exact ⟨l,i,s,by omega,g,v,y⟩
    obtain ⟨i,e⟩ := need h.live (fun a => b ((testClip_spec _ _).mpr a))
    obtain ⟨s,g,d⟩ := seed_clip (h.on_orbit i) e
    exact ⟨m+1,i+1,s,Nat.le_refl _,g,h,by rw [nth_sum,nth,nth]; exact d⟩

theorem seed_gap (g : 0<F n) (p : F (clip m n)=0) (h : Lap.gap n<2^(m+1)) :
    ∃ s, Generated s ∧ Lap.gap n=2*clip m n+s := by
  have b : ∀ l, 0<F (clip (m+l) n) → ∃ s, Generated s ∧ Lap.gap n=2*clip m n+s := by
    intro l d
    induction l with
    | zero => rw [Nat.add_zero,p] at d; contradiction
    | succ l ih =>
      rw [← Nat.add_assoc] at d
      by_cases a : 0<F (clip (m+l) n)
      · exact ih a
      have e : F (clip (m+l) n)=0 := by omega
      have u : clip (m+l) n=clip m n := by
        have v := cut_positive (m+l) n
        have x := Nat.le_of_not_gt (fun r => a (v.mpr r))
        have t := clip_smaller (m:=m) (j:=m+l) (by omega) n
        rwa [clip_id (by omega : clip (m+l) n<2^(m+1))] at t
      have v := cut_gap (m+l+1) n
      have f := (cut_positive _ _).mp d
      rw [Nat.min_eq_left (Nat.le_of_lt f),Lap.gap] at v
      rcases split_clip n (m+l) with t|t
      · rw [t,e] at d; contradiction
      rw [t] at d v
      obtain ⟨s,o,z⟩ := bridge (clip_lt (m+l) n) e d
      rw [Nat.pow_succ 2 (m+l+1)] at z
      exact ⟨s,o.gen,by omega⟩
  apply b n
  rw [clip_id (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) : n<2^(m+n+1))]
  exact g

theorem flip_seed (g : 0<F n) (p : F (clip m n)=0) (h : Lap.gap n<2^(m+1)) :
    ∃ s, Generated s ∧ s<2^(m+1) ∧ clip (m+1) (F n)+s=2^(m+2) := by
  obtain ⟨s,t,e⟩ := seed_gap g p h
  have v := gap_eq n
  have q := t.pos
  have b : F n+s=2*(n-clip m n) := by omega
  have c : clip (m+1) (F n+s)=0 := by
    rw [b,clip_split,Nat.mul_left_comm,←Nat.mul_assoc,←Nat.pow_succ,clip,Nat.mul_mod_right]
  have z : (clip (m+1) (F n)+s)%2^(m+2)=0 := by
    rw [clip,Nat.mod_add_mod]; exact c
  have f := clip_lt (m+1) (F n)
  change clip (m+1) (F n)<2^(m+2) at f
  have l : s<2^(m+2) := by rw [Nat.pow_succ 2 (m+1)]; omega
  refine ⟨s,t,by omega,?_⟩
  by_cases a : clip (m+1) (F n)+s<2^(m+2)
  · rw [Nat.mod_eq_of_lt a] at z; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at z; omega

theorem restrict_live (h : LiveAt n) (p : Bounded n d) (l : d≤clip m n) :
    LiveAt (clip m n) ∧ Bounded (clip m n) d := by
  have b : 0<d := Nat.lt_of_lt_of_le (gap_pos (h 0).1) (p 0)
  have f : ∀ i, 0<nth i (clip m n) := by
    intro i
    have := p.grows i
    have := Nat.mul_le_mul_left (2^i) l
    have := Nat.mul_le_mul_left (2^i) (clip_le m n)
    rw [truncate_nth,Nat.mul_sub]
    omega
  have t : LiveAt (clip m n) := fun j =>
    ⟨f j,truncate_even (fun i _ => (h i).2) (f (j+1)) j (by omega)⟩
  exact ⟨t,fun j => by rw [←gap_at_prefix t]; exact p j⟩

theorem wide_seed (h : LiveAt n) (p : Bounded n d) (l : d<2^(m+1)) (a : ¬Safe m n) :
    ∃ i s r, Generated s ∧ s<2^(m+1) ∧ r+s=2^(m+2) ∧
      clip (m+1) (nth i n)=r ∧ LiveAt r ∧ Bounded r d := by
  obtain ⟨i,f⟩ := need h a
  obtain ⟨s,t,b,e⟩ := flip_seed (h.tail i).next f (Nat.lt_of_le_of_lt (p _) l)
  have v : d≤clip (m+1) (F (nth i n)) := by
    rw [Nat.pow_succ 2 (m+1)] at e; omega
  let j := i+1
  have z : nth j n=F (nth i n) := by rw [show j=i+1 from rfl,nth_sum,nth,nth]
  rw [←z] at e v
  exact ⟨_,_,_,t,b,e,rfl,restrict_live (h.tail _) (p.tail _) v⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
