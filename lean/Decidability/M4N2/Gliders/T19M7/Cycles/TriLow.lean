import Decidability.M4N2.Gliders.T19M7.Cycles.TriDrift

/-!
# Detecting drift in M7 by comparing low bits

Whenever an even orbit returns to a previous low-bit prefix without
reaching an odd number the intervening program repeats forever.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

theorem inside (w : Word) : Double.Seven.start w < span w := by
  have t := same_input w
  have a := Double.pos w
  unfold span
  omega

theorem residue (w p : Word) :
    Double.Seven.start (w++p) % span w=Double.Seven.start w := by
  rw [start_append,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (inside _)]

theorem writes_low (h : Writes w p) :
    nth p.length (Double.Seven.start w) % span w = Double.Seven.start w := by
  rw [March.num h,residue]

theorem low_writes (pos : 0 < Double.Seven.start w)
    (a : EvenFor (m+1) (Double.Seven.start w))
    (p : nth m (Double.Seven.start w) % span w = Double.Seven.start w) :
    ∃ t, t.length=m ∧ Writes w t := by
  have h : 0<nth m (Double.Seven.start w) := by
    by_cases q : nth m (Double.Seven.start w) = 0
    · rw [q,Nat.zero_mod] at p; omega
    · omega
  obtain ⟨v,g⟩ := realize h a
  obtain ⟨r,s,e,l⟩ : ∃ r s, v=r++s ∧ r.length=w.length := by
    refine ⟨v.take w.length,v.drop w.length,(List.take_append_drop _ _).symm,?_⟩
    rw [List.length_take,g.len,Nat.min_eq_left (by omega)]
  subst v
  have b : span w=span r := by rw [span,span,l]
  rw [g.num,b,residue] at p
  have q : r=w := by
    apply mask_equal l
    unfold Double.Seven.start at p
    omega
  subst r
  have f := g.len
  rw [List.length_append] at f
  have t : s.length=m := by omega
  exact ⟨_,t,by rw [Writes,t]; exact g⟩

theorem low_iff (d : 0 < Double.Seven.start w) :
    (∃ t, t.length=m ∧ Writes w t) ↔
      EvenFor m (Double.Seven.start w) ∧
      nth m (Double.Seven.start w) % span w=Double.Seven.start w := by
  constructor
  · rintro ⟨_,rfl,u⟩
    exact ⟨March.safe u,writes_low u⟩
  · rintro ⟨g,p⟩
    refine low_writes d (fun j t => ?_) p
    by_cases q : j=m
    · have a := Nat.mod_add_div (nth m (Double.Seven.start w)) (span w)
      rw [p,span,Nat.pow_succ,Nat.mul_right_comm (2^w.length) 2,
        Double.Seven.start] at a
      rw [q,Double.Seven.start]; omega
    · exact g _ (by omega)

theorem low_live (d : 0 < Double.Seven.start w)
    (g : EvenFor (m+1) (Double.Seven.start w))
    (p : nth (m+1) (Double.Seven.start w) % span w=Double.Seven.start w)
    (k : Nat) : LiveAt (Double.Seven.start w + span w*k) := by
  obtain ⟨t,h,f⟩ := (low_iff d).mpr ⟨g,p⟩
  exact f.forever (by rintro rfl; contradiction) k

theorem digits_bound (l : 2^k ≤ n) (u : n < 2^(k+1)) (e : n%2=0) :
    ∃ w, n=Double.Seven.start (w++[O]) ∧ (w++[O]).length=k := by
  obtain ⟨w,rfl⟩ := representative (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) l) e
  obtain ⟨t,g⟩ := bit_length w
  refine ⟨_,rfl,?_⟩
  rw [List.length_append,List.length_cons,List.length_nil]
  rcases Nat.lt_trichotomy (w.length+1) k with h|h|h
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w.length+2 ≤ k by omega)
    exfalso; omega
  · exact h
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ w.length+1 by omega)
    exfalso; omega

theorem cylinder (l : 2^k ≤ n) (u : n < 2^(k+1)) (g : EvenFor (m+1) n)
    (p : nth (m+1) n % 2^(k+1)=n) :
    ∃ b, ∀ t, LiveAt (n+2^(k+1)*t) ∧
      nth (m+1) (n+2^(k+1)*t)=n+2^(k+1)*(b+2^(m+1)*t) := by
  obtain ⟨w,rfl,rfl⟩ := digits_bound l u (g 0 (by omega))
  obtain ⟨q,h,d⟩ := (low_iff (w:=w++[O]) (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) l)).mpr ⟨g,p⟩
  refine ⟨mask q,fun t => ⟨d.forever (by rintro rfl; contradiction) _,?_⟩⟩
  have a := d.affine t
  rwa [h] at a

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
