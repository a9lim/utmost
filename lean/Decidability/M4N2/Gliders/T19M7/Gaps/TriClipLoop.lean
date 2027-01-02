import Decidability.M4N2.Gliders.T19M7.Gaps.TriClip

/-!
# Truncated cycles of M7 and bounded searches for dependency cycles
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

open Dependency

theorem Box.within (g : Box m f) : Within (m+2) f :=
  fun _ _ h => Nat.add_le_add_right (g h) _

theorem Writes.capped (a : Writes w p) (h : p≠[]) (t : Box m (Enter w))
    (c : IsSelf (m+2)) : nth p.length (Double.Seven.start w)=Double.Seven.start w := by
  obtain ⟨j,s,rfl,u⟩ := a.marked h
  have g : Goes (Enter (wrap j s)) (Site j (s++p)) := by
    exact (Travel.init j s).join (after_site u.go (by
      have := List.length_pos_iff.mpr h
      rw [wrap_length,wrap_length,List.length_append]; omega))
  have o := all_turns (only_sites u (t.after g).within.remove c)
  rw [March.num a,o,append_bar]

theorem exact_length (p : 0<n) (g : n%2=0) (l : n < 2^(m+1)) :
    ∃ w, n=Double.Seven.start w ∧ w.length=m := by
  obtain ⟨w,rfl⟩ := representative p g
  refine ⟨((w++[O])++bar m).take m,?_,?_⟩
  · rw [← start_take,append_bar,clip_id l]
  · rw [List.length_take,List.length_append,bar_len]; omega

theorem Safe.positive (h : Safe m n) : 0<n := clip_pos (h 0).1

theorem Safe.even (h : Safe m n) : n%2=0 := by
  have e := (h 0).2
  rwa [atBit,clip_bit] at e

theorem Safe.live (h : Safe m n) : LiveAt n := by
  obtain ⟨w,rfl⟩ := representative h.positive h.even
  exact h.keeps.live

theorem Safe.project (h : Safe m n) (j) : atBit m j n=clip m (nth j n) := by
  obtain ⟨w,rfl⟩ := representative h.positive h.even
  exact (h.keeps.project j).1

theorem Safe.on_orbit (h : Safe m n) (j) : Safe m (nth j n) := by
  intro i
  rw [atBit_step ((h.project j).symm.trans (clip_id (atBit_lt _ _ _)).symm)]
  exact h.tail j i

theorem Safe.cycle (h : Safe m n) (p : atBit m (j+1) n=n) (c : IsSelf (m+2)) :
    Cycle (j+1) n := by
  have l := atBit_lt m (j+1) n
  rw [p] at l
  obtain ⟨w,rfl,rfl⟩ := exact_length h.positive h.even l
  have e : EvenFor (j+1) (Double.Seven.start w) := fun i _ => (h.live i).2
  rw [h.project] at p
  obtain ⟨q,f,d⟩ := (low_iff (w:=w) h.positive).mpr ⟨e,p⟩
  refine ⟨h.positive,?_,e⟩
  rw [← f]
  exact d.capped (by rintro rfl; contradiction) h.keeps.box c

theorem march_affine (a : Space.probe w 0=some (I::s)) (k : Nat) :
    Double.Seven.B (Double.Seven.start w + span w*k) =
      Double.Seven.B (Double.Seven.start w) + 2*(span w*k) := by
  have t : March 1 w s := .more a (.done _)
  let suffix := Sister.flip (Double.bits k k)
  have f : mask suffix=k := by rw [mask,show suffix=_ from rfl,Sister.flip_twice,digits (Nat.le_refl _)]
  have g : Double.Seven.B (Double.Seven.start (w++suffix)) = Double.Seven.start (s++suffix) :=
    (t.append suffix).num
  have e : Double.Seven.B (Double.Seven.start w) = Double.Seven.start s := t.num
  have l : span s=2*span w := by rw [span,span,size a,Nat.pow_succ,Nat.mul_comm]
  rw [start_append,start_append,f,← e,l,Nat.mul_assoc] at g
  exact g

theorem Safe.affine (h : Safe m n) :
    Double.Seven.B n + 2 * clip m n = Double.Seven.B (clip m n) + 2 * n := by
  have g := h.tail 0
  change Safe m (clip m n) at g
  obtain ⟨w,e,l⟩ := exact_length g.positive g.even (clip_lt m n)
  rw [e] at g
  obtain ⟨s,a⟩ := g.keeps.adv
  have t := march_affine a (n / 2^(m+1))
  have b : clip m n + 2^(m+1)*(n/2^(m+1))=n := Nat.mod_add_div n _
  rw [span,l,← e,b] at t
  omega

theorem Safe.large (h : Safe m n) (l : 2^(m+1)≤n) : n<Double.Seven.B n := by
  have p := h.affine
  have d : 0 < Double.Seven.B (clip m n) := clip_pos (h 1).1
  have t := Nat.mod_lt n (Nat.two_pow_pos (m+1))
  have u : clip m n + 2^(m+1) ≤ n := by
    have r := Nat.mod_add_div n (2^(m+1))
    have s := Nat.mul_le_mul_left (2^(m+1)) (Nat.div_pos l (Nat.two_pow_pos _))
    rw [Nat.mul_one] at s
    unfold clip; omega
  have := clip_lt m n
  omega

theorem Safe.runaway (h : Safe m n) (l : 2^(m+1)≤n) (j : Nat) : n+j≤nth j n := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have := (h.on_orbit j).large (by omega)
    rw [nth_sum,nth,nth]; omega

theorem Safe.below (h : Safe m n) (p : Cycle (j+1) n) : Below (m+1) n := by
  intro i
  by_cases a : nth i n<2^(m+1)
  · exact a
  have d := (h.on_orbit i).runaway (by omega) (j+1)
  rw [← nth_sum,Nat.add_comm i,nth_sum,p.2.1] at d
  omega

theorem Safe.classify (h : Safe m n) (p : atBit m (j+1) n=n)
    (c : IsSelf (m+2)) (f : Known (m+1)) : ∃ t, n=root t := by
  have b := h.cycle p c
  exact f.classify b (h.below b)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
