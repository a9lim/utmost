import Decidability.M4N2.Gliders.T19M7.Cycles.TriCut

/-!
# Periodic even B orbits are exactly repetitions with turns pending

The period in these statements is any positive period, including
multiples of the least one.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

def EvenFor (k n : Nat) := ∀ j, j<k → nth j n % 2=0

def Cycle (k n : Nat) := 0<n ∧ nth k n=n ∧ EvenFor k n

theorem March.safe (p : March k w s) : EvenFor k (Double.Seven.start w) := by
  induction p with
  | done => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | more a _ ih =>
    intro j h
    cases j with
    | zero => rw [nth,Double.Seven.start]; omega
    | succ j => rw [nth,(returned a).1,mi]; exact ih j (by omega)

theorem March.pos (p : March (k+1) w s) : 0 < Double.Seven.start w := by
  obtain ⟨_,h,_⟩ := p.move
  have t := (returned h).2
  by_cases r : Double.Seven.start w = 0
  · rw [r,Double.Seven.zero] at t; contradiction
  · omega

theorem realize (p : 0 < nth k (Double.Seven.start w))
    (h : EvenFor (k+1) (Double.Seven.start w)) : ∃ t, March k w t := by
  induction k generalizing w with
  | zero => exact ⟨_,.done _⟩
  | succ k ih =>
    rw [nth] at p
    have d : 0 < Double.Seven.B (Double.Seven.start w) := by
      by_cases a : Double.Seven.B (Double.Seven.start w)=0
      · rw [a,zero_nth] at p; contradiction
      · omega
    have b : Double.Seven.B (Double.Seven.start w)%2=0 := h 1 (by omega)
    cases t : Space.probe w 0 with
    | none => rw [(no_return _).mpr t] at d; contradiction
    | some v =>
      have f := (returned t).1
      cases v with
      | nil => rw [f] at d; exact False.elim (Nat.lt_irrefl 0 d)
      | cons j v =>
        rcases bit j with rfl|rfl
        · rw [f,mo,Double.Seven.start] at b; exfalso; omega
        · rw [mi] at f
          rw [f] at p
          obtain ⟨_,q⟩ := ih p (by
            intro a l
            rw [← f]
            exact h (a+1) (by omega))
          exact ⟨_,.more t q⟩

theorem Wave.cycle (p : Wave (k+1) w) : Cycle (k+1) (Double.Seven.start w) := by
  unfold Wave at p
  exact ⟨p.pos,p.num.trans (append_bar w _),p.safe⟩

theorem wave_iff (k : Nat) (w : Word) :
    Wave (k+1) w ↔ Cycle (k+1) (Double.Seven.start w) := by
  refine ⟨Wave.cycle,?_⟩
  rintro ⟨p,h,s⟩
  have g : EvenFor (k+2) (Double.Seven.start w) := by
    intro j u
    by_cases c : j=k+1
    · rw [c,h,Double.Seven.start]; omega
    · exact s _ (by omega)
  obtain ⟨t,a⟩ := realize (by rw [h]; exact p) g
  have d : t=w++bar (k+1) := by
    apply mask_equal
    · rw [a.len,List.length_append,bar_len]
    · have r := a.num
      rw [h,Double.Seven.start,Double.Seven.start] at r
      rw [mask_app,bar_mask]; omega
  rw [d] at a; exact a

theorem representative (p : 0<n) (g : n%2=0) :
    ∃ w, n=Double.Seven.start (w++[O]) := by
  have t : mask (Sister.flip (Double.bits (n/2) (n/2)))=n/2 := by
    rw [mask,Sister.flip_twice,digits (Nat.le_refl _)]
  obtain ⟨w,d⟩ := trim _ (by rw [t]; omega)
  exact ⟨w,by rw [Double.Seven.start,← d,t]; omega⟩

theorem Cycle.canonical (g : Cycle (k+1) n) :
    ∃ w, n=Double.Seven.start (w++[O]) ∧ Wave (k+1) (w++[O]) := by
  obtain ⟨w,rfl⟩ := representative g.1 (g.2.2 0 (by omega))
  exact ⟨_,rfl,(wave_iff _ _).mpr g⟩

theorem Cycle.rotate (g : Cycle (k+1) n) :
    ∃ w x, n=Double.Seven.start (w++[O]) ∧ Full w (exit x) ∧ Repeat (k+1) x ∧
       w.length+1 ≤ width x ∧ width x ≤ w.length+1+k := by
  obtain ⟨w,rfl,q⟩ := g.canonical
  obtain ⟨x,a,d,p⟩ := wave_call q
  exact ⟨_,_,rfl,a,d,p⟩

theorem Repeat.rotate (p : Repeat (m+1) x) :
    ∃ w, Cycle (m+1) (Double.Seven.start w) ∧ Goes (Enter w) (callT x,bar (m+1)) ∧
       width x ≤ w.length ∧ w.length ≤ width x+m := by
  obtain ⟨_,a,t,h⟩ := call_wave p
  exact ⟨_,a.cycle,t,h⟩

theorem periodic (m : Nat) :
    (∃ n, Cycle (m+1) n) ↔ ∃ x, Repeat (m+1) x := by
  constructor
  · rintro ⟨_,d⟩
    obtain ⟨_,_,_,_,t,_⟩ := d.rotate
    exact ⟨_,t⟩
  · rintro ⟨_,p⟩
    obtain ⟨_,a,_⟩ := p.rotate
    exact ⟨_,a⟩

theorem Cycle.peak (c : Cycle (k+1) n) (h : Double.Seven.B n ≤ n) :
    ∃ w x, n=Double.Seven.start (w++[O]) ∧ Full w (exit x) ∧ Repeat (k+1) x ∧
      2^width x ≤ n ∧ n < 2^(width x+1) := by
  obtain ⟨w,rfl,p⟩ := c.canonical
  obtain ⟨x,d,r,l,_⟩ := wave_call p
  have t : Space.probe w 0 = none := by
    cases t : Space.probe w 0 with
    | none => rfl
    | some u =>
      rw [Space.probe,put,List.append_nil] at t
      obtain ⟨v,a,_⟩ := March.move p
      have b := Sister.local_call t [O]
      cases u with
      | nil =>
        rw [b] at a
        cases (List.cons.inj (Option.some.inj a)).1
      | cons j u =>
        rw [b,List.cons_append] at a
        obtain ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj a)
        have len := Space.prefix_cost _ t
        rw [List.length_cons] at len
        have h₁ := (bit_length u).1
        have h₂ := (bit_length w).2
        rw [(returned b).1,List.cons_append,mi] at h
        rw [show u.length+1=w.length+2 by omega] at h₁
        exfalso; omega
  obtain ⟨_,g,_,b⟩ := on_failure t
  cases g.det d
  rw [score] at b
  have a : width x=w.length+1 := by omega
  exact ⟨_,_,rfl,d,r,by rw [a]; exact bit_length _⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
