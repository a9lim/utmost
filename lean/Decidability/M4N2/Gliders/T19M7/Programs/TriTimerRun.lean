import Decidability.M4N2.Gliders.T19M7.Programs.TriTimerWord

/-!
# Reading off a halt, sweep or the next restart word
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

def HaltsBy (j : Nat) (w : Word) :=
  ∃ k v u, k≤j ∧ March k w v ∧ Space.probe v 0=some (O::u)

theorem halt_next : HaltsBy (j+1) w ↔
    (∃ u, Space.probe w 0=some (O::u)) ∨
    ∃ u, Space.probe w 0=some (I::u) ∧ HaltsBy j u := by
  constructor
  · rintro ⟨k,v,u,l,g,h⟩
    cases k with
    | zero => cases g.zero; exact .inl ⟨_,h⟩
    | succ k =>
      obtain ⟨_,a,b⟩ := g.move
      exact .inr ⟨_,a,_,_,_,by omega,b,h⟩
  · rintro (⟨_,h⟩|⟨_,a,k,_,_,l,b,h⟩)
    · exact ⟨0,_,_,Nat.zero_le _,.done _,h⟩
    · exact ⟨k+1,_,_,by omega,.more a b,h⟩

theorem on_odd (g : F (M w)%2=1) : ∃ v, Space.probe w 0=some (O::v) := by
  cases h : Space.probe w 0 with
  | none => rw [(no_return _).mpr h] at g; contradiction
  | some v =>
    rw [(returned h).1] at g
    cases v with
    | nil => change (0:Nat)%2=1 at g; contradiction
    | cons a v =>
      rcases bit a with rfl|rfl
      · exact ⟨_,rfl⟩
      · rw [mi,Double.Seven.start] at g; exfalso; omega

theorem signal_iff (j w) : signal j w ↔ HaltsBy j w := by
  rw [time_iff]
  constructor
  · rintro ⟨i,l,q⟩
    induction i generalizing w j with
    | zero =>
      obtain ⟨_,u⟩ := on_odd q
      exact ⟨0,_,_,l,.done _,u⟩
    | succ i ih =>
      cases j with
      | zero => exfalso; omega
      | succ j =>
        rw [halt_next]
        cases h : Space.probe w 0 with
        | none =>
          rw [nth,(no_return _).mpr h,zero_nth] at q; contradiction
        | some v =>
          rw [nth,(returned h).1] at q
          cases v with
          | nil =>
            rw [show mask []=0 by rfl,zero_nth] at q; contradiction
          | cons a v =>
            rcases bit a with rfl|rfl
            · exact Or.inl ⟨_,rfl⟩
            rw [mi] at q
            exact Or.inr ⟨_,rfl,ih j v (by omega) q⟩
  · rintro ⟨i,_,_,l,g,h⟩
    refine ⟨i,l,?_⟩
    rw [nth_sum,g.num,nth,nth,(returned h).1,mo,Double.Seven.start]; omega

theorem finished (h : Space.probe w 0=some v) : v.length=w.length+2 := by
  rw [Space.probe,put,List.append_nil] at h
  exact Space.prefix_cost _ h

theorem found (g : March (j+2) w v) :
    Space.probe (prefixAt (j+2) ++ w) 0 =
      (Space.probe v 0).map (fun u => I::I::u) := by
  have f : EvenFor (j+2) (F (M w)) := by
    intro i p
    have d : nth (j+2) (M w)%2=0 := by
      rw [g.num,Double.Seven.start]; omega
    change nth (i+1) (M w)%2=0
    by_cases q : i+1=j+2
    · rw [q]; exact d
    · exact g.safe _ (by omega)
  have a := arithmetic j w
  rw [read f,nth_sum,g.num,nth,nth] at a
  cases h : Space.probe v 0 with
  | none =>
    rw [(no_return _).mpr h] at a
    exact (no_return _).mp (a.trans rfl)
  | some u =>
    rw [(returned h).1] at a
    have p := (returned h).2
    rw [(returned h).1] at p
    cases t : Space.probe (prefixAt (j+2) ++ w) 0 with
    | none =>
      have d := (no_return _).mpr t
      rw [←input,a] at d; omega
    | some y =>
      have d := (returned t).1
      rw [←input,a] at d
      change some y=some (I::I::u)
      congr 1
      apply Travel.mask_equal
      · rw [finished t,List.length_append,longer,List.length_cons,List.length_cons,
          finished h,g.len]
        omega
      · exact d.symm

theorem March_tail (h : March (j+1) w v) :
    ∃ u, March j w u ∧ Space.probe u 0=some (I::v) := by
  induction j generalizing w with
  | zero =>
    obtain ⟨_,p,g⟩ := h.move
    cases g.zero
    exact ⟨_,.done _,p⟩
  | succ j ih =>
    obtain ⟨_,p,g⟩ := h.move
    obtain ⟨_,a,b⟩ := ih g
    exact ⟨_,.more p a,b⟩

theorem survive (h : ¬signal j w) (g : 0<test j w) : ∃ v, March (j+1) w v := by
  rw [residual h] at g
  apply Lap.realize (by omega)
  intro i l
  cases i with
  | zero => rw [nth,Double.Seven.start]; omega
  | succ i =>
    rw [signal,test_eq,test_eq] at h
    exact (clear_iff _ _).mp h i (by omega)

theorem continuation (h : ¬signal (j+2) w) (g : 0<test (j+2) w) :
    ∃ v, March (j+3) w v ∧ Space.probe (prefixAt (j+2) ++ w) 0=some (I::I::I::v) := by
  obtain ⟨v,a⟩ := survive h g
  obtain ⟨u,b,c⟩ := March_tail a
  exact ⟨v,a,by rw [found b,c]; rfl⟩

theorem sweep (e : EvenFor (j+1) (F (M w))) (g : nth (j+1) (M w)=0) :
    ∃ k, k≤j ∧ Budget.Sweeps w k := by
  induction j generalizing w with
  | zero => exact ⟨0,Nat.le_refl _,.out ((no_return _).mp g)⟩
  | succ j ih =>
    cases t : Space.probe w 0 with
    | none => exact ⟨0,Nat.zero_le _,.out t⟩
    | some v =>
      have d := (returned t).1
      have a : F (M w)%2=0 := e 0 (Nat.succ_pos _)
      cases v with
      | nil => have := finished t; rw [List.length_nil] at this; exfalso; omega
      | cons i v =>
        rcases bit i with rfl|rfl
        · rw [d,mo,Double.Seven.start] at a; exfalso; omega
        · rw [mi] at d
          rw [nth,d] at g
          obtain ⟨k,l,x⟩ := ih (w:=v) (by
            intro b t
            rw [←d]; exact e (b+1) (by omega)) g
          exact ⟨k+1,by omega,.next t x⟩

theorem off (h : ¬signal j w) (g : test j w=0) :
    ∃ k, k≤j ∧ Budget.Sweeps w k := by
  rw [residual h] at g
  rw [signal,test_eq,test_eq] at h
  exact sweep ((clear_iff _ _).mp h) (by omega)

theorem first (h : Space.probe (prefixAt (j+2)++w) 0=some v) :
    ∃ u, v=I::u ∧ test (j+2) w=mask u := by
  have t := (returned h).1
  rw [←input,arithmetic] at t
  cases v with
  | nil => have := finished h; rw [List.length_nil] at this; exfalso; omega
  | cons i u =>
    rcases bit i with rfl|rfl
    · rw [mo,show M u=2*mask u by rfl] at t; exfalso; omega
    · rw [mi,show M u=2*mask u by rfl] at t
      exact ⟨_,rfl,by rw [test_eq]; omega⟩

def ten (j : Nat) (w : Word) :=
  ∃ u, Space.probe (prefixAt j++w) 0=some (I::O::u)

theorem ten_iff (j w) : ten (j+2) w ↔ test (j+2) w%2=1 := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,a,b⟩ := first h
    cases a
    rw [b,mo,Double.Seven.start]; omega
  · intro a
    cases h : Space.probe (prefixAt (j+2)++w) 0 with
    | none => rw [test,bits,h] at a; contradiction
    | some v =>
      obtain ⟨u,rfl,d⟩ := first h
      rw [d] at a
      cases u with
      | nil => change (0:Nat)%2=1 at a; contradiction
      | cons i u =>
        rcases bit i with rfl|rfl
        · exact ⟨_,h⟩
        · rw [mi,Double.Seven.start] at a; exfalso; omega

theorem two (j w) : ten (j+2) w ∨ ten (j+3) w ↔ HaltsBy (j+2) w := by
  rw [ten_iff j,ten_iff (j+1)]
  exact signal_iff _ _

theorem stop (h : ¬(ten (j+2) w ∨ ten (j+3) w))
    (p : Space.probe (prefixAt (j+2)++w) 0=none) :
    ∃ k, k≤j+2 ∧ Budget.Sweeps w k := by
  rw [ten_iff j,ten_iff (j+1)] at h
  exact off h (by rw [test,bits,p]; rfl)

theorem resume (h : ¬(ten (j+2) w ∨ ten (j+3) w))
    (p : Space.probe (prefixAt (j+2)++w) 0=some u) :
    ∃ v, March (j+3) w v ∧ u=I::I::I::v := by
  rw [ten_iff j,ten_iff (j+1)] at h
  have d := (returned p).2
  rw [←input,arithmetic] at d
  obtain ⟨v,a,b⟩ := continuation h (by rw [test_eq]; omega)
  rw [p] at b
  exact ⟨_,a,Option.some.inj b⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
