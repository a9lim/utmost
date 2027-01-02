import Decidability.M4N2.Gliders.T19M7.Iteration.TriWholeLive

/-!
# An insertion test on whole P words is exact on live M7 inputs
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole

open Double Double.Seven Lap
open Buffer (powers)
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
local notation "M" => Double.Seven.start
variable {w x y u v t l : Word} {i h : Nat}
open Timer (Reg PairIn Insert times Ray ray)

theorem strip (p : Insert (I::x) (I::y)) : Insert x y := by
  obtain ⟨u,v,t,h,a,b⟩ := p
  cases u with
  | nil =>
    cases t with
    | nil => contradiction
    | cons c t =>
      simp only [List.nil_append,List.cons_append] at a b
      cases a
      cases b
      exact ⟨[],x,t++[I],by simp,rfl,by simp⟩
  | cons c u =>
    simp only [List.cons_append] at a b
    cases a; cases b
    exact ⟨u,v,t,h,rfl,rfl⟩

theorem sampled (p : LiveAt (M w)) (h : Orbit (I::I::w) x) :
    ∃ i v, x=I::I::v ∧ March (2*i) w v := by
  obtain ⟨i,g⟩ := h
  obtain ⟨v,q⟩ := Lap.realize (p (2*i)).1 (fun j _ => (p j).2)
  exact ⟨i,_,Option.some.inj (g.symm.trans (sample p q)),q⟩

theorem safe (p : LiveAt (M w)) (h : PairIn (Orbit (I::I::w))) :
    ∃ m, Safe m (M w) := by
  obtain ⟨_,_,a,b,t⟩ := h
  obtain ⟨_,_,rfl,u⟩ := sampled p a
  obtain ⟨_,_,rfl,v⟩ := sampled p b
  exact Timer.certificate u v (strip (strip t))

theorem from_light (p : LiveAt (M w)) (g : March 1 w v)
    (t : Timer.Light v x) : Orbit (I::I::w) (I::I::x) := by
  obtain ⟨k,d⟩ := t.march
  have b := Timer.link g d
  rw [show 1+(2*k+3)=2*(k+2) by omega] at b
  exact ⟨_,sample p b⟩

theorem to_pair (h : Safe m (M w)) : PairIn (Orbit (I::I::w)) := by
  have p := h.live
  obtain ⟨v,g⟩ := Lap.realize (p 1).1 (fun i _ => (p i).2)
  have f : Safe m (M v) := h.move (by rw [h.project,g.num])
  obtain ⟨x,y,s,t,a⟩ := (Timer.insert_iff v).mp ⟨_,f⟩
  exact ⟨_,_,from_light p g s,from_light p g t,a.prepend [I,I]⟩

theorem live_reg (p : LiveAt (M w)) :
    Reg (Orbit (I::I::w)) ↔ ∃ m, Safe m (M w) := by
  constructor
  · intro h
    rcases (regular _).mp h with ⟨i,t⟩|t
    · obtain ⟨_,r⟩ := stable p i; rw [t] at r; contradiction
    · exact safe p t
  · rintro ⟨_,q⟩; exact from_pair (to_pair q)

theorem finite_num (e : EvenFor (2*j+1) n) :
    run j (4*n)=4*nth (2*j) n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have t : F (nth (2*j) n)%2=0 := by
      have g := e (2*j+1) (by omega)
      rwa [nth_sum,nth,nth] at g
    rw [sum_run,run,run,ih (fun i l => e i (by omega)),Timer.four t,
      Nat.mul_succ,nth_sum,nth,nth,nth]
    omega

theorem finite_sample (g : March (2*j) w x) :
    powers (I::I::w) j=some (I::I::x) := by
  have b : EvenFor (2*j+1) (M w) := by
    intro i a
    by_cases h : i<2*j
    · exact g.safe _ h
    · rw [show i=2*j by omega,g.num,Double.Seven.start]; omega
  by_cases z : j=0
  · subst j
    cases (March.zero g)
    rfl
  have l : 0<M x := by
    have v := g
    rw [show 2*j=2*j-1+1 by omega] at v
    obtain ⟨u,_,r⟩ := Timer.March_tail v
    have := returned r
    rw [mi] at this; omega
  have t := finite_num b
  rw [←two,arithmetic,g.num,←two] at t
  cases h : powers (I::I::w) j with
  | none =>
    rw [h] at t
    change 0=M _ at t
    rw [two] at t
    exfalso; omega
  | some y =>
    rw [h] at t
    change M y=M _ at t
    apply congrArg some
    apply Travel.mask_equal
    · rw [length h,List.length_cons,List.length_cons,List.length_cons,List.length_cons,g.len]
      omega
    unfold Double.Seven.start at t; omega

theorem cases_finite (w j) :
    Finishes (M w) ∨ ∃ x, March (2*j) w x ∧ powers (I::I::w) j=some (I::I::x) := by
  rcases After.cases_even (2*j+1) (M w) with a | ⟨_,_,p⟩
  · by_cases c : nth (2*j) (M w)=0
    · exact .inl (Timer.done_off c)
    obtain ⟨_,d⟩ := Lap.realize (Nat.pos_of_ne_zero c) a
    exact .inr ⟨_,d,finite_sample d⟩
  · exact .inl (Timer.done_hit ⟨_,p⟩)

theorem from_cert (g : Cert (I::I::w)) : Finishes (M w) := by
  rcases g with ⟨i,p⟩|⟨x,y,⟨i,p⟩,⟨j,q⟩,t⟩
  · rcases cases_finite w i with h|⟨_,_,u⟩
    · exact h
    · rw [p] at u; contradiction
  · rcases cases_finite w i with h|⟨_,a,u⟩
    · exact h
    rcases cases_finite w j with h|⟨_,b,v⟩
    · exact h
    cases Option.some.inj (p.symm.trans u)
    cases Option.some.inj (q.symm.trans v)
    obtain ⟨_,s⟩ := Timer.certificate a b (strip (strip t))
    exact Timer.done_small s.bounded

theorem stops_of_regular (g : ∀ w, Reg (Orbit w)) : Stops := by
  intro n
  by_cases z : n=0
  · exact Timer.done_off (i:=0) z
  by_cases a : n%2=1
  · exact Timer.done_hit ⟨0,a⟩
  obtain ⟨w,rfl⟩ := representative (n:=n) (by omega) (by omega)
  exact from_cert ((regular _).mp (g _))

def decideB (g : ∀ w, Reg (Orbit w)) := Lap.solve (stops_of_regular g)

theorem machine (g : ∀ w, Reg (Orbit w)) :
    Utmost.MachineDecidedBy Sister.M
      (Sister.decideWith (Double.Seven.checks (Lap.oracle (stops_of_regular g)))) :=
  Lap.decided (stops_of_regular g)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole
