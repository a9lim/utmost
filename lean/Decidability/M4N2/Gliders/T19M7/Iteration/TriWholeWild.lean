import Decidability.M4N2.Gliders.T19M7.Iteration.TriWholePair

/-!
# Classifying nonregular P orbits by positive even M7 runs
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole

open Double Double.Seven Lap
open Buffer (powers)
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
local notation "M" => Double.Seven.start
variable {w x y u v t l : Word} {i h : Nat}
open Timer (Reg PairIn Insert times Ray ray)

theorem older (p : powers w i=some x) (q : Orbit x y) : Orbit w y := by
  obtain ⟨j,t⟩ := q
  exact ⟨i+j,by rw [returns p,t]⟩

theorem earlier (p : powers w i=some x) (q : Cert x) : Cert w := by
  rcases q with ⟨j,t⟩|t
  · exact .inl ⟨i+j,by rw [returns p,t]⟩
  · exact .inr (t.map (fun _ => older p))

theorem later_orbit (p : powers w i=some x) (q : powers w j=some y)
    (l : i≤j) : Orbit x y :=
  ⟨j-i,by rw [← returns p,show i+(j-i)=j by omega,q]⟩

theorem later (p : powers w i=some x) (q : Cert w) : Cert x := by
  rcases q with ⟨j,t⟩|t
  · exact .inl ⟨j,by rw [←returns p,Nat.add_comm,absent t]⟩
  obtain ⟨a,j,u,v,t,r,g⟩ := certificate t
  have b : ∀ k, i≤k → Orbit x (u++(times t k++v)) := by
    intro k h
    exact later_orbit p (j:=a+(j+1)*k) (by rw [returns r,copies g])
      (by have : k≤(j+1)*k := Nat.le_mul_of_pos_left k (Nat.succ_pos j); omega)
  have f : t≠[] := by
    have := length g
    simp only [List.length_append] at this
    exact List.length_pos_iff.mp (by omega)
  exact .inr ⟨_,_,b i (by omega),b (i+1) (by omega),
    u,times t i++v,t,f,rfl,by rw [times,List.append_assoc,List.append_assoc]⟩

theorem empty : powers [] 1=none := by rfl

theorem missed (p : ¬ Cert w) : Stable w := by
  intro i
  cases t : powers w i with
  | none => exact (p (.inl ⟨_,t⟩)).elim
  | some x =>
    cases x with
    | nil => exact (p (earlier t (.inl ⟨_,empty⟩))).elim
    | cons c x =>
      rcases bit c with rfl|rfl
      · exact (p (.inr (pair_zero t))).elim
      · exact ⟨_,rfl⟩

theorem exceptional (w : Word) :
    ¬Reg (Orbit w) ↔ ∃ v, powers w 2=some (I::I::v) ∧ Wild (M v) := by
  rw [regular]
  constructor
  · intro p
    obtain ⟨v,q,h⟩ := shift (missed p)
    refine ⟨v,q,h,fun t => ?_⟩
    obtain ⟨_,a⟩ := (bounded_iff _).mpr ⟨h,t⟩
    exact p (earlier q (.inr (to_pair a)))
  · rintro ⟨v,q,h⟩ p
    obtain ⟨_,a⟩ := (live_reg h.1).mp ((regular _).mpr (later q p))
    exact h.2 ⟨_,a.bounded⟩

theorem all (g : NoWild) (w : Word) : Reg (Orbit w) := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,a,t⟩ := (exceptional _).mp p
  exact t (g _ a)

theorem equivalent : (∀ w, Reg (Orbit w)) ↔ NoWild := by
  constructor
  · intro g n h
    obtain ⟨w,rfl⟩ := representative (n:=n) (h 0).1 (h 0).2
    obtain ⟨_,q⟩ := (live_reg h).mp (g _)
    exact ⟨_,q.bounded⟩
  · exact all

theorem pointwise (w : Word) : Reg (Orbit w) ↔
    ∀ v, powers w 2=some (I::I::v) → Finishes (M v) := by
  constructor
  · intro h v p
    exact from_cert (later p ((regular _).mp h))
  · intro t
    apply Classical.byContradiction
    intro q
    obtain ⟨v,p,g⟩ := (exceptional _).mp q
    exact (finishes_iff _).mp (t v p) g

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole
