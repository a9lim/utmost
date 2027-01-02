import Decidability.M4N2.Gliders.T19M7.Programs.TriBufferEnd

/-!
# An exact divergence test via two sequences of T19 hits
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {f₀ g₀ : Engine.Pair} {l₀ : Nat}

theorem extend_load (f : Engine.Pair) (k) :
    Travel.grow (load f k) (i e)=load f (k+2) := by
  obtain ⟨c,w⟩ := f
  cases c with
  | callT => simp only [load,Travel.grow,addData,assoc,pad]
  | go a => cases a <;> simp only [load,Travel.grow,addData,add,assoc,pad]

theorem more (p : Trace e (load f n) g) (a : total (load f n)=total g+k) :
    Trace e (load f (n+2)) (Travel.grow g (Band.tail k)) := by
  obtain ⟨d,l,h⟩ := p.lift
  rw [show k=d by omega,←extend_load]
  exact h e (i e)

theorem grow_weight (r : f.1≠go hit) (x) :
    total (Travel.grow f x)=total f+width x := by
  obtain ⟨c,w⟩ := f
  cases c with
  | go u =>
    cases u with
    | hit => exact (r rfl).elim
    | nextW | exit => simp only [Travel.grow,addData,add,total,mass,score,width_cat]; omega
  | callT => simp only [Travel.grow,addData,total,mass,width_cat]; omega

theorem at_hit (p : Trace e (load f n) (go hit,s)) : Nominal (load f n) :=
  ⟨_,p,.hit _,by
    have d := (untouched p).mpr rfl
    have z : End (load f n) := by
      change End ((load f n).1,(load f n).2)
      rw [d]; exact .hit _
    rw [z.unique p]⟩

theorem equal_next (p : Trace e (load f n) g) (a : total (load f n)=total g+k)
    (r : g.1≠go hit) :
    total (Travel.grow g (Band.tail k))=total (load f (n+2)) := by
  rw [←extend_load,grow_weight r,grow_weight (mt (untouched p).mp r),Band.size,width,width]; omega

theorem data_nominal (p : Trace e (load f n) (go v,[])) (r : v≠hit) :
    Nominal (load f (n+2)) := by
  obtain ⟨k,d,_⟩ := p.lift
  exact ⟨_,more p d,.data _,equal_next p d (by simp [r])⟩

theorem zeros_trace (k : Nat) (w : Word) :
    Trace e (callT (Block.zeros k e),w) (callT e,put O (2*k) w) := by
  induction k generalizing w with
  | zero => exact .same _
  | succ k ih =>
    have h : ∀ i, put O (i+2) w=put O i (O::O::w) := by
      intro i; induction i with
      | zero => rfl
      | succ i e => exact congrArg (O :: ·) e
    rw [Block.zeros,Nat.mul_succ,h]
    exact .more (.zero _ _) (ih _)

theorem even_nominal (p : Trace e (load f n) (callT e,s))
    (a : total (load f n)=total (callT e,s)+2*j) :
    Nominal (load f (n+2)) := by
  have t := more p a
  have r := equal_next p a (by simp)
  rw [Band.tail0] at t r
  refine ⟨_,(t.last (.one _ _)).join (zeros_trace j (I::O::s)),.empty _,?_⟩
  rw [←r]
  simp only [Travel.grow,addData,cat,total,mass,width,width_zero,length_put,List.length_cons]; omega

def OddLoss (f : Engine.Pair) (k : Nat) :=
  ∃ s j, Trace e (load f k) (callT e,s) ∧ total (load f k)=total (callT e,s)+(2*j+1)

theorem odd_loss (p : ¬Nominal (load f n)) (q : ¬Nominal (load f (n+2))) :
    OddLoss f n := by
  obtain ⟨g,t,h⟩ := negative (load f n)
  cases h with
  | hit => exact (p (at_hit t)).elim
  | data v =>
    cases v with
    | hit => exact (p (at_hit t)).elim
    | nextW | exit => exact (q (data_nominal t (by simp))).elim
  | empty s =>
    obtain ⟨k,d,_⟩ := t.lift
    rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact (q (even_nominal t d)).elim
    exact ⟨_,_,t,d⟩

theorem OddLoss.not_full (a : OddLoss f n) : ¬Nominal (load f n) := by
  obtain ⟨_,_,t,d⟩ := a
  rw [at_end t (.empty _)]
  omega

theorem odd_iff (f) : Blank f ↔ ∀ n, OddLoss f n := by
  rw [blank_iff]
  exact ⟨fun p n => odd_loss (p n) (p _),fun p n => (p n).not_full⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer
