import Decidability.M4N2.Gliders.T19M7.Fixed.TriResidue

/-!
# Paying for positive boundary events with a finite suffix

Each extra unit in the M7 trit interpreter costs one unit of the
T19 suffix. At zero credit the next such event loses one unit instead.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {f₀ g₀ : Engine.Pair} {l₀ : Nat}

def pad : Nat → W
 | 0 => o e
 | 1 => t e
 | n+2 => cat (pad n) (i e)

theorem low (n : Nat) : pad (2*n)=o (Block.ones n e) ∧
    pad (2*n+1)=t (Block.ones n e) := by
  have a : ∀ n, cat (Block.ones n e) (i e) = Block.ones (n+1) e := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Block.ones,cat,ih]; rfl
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2+1=2*n+1+2 by omega,pad,pad,
      ih.1,ih.2,cat,cat,a]
    exact ⟨rfl,rfl⟩

theorem size (n) : width (pad n)=n+2 := by
  rcases natCases n with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [(low _).1,width,width_one,width]; omega
  · rw [(low _).2,width,width_one,width]; omega

theorem spend (n) : shift (pad (n+1))=i (pad n) := by
  rcases natCases n with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [(low _).2,(low _).1]; rfl
  · rw [show 2*m+1+1=2*(m+1) by omega,(low (m+1)).1,(low m).2]; rfl

theorem charge (x : W) :
    ∃ d, d≤1 ∧ width (push x)=width x+1+d ∧
      (∀ k, shift (cat x (pad (k+d)))=cat (push x) (pad k)) ∧
      (d=1 → width (shift (cat x (pad 0)))=width (cat x (pad 0))) := by
  induction x with
  | e => exact ⟨1,by decide,rfl,spend,fun _ => rfl⟩
  | i | t => exact ⟨0,by decide,by simp only [push,jump,width],
      fun _ => rfl,by intro; contradiction⟩
  | o x ih =>
    obtain ⟨d,a,b,c,h⟩ := ih
    refine ⟨d,a,?_,fun k => congrArg i (c k),fun u => congrArg (·+2) (h u)⟩
    change width (push x)+2=width x+2+1+d
    omega

abbrev load (f : Engine.Pair) (n : Nat) := Travel.grow f (pad n)

def Lost (f : Engine.Pair) := ∃ g, Hop e f g ∧ total g<total f

theorem padded_step (a : Hop (i e) f g) :
    ∃ d, d≤1 ∧ total g=total f+d ∧
      (∀ k, Hop e (load f (k+d)) (load g k)) ∧ (d=1 → Lost (load f 0)) := by
  cases a with
  | zero | one | turnN | turnD | tickN =>
    refine ⟨0,by decide,?_,fun _ => ?_,by intro; contradiction⟩
    all_goals first | constructor | simp only [total,mass,score,width,List.length_cons] <;> omega
  | marker x s =>
    obtain ⟨d,a,b,c,h⟩ := charge x
    refine ⟨d,a,?_,?_,?_⟩
    · simp only [total,mass,width,score,← show push = jump (i e) from rfl]; omega
    · intro k
      simp only [load,Travel.grow,addData,add,cat,← show push = jump (i e) from rfl,← c]
      exact .marker _ _
    · intro p
      refine ⟨_,.marker _ _,?_⟩
      simp only [load,Travel.grow,addData,cat,total,mass,score,width,←show shift=jump e from rfl,h p]
      omega
  | tickD x s =>
    obtain ⟨d,a,b,c,h⟩ := charge x
    refine ⟨d,a,?_,?_,?_⟩
    · simp only [total,mass,score,List.length_cons,← show push = jump (i e) from rfl]; omega
    · intro k
      simp only [load,Travel.grow,addData,add,←show push = jump (i e) from rfl,← c]
      exact .tickD _ _
    · intro p
      refine ⟨_,.tickD _ _,?_⟩
      simp only [load,Travel.grow,addData,add,total,mass,score,List.length_cons,←show shift=jump e from rfl,h p]
      omega

theorem carry_trace (t : Trace (i e) f g) (k) :
    Trace e (load f (k+(total g-total f))) (load g k) := by
  induction t generalizing k with
  | same => rw [Nat.sub_self,Nat.add_zero]; exact .same _
  | @more a b c p q ih =>
    obtain ⟨d,_,h,u,_⟩ := padded_step p
    have := q.mono
    rw [show k+(total c-total a)=k+(total c-total b)+d by omega]
    exact .more (u _) (ih _)

inductive End : Engine.Pair → Prop where
 | data (v : Tri.Result) : End (go v,[])
 | empty (w : Word) : End (callT e,w)
 | hit (w : Word) : End (go Tri.Result.hit,w)

theorem End.no (p : End f) (a : Hop b f g) : False := by cases p <;> cases a

theorem End.unique (p : End f) (a : Trace b f g) : f=g := by
  cases a with
  | same => rfl
  | more d => exact (p.no d).elim

theorem End.join (u : Trace b f g) (v : Trace b f h) (p : End g) (q : End h) : g=h := by
  rcases u.aligned v with a|a
  · exact p.unique a
  exact (q.unique a).symm

theorem upright (b : W) (f : Engine.Pair) : End f ∨ ∃ g, Hop b f g := by
  obtain ⟨c,w⟩ := f
  cases c with
  | callT x =>
    cases x with
    | e => exact .inl (.empty _)
    | o => exact .inr ⟨_,.zero _ _⟩
    | i => exact .inr ⟨_,.one _ _⟩
    | t => exact .inr ⟨_,.marker _ _⟩
  | go r =>
    cases w with
    | nil => exact .inl (.data _)
    | cons a w =>
      rcases bit a with rfl|rfl <;> cases r
      all_goals first | exact .inl (.hit _) | exact .inr ⟨_,.turnD _ _⟩ |
        exact .inr ⟨_,.turnN _ _⟩ | exact .inr ⟨_,.tickD _ _⟩ | exact .inr ⟨_,.tickN _ _⟩

theorem dry (p : Hop (i e) f g) (k) :
    Lost (load f k) ∨ ∃ j, total g+j=total f+k ∧ Hop e (load f k) (load g j) := by
  obtain ⟨d,l,v,u,t⟩ := padded_step p
  by_cases a : d≤k
  · exact .inr ⟨k-d,by omega,by simpa only [Nat.sub_add_cancel a] using u (k-d)⟩
  rw [show k=0 by omega]
  exact .inl (t (by omega))

def Done (f : Engine.Pair) (d : Nat) :=
  ∃ g, Trace (i e) f g ∧ End g ∧ total g = total f+d

def Nominal (f : Engine.Pair) :=
  ∃ g, Trace e f g ∧ End g ∧ total g = total f

theorem back (a : Trace e f₀ h) (q : End h) (l : total h=total f₀)
    (u : f₀=load f k) : ∃ d, d≤k ∧ Done f d := by
  induction a generalizing f k with
  | same =>
    subst_vars
    rcases upright (i e) f with b|⟨_,b⟩
    · exact ⟨0,Nat.zero_le _,_,.same _,b,rfl⟩
    rcases dry b k with ⟨_,z,_⟩|⟨_,_,z⟩ <;> exact (q.no z).elim
  | @more aa b c p r ih =>
    subst aa
    rcases upright (i e) f with g|⟨g,b'⟩
    · exact ⟨0,Nat.zero_le _,_,.same _,g,rfl⟩
    obtain ⟨_,e₁,_⟩ := p.lift
    obtain ⟨_,e₂,_⟩ := r.lift
    rcases dry b' k with ⟨_,z,bad⟩|⟨j,t,u⟩
    · rw [z.det p] at bad; exfalso; omega
    obtain ⟨d,a,h,f',u',g'⟩ := ih q (by omega) (p.det u)
    have := b'.mono
    exact ⟨total h-total f,by omega,_,.more b' f',u',by omega⟩

theorem no_hit (a : Hop b f g) : f.1≠go hit ∧ g.1≠go hit := by cases a <;> simp

theorem untouched (a : Trace b f g) : f.1=go hit ↔ g.1=go hit := by
  induction a with
  | same => exact Iff.rfl
  | more p _ ih =>
    rw [←ih]
    exact iff_of_false (no_hit p).1 (no_hit p).2

theorem weight (r : f.1≠go hit) (k) : total (load f k)=total f+k+2 := by
  obtain ⟨c,w⟩ := f
  cases c with
  | go v =>
    cases v with
    | hit => exact (r rfl).elim
    | nextW | exit => simp only [total,mass,load,Travel.grow,addData,add,score,width_cat,size]; omega
  | callT => simp only [total,mass,load,Travel.grow,addData,width_cat,size]; omega

theorem End.padded (p : End f) : Nominal (load f 0) := by
  cases p with
  | data r => exact ⟨_,.same _,.data _,rfl⟩
  | hit w => exact ⟨_,.same _,.hit _,rfl⟩
  | empty w =>
    refine ⟨_,(Hop.zero _ _).trace,.empty _,?_⟩
    change 1 + (O::O::w).length = 3+w.length
    rw [List.length_cons,List.length_cons]; omega

theorem Done.at_cost (p : Done f d) : Nominal (load f d) := by
  obtain ⟨g,t,a,h⟩ := p
  have b := carry_trace t 0
  rw [h,Nat.add_sub_cancel_left,Nat.zero_add] at b
  obtain ⟨u,v,z,l⟩ := a.padded
  refine ⟨_,b.join v,z,?_⟩
  rcases (show f.1=go hit ∨ f.1≠go hit by
    cases f.1 with
    | go r => cases r <;> simp
    | callT => simp) with q|q
  · have e : End f := by cases f; simp only at q; rw [q]; exact .hit _
    cases e.unique t
    rw [show d=0 by omega]; exact l
  have p := mt (untouched t).mpr q
  rw [l,weight p,weight q,h]

theorem Nominal.bound (g : Nominal (load f n)) : ∃ d, d≤n ∧ Done f d := by
  obtain ⟨_,p,q,l⟩ := g
  exact back p q l rfl

theorem Done.unique (p : Done f m) (q : Done f n) : m=n := by
  obtain ⟨_,b,g,l⟩ := p
  obtain ⟨_,c,h,k⟩ := q
  cases End.join b c g h
  omega

theorem least (n) : Done f n ↔ Nominal (load f n) ∧ ∀ j, j<n → ¬Nominal (load f j) := by
  constructor
  · intro p
    refine ⟨p.at_cost,fun j l g => ?_⟩
    obtain ⟨_,a,q⟩ := g.bound
    have := p.unique q
    omega
  · rintro ⟨p,q⟩
    obtain ⟨d,a,g⟩ := p.bound
    by_cases h : d<n
    · exact (q d h g.at_cost).elim
    rwa [show n=d by omega]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer
