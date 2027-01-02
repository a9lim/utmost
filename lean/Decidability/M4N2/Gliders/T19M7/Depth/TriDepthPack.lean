import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthText

/-!
# An insertion in a padded orbit forces a prefix return
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}
open Glyph
variable {f g h b₀ l₀ : Text}

def raw : W → Text
 | e => []
 | o x => zero :: raw x
 | i x => one :: raw x
 | t x => two :: raw x

def dots (n : Nat) := List.replicate n dot

def pack (x : W) (m : Nat) := raw x ++ sep :: dots m

theorem raw_cat (x y) : raw (cat x y)=raw x++raw y := by
  induction x <;> simp only [cat,raw,List.nil_append,List.cons_append, *]

theorem pack_cat (x y m) : pack (cat x y) m=raw x++pack y m := by
  rw [pack,raw_cat,List.append_assoc]; rfl

theorem bound_raw (x) : width x≤3*(raw x).length := by
  induction x <;> simp only [width,raw,List.length_cons,List.length_nil] <;> omega

theorem bound_pack (x m) : width x+m≤3*(pack x m).length := by
  have := bound_raw x
  simp only [pack,dots,List.length_append,List.length_cons,List.length_replicate]
  omega

theorem has_sep (x m) : sep ∈ pack x m := by simp [pack]
theorem dots_sep (m) : sep ∉ dots m := by simp [dots]

theorem pack_inj (p : pack x m=pack y n) : x=y ∧ m=n := by
  induction x generalizing y with
  | e =>
    cases y <;> try (have d := (List.cons.inj p).1; cases d)
    change sep::dots m=sep::dots n at p
    have := congrArg List.length (List.cons.inj p).2
    simp only [dots,List.length_replicate] at this
    exact ⟨rfl,this⟩
  | o x ih | i x ih | t x ih =>
    cases y <;> try (have d := (List.cons.inj p).1; cases d)
    all_goals
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj p).2
      exact ⟨rfl,rfl⟩

theorem end_pack (p : pack y n=f++pack x m) :
    ∃ z, y=cat z x ∧ m=n ∧ (f≠[] → 0<width z) := by
  induction f generalizing y with
  | nil =>
    obtain ⟨rfl,rfl⟩ := pack_inj (show pack y n=pack x m from p)
    exact ⟨e,rfl,rfl,fun h => (h rfl).elim⟩
  | cons a f ih =>
    cases y with
    | e =>
      have d : dots n=f++pack x m := (List.cons.inj p).2
      apply False.elim
      apply dots_sep n
      rw [d]
      exact List.mem_append_right _ (has_sep _ _)
    | o y | i y | t y =>
      obtain ⟨z,rfl,rfl,_⟩ := ih (List.cons.inj p).2
      first
      | exact ⟨o z,rfl,rfl,by rw [width]; omega⟩
      | exact ⟨i z,rfl,rfl,by rw [width]; omega⟩
      | exact ⟨t z,rfl,rfl,by rw [width]; omega⟩

theorem insert_aux (d : h≠[]) (p : pack x m=f++g) (q₁ : pack y n=(f++h)++g) :
    width x+m<width y+n ∧ Pair x y (width y+n-(width x+m)) := by
  induction f generalizing x y with
  | nil =>
    rw [List.nil_append] at p q₁
    rw [←p] at q₁
    obtain ⟨z,rfl,rfl,zz⟩ := end_pack q₁
    have := zz d
    rw [width_cat]
    exact ⟨by omega,.inr ⟨e,z,x,rfl,rfl,by omega⟩⟩
  | cons a f ih =>
    cases x <;> cases y <;> try (have e₁ := (List.cons.inj q₁).1.trans (List.cons.inj p).1.symm; cases e₁; done)
    · have h₁ := congrArg List.length (List.cons.inj p).2
      have h₂ := congrArg List.length (List.cons.inj q₁).2
      change (dots m).length=(f++g).length at h₁
      change (dots n).length=((f++h)++g).length at h₂
      have := List.length_pos_iff.mpr d
      simp only [dots,List.length_replicate,List.length_append] at h₁ h₂
      exact ⟨by omega,Or.inl rfl⟩
    all_goals
      obtain ⟨u,t₁|⟨b,s,r,rfl,rfl,v⟩⟩ := ih (List.cons.inj p).2 (List.cons.inj q₁).2
      · cases t₁
        exact ⟨by simp only [width]; omega,Or.inl rfl⟩
      simp only [width]
      refine ⟨by omega,Or.inr ?_⟩
      first
      | exact ⟨o b,s,r,rfl,rfl,by omega⟩
      | exact ⟨i b,s,r,rfl,rfl,by omega⟩
      | exact ⟨t b,s,r,rfl,rfl,by omega⟩

def Entry (x : W) (n : Nat) (f : Text) :=
  ∃ y d, Route Takes n x y ∧ width x+n=width y+d ∧ f=pack y d
def Language (x : W) (f : Text) := ∃ n, Entry x n f

theorem Entry.unique (p : Entry x n f) (t : Entry x n g) : f=g := by
  obtain ⟨_,i,a,b,rfl⟩ := p
  obtain ⟨_,j,c,d,rfl⟩ := t
  cases Route.det (R:=Takes) uniqueTakes a c
  rw [show i=j by omega]

theorem present (p : Run n x) : ∃ f, Entry x n f := by
  obtain ⟨y,h⟩ := p
  have := size h
  exact ⟨_,y,width x+n-width y,h,by omega,rfl⟩

theorem Entry.run (p : Entry x n f) : Run n x := by
  obtain ⟨_,_,a,_⟩ := p
  exact ⟨_,a⟩

theorem Entry.bound (p : Entry x n f) : width x+n≤3*f.length := by
  obtain ⟨y,d,_,b,rfl⟩ := p
  rw [b]; exact bound_pack _ _

theorem padded_witness (p : PairIn (Language x)) : Witness x := by
  obtain ⟨_,_,⟨j,y,m,a,b,rfl⟩,⟨k,z,n,c,d,rfl⟩,_,_,_,t,h,i⟩ := p
  obtain ⟨l,r⟩ := insert_aux t h i
  rw [←b,←d] at r
  have w : k=j+(k-j-1+1) := by omega
  rw [show width x+k-(width x+j)=k-j-1+1 by omega] at r
  exact ⟨_,_,_,_,a,Route.cancel (R:=Takes) uniqueTakes (w ▸ c) a,r⟩

theorem immune {L : Text → Prop} (d : Deep x) (h : Reg L)
    (b : ∀ f, L f → Language x f) : ∃ n, ∀ f, L f → f.length ≤ n := by
  obtain ⟨n,t⟩ := h.pair
  refine ⟨n,fun f a => Nat.le_of_not_gt fun l => ?_⟩
  exact d.2 (padded_witness ((t _ a l).map b)).key

theorem Key.finishes (p : Key x) : Finishes x := by
  obtain ⟨k,g⟩ := (finite_iff _).mp p
  cases d : test x k with
  | none => exact (((absent _ _).mp d).2 g).elim
  | some b => exact ⟨_,_,d⟩

theorem from_reg (p : Reg (Language x)) : Finishes x := by
  obtain ⟨n,t⟩ := p.pair
  cases d : test x (3*n+1) with
  | some b => exact ⟨_,_,d⟩
  | none =>
    obtain ⟨f,a⟩ := present ((absent _ _).mp d).1
    have := a.bound
    exact (padded_witness (t _ ⟨_,a⟩ (by omega))).key.finishes

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
