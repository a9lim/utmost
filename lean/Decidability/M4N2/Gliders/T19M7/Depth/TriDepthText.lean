import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthGrow

/-!
# Regular languages over padded T19 configurations

Use the proof of TriLanguage with the alphabet enlarged to five letters.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

inductive Glyph where
 | zero | one | two | sep | dot
 deriving DecidableEq, Repr

abbrev Text := List Glyph

def Insert (x y : Text) : Prop :=
  ∃ u v t : Text, t≠[] ∧ x=u++v ∧ y=(u++t)++v

variable {x y t b₀ l u v w : Text}
variable {L J K : Text → Prop}

def Cat (L J : Text → Prop) (x : Text) :=
  ∃ u v, L u ∧ J v ∧ x=u++v

inductive Star (L : Text → Prop) : Text → Prop where
 | nil : Star L []
 | cons {x y : Text} : L x → Star L y → Star L (x++y)

inductive Reg : (Text → Prop) → Prop where
 | empty : Reg (fun _ => False)
 | atom (w : Text) : Reg (fun x => x=w)
 | alt {L J : Text → Prop} : Reg L → Reg J → Reg (fun x => L x ∨ J x)
 | cat {L J : Text → Prop} : Reg L → Reg J → Reg (Cat L J)
 | star {L : Text → Prop} : Reg L → Reg (Star L)

theorem Reg.of_iff (p : Reg J) (e : ∀ x, L x ↔ J x) : Reg L := by
  rwa [show L=J by funext x; exact propext (e x)]

def PairIn (L : Text → Prop) := ∃ x y, L x ∧ L y ∧ Insert x y

theorem PairIn.map (e : ∀ x, L x → J x) (h : PairIn L) : PairIn J := by
  obtain ⟨x,y,a,b,c⟩ := h
  exact ⟨_,_,e x a,e y b,c⟩

theorem Insert.append (h : Insert x y) (t : Text) : Insert (x++t) (y++t) := by
  obtain ⟨u,v,b,p,rfl,rfl⟩ := h
  exact ⟨_,_,_,p,List.append_assoc _ _ _,List.append_assoc _ _ _⟩

theorem Insert.prepend (h : Insert x y) (t : Text) : Insert (t++x) (t++y) := by
  obtain ⟨u,v,b,p,rfl,rfl⟩ := h
  exact ⟨t++u,v,b,p,by simp,by simp⟩

theorem Star.single (p : L x) : Star L x := by simpa using Star.cons p (.nil)

theorem Star.grow (p : Star L x) (d : 0<x.length) : PairIn (Star L) :=
  ⟨[],x,.nil,p,[],[],x,List.length_pos_iff.mp d,rfl,by simp⟩

theorem Reg.pair (p : Reg L) : ∃ n, ∀ x, L x → n<x.length → PairIn L := by
  induction p with
  | empty => exact ⟨0,fun _ e => False.elim e⟩
  | atom v => exact ⟨v.length,fun _ e l => False.elim (Nat.lt_irrefl _ (e ▸ l))⟩
  | alt _ _ h g =>
    obtain ⟨a,p⟩ := h
    obtain ⟨b,q⟩ := g
    refine ⟨a+b,?_⟩
    rintro x (d|d) l
    · exact (p x d (by omega)).map (fun _ => Or.inl)
    · exact (q x d (by omega)).map (fun _ => Or.inr)
  | cat _ _ h g =>
    obtain ⟨a,p⟩ := h
    obtain ⟨b,q⟩ := g
    refine ⟨a+b,?_⟩
    rintro _ ⟨x,y,d,e,rfl⟩ l
    rw [List.length_append] at l
    by_cases z : a<x.length
    · obtain ⟨u,v,f,h,r⟩ := p _ d z
      exact ⟨_,_,⟨_,_,f,e,rfl⟩,⟨_,_,h,e,rfl⟩,r.append y⟩
    · obtain ⟨u,v,f,h,r⟩ := q _ e (by omega)
      exact ⟨_,_,⟨_,_,d,f,rfl⟩,⟨_,_,d,h,rfl⟩,r.prepend x⟩
  | star => exact ⟨0,fun _ p => p.grow⟩

def times (t : Text) : Nat → Text
 | 0 => []
 | j+1 => t++times t j

theorem star_iff (t x : Text) :
    Star (fun a => a=t) x ↔ ∃ j, x=times t j := by
  constructor
  · intro p
    induction p with
    | nil => exact ⟨0,rfl⟩
    | cons h _ ih =>
      obtain ⟨j,rfl⟩ := ih
      cases h; exact ⟨j+1,rfl⟩
  · rintro ⟨j,rfl⟩
    induction j with
    | zero => exact .nil
    | succ j ih => exact .cons rfl ih

def Ray (u t v x : Text) := ∃ i, x=u++(times t i++v)

theorem ray (u t v) : Reg (Ray u t v) := by
  refine Reg.of_iff (Reg.cat (.atom u) (.cat (.star (.atom t)) (.atom v))) ?_
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,_,rfl,⟨_,_,(star_iff _ _).mpr ⟨i,rfl⟩,rfl,rfl⟩,rfl⟩
  · rintro ⟨_,_,rfl,⟨a,_,p,rfl,rfl⟩,rfl⟩
    obtain ⟨i,rfl⟩ := (star_iff _ _).mp p
    exact ⟨i,rfl⟩

theorem Reg.finite {P : Nat → Text → Prop} (d : Nat)
    (p : ∀ i, i<d → Reg (P i)) : Reg (fun x => ∃ i, i<d ∧ P i x) := by
  induction d with
  | zero =>
    exact Reg.empty.of_iff (fun _ => ⟨fun ⟨_,h,_⟩ => Nat.not_lt_zero _ h,False.elim⟩)
  | succ d ih =>
    refine (Reg.alt (p d (by omega)) (ih (fun i l => p i (by omega)))).of_iff ?_
    intro x
    constructor
    · rintro ⟨i,l,a⟩
      by_cases f : i=d
      · subst i; exact Or.inl a
      exact Or.inr ⟨_,by omega,a⟩
    · rintro (a|⟨i,l,a⟩)
      · exact ⟨d,Nat.lt_succ_self _,a⟩
      exact ⟨i,by omega,a⟩

theorem broken (P : Nat → Text → Prop) (b d : Nat) (r : 0<d)
    (p : ∀ i, i<b → Reg (P i))
    (q : ∀ a, a<d → Reg (fun x => ∃ j, P (b+a+d*j) x)) :
    Reg (fun x => ∃ i, P i x) := by
  refine (Reg.alt (Reg.finite b p) (Reg.finite d q)).of_iff ?_
  intro x
  constructor
  · rintro ⟨i,t⟩
    by_cases h : i<b
    · exact .inl ⟨_,h,t⟩
    have := Nat.mod_add_div (i-b) d
    refine .inr ⟨_,Nat.mod_lt (i-b) r,(i-b)/d,?_⟩
    rw [show b+(i-b)%d+d*((i-b)/d)=i by omega]; exact t
  · rintro (⟨i,_,t⟩|⟨a,_,j,t⟩)
    · exact ⟨_,t⟩
    exact ⟨_,t⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
