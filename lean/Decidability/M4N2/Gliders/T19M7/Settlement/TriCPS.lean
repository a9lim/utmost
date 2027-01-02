import Decidability.M4N2.Gliders.T19M7.Cycles.TriPeak

/-!
# Using A as a partial operation inside a continuation

Continue with a predicate P on an ordinary result. The proposition S
is needed for a certified stop. Neither branch succeeds when the
call has no finite derivation. Unrolling a special stop is valid
even when the surrounding stack is not known to terminate.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack

open W Result Joint Suffix

variable {x y z : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {P Q : Nat → Prop} {S T : Prop} {d : Option Nat}

open Double

def Invoke (n : Nat) (P : Nat → Prop) (S : Prop) : Prop :=
  (Double.A n none ∧ S) ∨ ∃ m, Gives n m ∧ P m

theorem Invoke.congr (f : ∀ m, Gives n m → (P m ↔ Q m)) :
    Invoke n P S ↔ Invoke n Q S := by
  constructor
  · rintro (a|⟨m,a,h⟩)
    · exact .inl a
    · exact .inr ⟨_,a,(f _ a).mp h⟩
  · rintro (a|⟨m,a,h⟩)
    · exact .inl a
    · exact .inr ⟨_,a,(f _ a).mpr h⟩

theorem one : Invoke 1 P S ↔ S := by
  constructor
  · rintro (a|⟨m,a,h⟩)
    · exact a.2
    · cases one_only a
  · exact fun h => .inl ⟨.one,h⟩

theorem odd (h : 0<n) :
    Invoke (2*n-1) P S ↔ Invoke n (fun v => P (2*v)) S := by
  have f : ∀ {d}, Double.A (2*n-1) d ↔ ∃ z, Double.A n z ∧ d=z.map twice := by
    intro d
    constructor
    · intro a
      generalize r : 2*n-1=m at a
      cases a with
      | one => exact ⟨none,(show n=1 by omega).symm ▸ A.one,rfl⟩
      | @half i u a => exact ⟨u,(show i+1=n by omega) ▸ a,rfl⟩
      | wall | base | stop | pair => exfalso; omega
    · rintro ⟨z,a,rfl⟩
      cases n with
      | zero => contradiction
      | succ n => rw [show 2*(n+1)-1=2*n+1 by omega]; exact .half a
  constructor
  · rintro (⟨a,p⟩|⟨m,a,g⟩)
    · obtain ⟨z,b,q⟩ := f.mp a
      cases z with
      | none => exact .inl ⟨b,p⟩
      | some => contradiction
    · obtain ⟨z,b,q⟩ := f.mp a
      cases z with
      | none => contradiction
      | some => cases q; exact .inr ⟨_,b,g⟩
  · rintro (⟨a,p⟩|⟨m,a,g⟩)
    · exact .inl ⟨f.mpr ⟨_,a,rfl⟩,p⟩
    · exact .inr ⟨_,f.mpr ⟨_,a,rfl⟩,g⟩

theorem base (e : E n) : Invoke (2*n) P S ↔ P (4*n+1) := by
  constructor
  · rintro (⟨a,_⟩|⟨m,a,g⟩)
    · generalize d : 2*n=k, eq : none=u at a
      cases a with
      | one | half => exfalso; omega
      | wall => exact (E.noDouble (.odd 2) ((show n=2*5 by omega) ▸ e)).elim
      | @stop i d' | @pair i _ _ d' => exact (d'.noDouble ((show n=2*i by omega) ▸ e)).elim
      | base => contradiction
    · rwa [← (base_iff e).mp a]
  · exact fun g => .inr ⟨_,.base e,g⟩

theorem four (e : E n) :
    Invoke (4*n) P S ↔ Invoke n (fun v => Invoke v (fun z => P (2*z)) S) S := by
  constructor
  · rintro (⟨a,p⟩|⟨m,a,g⟩)
    · generalize r : 4*n=k, eq : none=u at a
      cases a with
      | one | half => exfalso; omega
      | wall =>
        have u : Gives n 20 := (show n=5 by omega).symm ▸ five
        exact .inr ⟨_,u,.inl ⟨.wall,p⟩⟩
      | base => contradiction
      | @stop i _ a => exact .inl ⟨(show i=n by omega) ▸ a,p⟩
      | @pair i x u d a g =>
        cases u with
        | none => exact .inr ⟨x,(show i=n by omega) ▸ a,.inl ⟨g,p⟩⟩
        | some => contradiction
    · obtain ⟨i,z,b,t,rfl⟩ := (pair_iff e).mp a
      exact .inr ⟨i,b,.inr ⟨z,t,g⟩⟩
  · rintro (⟨a,p⟩|⟨m,a,⟨g,p⟩|⟨z,t,h⟩⟩)
    · exact .inl ⟨.stop e a,p⟩
    · exact .inl ⟨.pair e a g,p⟩
    · exact .inr ⟨_,.pair e a t,h⟩

theorem even_answer (d : E n) (p : Gives n m) : m%2=0 := by
  rcases casesG p with ⟨_,_,_,_,_⟩|⟨j,rfl,g,_⟩|⟨_,_,_,_,_,_,_,_⟩
  · omega
  · exact (g.noDouble d).elim
  · omega

/-- On ordinary inputs, the three trits act on successive arithmetic
answers. Failure of an inner call immediately propagates. -/
def Stack (T S : Prop) : W → Nat → Prop
 | e, _ => T
 | o x, n => if n%2=0 then Invoke n (fun v => Stack T S x (2*v)) S
              else Stack T S x (4*n-3)
 | i x, n => Invoke (2*n) (Stack T S x) S
 | t x, n => Invoke (4*n) (Stack T S x) S

def Data (T S : Prop) (x : W) (n : Nat) := Invoke n (Stack T S x) S

theorem data_zero (p : 0<n) : Data T S (o x) n ↔ Data T S x (4*n) := by
  unfold Data
  rcases E.full p with a | ⟨j,rfl,h⟩
  · rw [four a]
    exact Invoke.congr (by
      intro m d
      rw [Stack,if_pos (even_answer a d)])
  · rw [base h,show 4*(2*j)=2*(4*j) by omega,base h.four,Stack,
      if_neg (by omega : (4*j+1)%2≠0),show 4*(4*j+1)-3=4*(4*j)+1 by omega]

theorem carry (x : W) (n : Nat) (p : 0<n) : Stack T S x (2*n) ↔ Stack T S (shift x) n := by
  induction x generalizing n with
  | e => rfl
  | o x ih =>
    rw [Stack,if_pos (by omega : 2*n%2=0)]
    change _ ↔ Invoke (2*n) (Stack T S (shift x)) S
    exact Invoke.congr (by
      intro v a
      exact ih v (by have := grows a; omega))
  | i x => rw [Stack,show 2*(2*n)=4*n by omega]; rfl
  | t x =>
    change Data T S x (4*(2*n)) ↔ Data T S (o x) (2*n)
    exact (data_zero (by omega)).symm

theorem data_odd (p : 0<n) : Data T S x (2*n-1) ↔ Data T S (shift x) n := by
  rw [Data,odd p]
  exact Invoke.congr (by
    intro v h
    exact carry _ _ (by have := grows h; omega))

theorem data_one (x : W) : Data T S x 1 ↔ S := one

theorem data_five (x : W) : Data T S x 2 ↔ Stack T S x 5 := base (.odd 0)

theorem data_start : Data T S e n ↔ (Double.A n none ∧ S) ∨ ∃ m, Gives n m ∧ T :=
  Iff.rfl

theorem data_wall (x : W) : Data T S (t x) 2 ↔ S := by
  rw [data_five,Stack,show 4*5=20 by decide]
  change Invoke 20 _ S ↔ S
  constructor
  · rintro (a|⟨m,a,_⟩)
    · exact a.2
    · have h : ¬Gives 20 m := by
        have v := grows a
        obtain ⟨i,z,b,d,l⟩ := (pair_iff (show E 5 from .odd 2)).mp a
        cases Seven.uniqueA b five
        have := Seven.uniqueA d a
        intro; omega
      exact (h a).elim
  · exact fun h => .inl ⟨.wall,h⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack
