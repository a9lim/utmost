import Decidability.M4N2.Gliders.T19M7.Cycles.TriClass

/-!
# Compressing an optional zero into a single return

Fold x z means T19 gives D(1z), or it gives D(0y) and y gives N(z).
Each such call loses at least one unit of width. A one-turn loop on
M7 occurs just when the omitted suffix is the appropriate positive
boundary carry. No proper extension of the input is another such loop.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Short

open W Result Joint Suffix Tiles.Golden.TriPos

variable {x a b y z r : W} {v u : Tri.Result} {m n j k : Nat}

def present : Tri.Result → Prop
 | hit => True
 | nextW x | exit x => x≠e

theorem nonempty (g : H x v) : present v := by
  induction g with
  | endWord | zeroEnd | oneEnd => trivial
  | marker | oneExit => exact fun h => by contradiction
  | @zeroMore _ a _ f =>
    change a≠e at f
    cases a <;> first | contradiction | intro h; contradiction
  | zeroExit _ _ _ f => exact f
  | @oneMore _ _ v _ _ _ f =>
    cases v with
    | hit => trivial
    | nextW => exact f
    | exit => exact fun h => by contradiction

inductive Fold : W → W → Prop where
 | one {x z : W} : H x (nextW (i z)) → Fold x z
 | two {x y z : W} : H x (nextW (o y)) → H y (exit z) → Fold x z

theorem Fold.size (p : Fold x z) : width z+1 ≤ width x := by
  cases p with
  | one g =>
    have := g.fits
    simp only [Fits,width] at this; omega
  | two g f =>
    have := g.fits
    have := f.fits
    simp only [Fits,width] at *; omega

theorem Fold.unique (p : Fold x z) (q : Fold x y) : z=y := by
  cases p with
  | one g => cases q with
    | one f | two f => cases g.unique f <;> rfl
  | two g d => cases q with
    | one f => cases g.unique f
    | two f r =>
      cases g.unique f
      cases d.unique r; rfl

theorem Fold.lift (p : Fold x z) :
    ∃ k, width x=width z+1+k ∧ ∀ b r,
      (EvalT (jump b) (cat x r) (nextW (i (cat z (asc b k r))))) ∨
      ∃ y, EvalT (jump b) (cat x r) (nextW (o y)) ∧ EvalT (jump b) y (exit (cat z (asc b k r))) := by
  cases p with
  | one g =>
    obtain ⟨k,d,f⟩ := extend g (by simp)
    simp only [score,width] at d
    exact ⟨_,by omega,fun b r => .inl (f b r)⟩
  | two g d =>
    obtain ⟨k,c,f⟩ := extend g (by simp)
    obtain ⟨l,s,u⟩ := extend d (by simp)
    simp only [score,width] at c s
    exact ⟨k+l,by omega,fun b r => .inr ⟨_,f b r,by rw [asc_add]; exact u b _⟩⟩

theorem complete (h : Around x) :
    ∃ z k, Fold x z ∧ width x=width z+1+k ∧ x=cat z (pad k) := by
  rcases h with p | ⟨y,p,q⟩
  · obtain ⟨z,k,f,r,g⟩ := directShape p
    have u := nonempty f
    cases z with
    | e => exact False.elim (u rfl)
    | i z =>
      exact ⟨_,k,.one f,by rw [width] at r; omega,W.i.inj g⟩
    | o | t => contradiction
  · have a := (couple p q).1
    unfold limited at a
    cases t : play x with
    | hit | exit => rw [t] at a; cases a
    | nextW v =>
      have f : H x (nextW v) := t ▸ correct x
      obtain ⟨k,c,g⟩ := transfer f (by simp) 0
      rw [show cat x (pad 0)=x from cat_e x] at g
      have e' : o y=cat v (pad k) := Result.nextW.inj (p.unique g)
      have := nonempty f
      cases v with
      | e => exact False.elim (this rfl)
      | i | t => contradiction
      | o v =>
        obtain rfl := W.o.inj e'
        rw [score,width] at c
        obtain ⟨u,r⟩ := solve v
        cases u with
        | hit =>
          have := beyond r q (by simp)
          rw [score] at this; exfalso; omega
        | nextW =>
          obtain ⟨_,_,a⟩ := transfer r (by simp) k
          cases q.unique a
        | exit z =>
          obtain ⟨l,b,a⟩ := transfer r (by simp) k
          rw [score] at b
          exact ⟨_,l,.two f r,by omega,Result.exit.inj (q.unique a)⟩

theorem closed (p : Fold x z) (d : width x=width z+1+k) (f : x=cat z (pad k)) :
    Around x := by
  obtain ⟨j,r,h⟩ := p.lift
  obtain rfl : j=k := by omega
  have g := h (i e) e
  rw [cat_e,show asc (i e) j e=pad j by rfl,← f] at g
  exact g

theorem fold_iff (x : W) :
    Around x ↔ ∃ z k, Fold x z ∧ width x=width z+1+k ∧ x=cat z (pad k) :=
  ⟨complete,fun ⟨_,_,p,d,g⟩ => closed p d g⟩

theorem properFold (h : Around (cat x y)) (p : Fold x z) : y=e := by
  obtain ⟨k,d,f⟩ := p.lift
  apply mismatch (a := z) (x := x) (k := k) _ (by omega)
  rcases f (i e) y with g | ⟨b,g,v⟩
  · rcases h with q | ⟨_,q,_⟩
    · exact W.i.inj (Result.nextW.inj (q.unique g))
    · cases q.unique g
  · rcases h with q | ⟨_,q,u⟩
    · cases q.unique g
    · cases q.unique g
      exact Result.exit.inj (u.unique v)

theorem oneOrTwo (p : Fold x z) : Around x ↔
    (∃ n, x=cat z (i (Block.zeros n e))) ∨ (∃ n, x=cat z (t (Block.zeros n e))) := by
  constructor
  · intro a
    obtain ⟨u,k,q,d,g⟩ := complete a
    cases p.unique q
    cases k with
    | zero =>
      rw [show pad 0=e by rfl,cat_e] at g
      rw [g] at d
      exfalso; omega
    | succ k =>
      rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact .inl ⟨j,by rwa [← padOdd]⟩
      · exact .inr ⟨j,by rwa [← padEven]⟩
  · rintro (⟨n,d⟩ | ⟨n,d⟩)
    · apply closed p (k := 2*n+1)
      · rw [d,width_cat,width,Budget.width_zero,width]; omega
      · rwa [padOdd]
    · apply closed p (k := 2*n+2)
      · rw [d,width_cat,width,Budget.width_zero,width]; omega
      · rwa [padEven]

theorem throughZero (p : EvalT (jump b) y (exit z)) :
    EvalT (jump b) (o y) v ↔ EvalT (jump b) (i z) v := by
  constructor
  · intro g
    cases g with
    | zeroMore r | zeroEnd r => cases p.unique r
    | zeroExit r h => cases p.unique r; exact h
  · exact .zeroExit p

theorem Fold.turns (p : Fold x z) (d : width x = width z+1+k) (b r : W) :
    EvalT (jump b) (i (cat x r)) v ↔
      ∃ u, EvalT (jump b) (i (cat z (asc b k r))) u ∧ v = turn u := by
  obtain ⟨j,f,g⟩ := p.lift
  obtain rfl : j=k := by omega
  rcases g b r with h | ⟨_,h,t⟩
  · exact Block.follow h
  · rw [Block.follow h]
    simp only [throughZero t]

theorem Fold.shrink (p : Fold x z) :
    H (i x) v ↔ ∃ u, H (i z) u ∧ v=turn u := by
  have t := p.turns (v := v) (k := width x-(width z+1))
    (by have := p.size; omega) e e
  rwa [cat_e,asc_empty,cat_e] at t

theorem shortHit (h : Fold (cat z x) z) : H (i z) hit := by
  obtain ⟨v,p⟩ := solve (i z)
  have f : H (i (cat z x)) (turn v) := h.shrink.mpr ⟨_,p,rfl⟩
  cases v with
  | hit => exact p
  | nextW _ | exit _ =>
    obtain ⟨_,_,q⟩ := extend p (by simp)
    cases f.unique (q e x)

theorem negativeHit (h : Around x) : H (i x) hit := by
  obtain ⟨z,k,f,_,rfl⟩ := complete h
  exact f.shrink.mpr ⟨_,shortHit f,rfl⟩

theorem turnBack (p : Fold x z) (d : x=cat z (pad k)) :
    EvalT (jump b) (i (cat x r)) v ↔
      ∃ u, EvalT (jump b) (i (cat z (asc b k r))) u ∧ v = turn u := by
  apply p.turns
  cases k with
  | zero =>
    rw [show pad 0=e by rfl,cat_e] at d
    have := p.size; rw [d] at this; exfalso; omega
  | succ k =>
    rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [d,width_cat,padOdd,width,Budget.width_zero,width]; omega
    · rw [d,width_cat,padEven,width,Budget.width_zero,width]; omega

theorem catZeros (n : Nat) (x) : cat (Block.zeros n e) x = Block.zeros n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Block.zeros,cat,ih]; rfl

theorem appCarry (k : Nat) (b x) : asc b k (i x) = cat (pad (k+1)) x := by
  rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [Block.even_on_i,padOdd,cat,catZeros]
  · rw [asc,Block.even_on_i,padEven,cat,catZeros]; rfl

theorem afterO (p : Fold x z) (d : x=cat z (pad (k+1))) :
    EvalT (jump b) (i (cat x (o r))) v ↔
      ∃ u, EvalT (jump b) (i (cat x (jump b r))) u ∧ v = turn u := by
  rw [turnBack p d,show asc b (k+1) (o r) = asc b k (i (jump b r)) by
    rw [show k+1=1+k by omega,asc_add]; rfl,appCarry,← assoc,← d]

theorem afterT (p : Fold x z) (d : x=cat z (pad (k+1))) :
    EvalT (jump b) (i (cat x (t r))) v ↔
      ∃ u, EvalT (jump b) (i (cat x (o r))) u ∧ v = turn u := by
  rw [turnBack p d,show asc b (k+1) (t r) = asc b k (i (o r)) by
    rw [show k+1=1+k by omega,asc_add]; rfl,appCarry,← assoc,← d]

theorem afterI (p : Fold x z) (d : x=cat z (pad k)) :
    EvalT (jump b) (i (cat x (i r))) v ↔
      ∃ u, EvalT (jump b) (i (cat (cat z (pad (k+1))) r)) u ∧ v = turn u := by
  rw [turnBack p d,appCarry,← assoc]

theorem asRow (h : Around x) (n : Nat) :
    EvalT (jump b) (i (cat x (o (Block.ones n r)))) v ↔
      ∃ u, EvalT (jump b) (i (cat x (o r))) u ∧ v = Block.pad n u := by
  induction n generalizing v with
  | zero => exact ⟨fun g => ⟨_,g,rfl⟩,by rintro ⟨_,p,rfl⟩; exact p⟩
  | succ n ih =>
    obtain ⟨z,k,f,u,d⟩ := complete h
    cases k with
    | zero =>
      rw [show pad 0=e by rfl,cat_e] at d
      rw [d] at u; exfalso; omega
    | succ k =>
      rw [Block.ones,afterO f d,jump]
      simp only [afterT f d,ih,Block.pad]
      constructor
      · rintro ⟨_,⟨_,⟨_,g,rfl⟩,rfl⟩,rfl⟩
        exact ⟨_,g,rfl⟩
      · rintro ⟨_,g,rfl⟩
        exact ⟨_,⟨_,⟨_,g,rfl⟩,rfl⟩,rfl⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Short
