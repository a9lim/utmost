import Decidability.M4N2.Gliders.T19M7.Trits.TriSuffix

/-!
# Runs between markers and the exact boundary loop

The family 1 0^a 1010 2x is a direct recursive call with
two carries on x. On the M7 boundary and x empty it is its own child.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Block

open W Result Suffix Tiles.Golden.TriPos

def zeros : Nat → W → W
 | 0, x => x
 | n+1, x => o (zeros n x)

def ones : Nat → W → W
 | 0, x => x
 | n+1, x => i (ones n x)

variable {a b c k n : Nat} {z u x v : W} {r : Result}

theorem even_on_i (z x : W) (n : Nat) :
    asc z (2*n) (i x) = i (zeros n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,asc_add,ih]
    rfl

theorem even_on_t (z x : W) (n : Nat) :
    asc z (2*n) (t x) = t (zeros n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,asc_add,ih]
    rfl

theorem early (z x : W) (n : Nat) : jump z (zeros n x) = ones n (jump z x) := by
  induction n <;> simp only [zeros,ones,jump, *]

theorem more (p : EvalT (jump z) x (nextW u)) (k : Nat) :
    EvalT (jump z) (zeros k x) (nextW (asc z (2*k) u)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [Nat.mul_succ,asc_add]
    exact .zeroMore ih

theorem none (z x : W) (k : Nat) :
    EvalT (jump z) (zeros k (t x)) (nextW (t (zeros k (jump z x)))) := by
  rw [← even_on_t z]
  exact more (.marker _) _

theorem single (z x : W) (b c : Nat) :
    EvalT (jump z) (zeros b (i (zeros c (t x))))
      (exit (t (asc z (2*b) (ones c (jump z (jump z x)))))) := by
  induction b with
  | zero =>
    have g := EvalT.oneMore (none z x c) (.marker _)
    rw [early] at g
    exact g
  | succ b ih =>
    rw [Nat.mul_succ,asc_add]
    exact .zeroExit ih (.oneMore (.marker _) (.marker _))

theorem double (z x : W) (a b c : Nat) :
    EvalT (jump z) (zeros a (i (zeros b (i (zeros c (t x))))))
      (nextW (i (zeros a (i (o (asc z (2*b) (ones c (jump z (jump z x))))))))) := by
  rw [← even_on_i z _ a]
  exact more (.oneExit (single z x b c)) _

theorem follow (g : EvalT (jump z) x (nextW u)) :
    EvalT (jump z) (i x) r ↔ ∃ v, EvalT (jump z) u v ∧ r = turn v := by
  constructor
  · intro h
    cases h with
    | oneMore p h => cases g.unique p; exact ⟨_,h,rfl⟩
    | oneEnd p | oneExit p => cases g.unique p
  · rintro ⟨_,p,rfl⟩; exact .oneMore g p

def head (a : Nat) (x : W) := i (zeros a (i (o (i (o x)))))

theorem child (z x : W) (a : Nat) :
    EvalT (jump z) (zeros a (i (o (i (o (t x))))))
      (nextW (head a (jump z (jump z x)))) := by
  exact double z x a 1 1

theorem recur :
    EvalT (jump z) (head a (t x)) r ↔
      ∃ v, EvalT (jump z) (head a (jump z (jump z x))) v ∧ r = turn v :=
  follow (child _ _ _)

theorem impossible (g : PCall x r) (a : Nat) : x ≠ head a (t e) := by
  induction g with
  | endWord | marker | zeroEnd | zeroMore | zeroExit => intro h; cases h
  | oneEnd p _ | oneExit p _ =>
    intro h
    cases h
    cases (child (i e) e a).unique p
  | oneMore p _ _ ih =>
    intro h
    cases h
    cases (child (i e) e a).unique p
    exact ih rfl

theorem stuck (a : Nat) : ¬ ∃ v, PCall (head a (t e)) v :=
  fun ⟨_,g⟩ => impossible g a rfl

theorem empty (z : W) (a : Nat) : EvalT (jump z) (head a e) hit := by
  apply EvalT.oneEnd
  suffices ∀ x, EvalT (jump z) x hit → EvalT (jump z) (zeros a x) hit by
    exact this _ (.oneEnd (.zeroEnd (.oneEnd (.zeroEnd .endWord))))
  intro x h
  induction a with
  | zero => exact h
  | succ a ih => exact .zeroEnd ih

theorem opposite (a : Nat) : H (head a (t e)) hit :=
  .oneMore (child e e a) (empty e a)

theorem one_longer (a : Nat) : PCall (head a (t (o e))) hit := by
  apply (recur (z := i e)).mpr
  refine ⟨hit,?_,rfl⟩
  change PCall (head a (t (i e))) hit
  apply (recur (z := i e)).mpr
  refine ⟨hit,?_,rfl⟩
  change PCall (head a (i (o e))) hit
  apply EvalT.oneEnd
  suffices ∀ x, PCall x hit → PCall (zeros a x) hit by
    exact this _ (.oneEnd (.zeroEnd (.oneEnd (.zeroEnd (.oneEnd (.zeroEnd .endWord))))))
  intro x h
  induction a with
  | zero => exact h
  | succ a ih => exact .zeroEnd ih

def pad : Nat → Result → Result
 | 0, v => v
 | n+1, v => turn (turn (pad n v))

theorem pad_next (n : Nat) (x : W) : pad n (nextW x) = nextW (zeros n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,ih]; rfl

theorem pad_exit (n : Nat) (x : W) : pad n (exit x) = exit (zeros n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,ih]; rfl

theorem pad_hit (n : Nat) : pad n hit = hit := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,ih]; rfl

theorem strip :
    EvalT (jump z) (head a (t (o (i x)))) r ↔
      ∃ v, EvalT (jump z) (head a (t (o x))) v ∧ r = turn (turn v) := by
  rw [recur]
  change (∃ v, EvalT (jump z) (head a (t (t x))) v ∧ r = turn v) ↔ _
  constructor
  · rintro ⟨_,g,rfl⟩
    obtain ⟨v,h,rfl⟩ := recur.mp g
    exact ⟨v,h,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,recur.mpr ⟨_,h,rfl⟩,rfl⟩

theorem row (n : Nat) :
    EvalT (jump z) (head a (t (o (ones n x)))) r ↔
      ∃ v, EvalT (jump z) (head a (t (o x))) v ∧ r = pad n v := by
  induction n generalizing r with
  | zero => exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩
  | succ n ih =>
    rw [ones,strip]
    constructor
    · rintro ⟨_,g,rfl⟩
      obtain ⟨_,h,rfl⟩ := ih.mp g
      exact ⟨_,h,rfl⟩
    · rintro ⟨_,g,rfl⟩
      exact ⟨_,ih.mpr ⟨_,g,rfl⟩,rfl⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Block
