/-!
# A word problem for #63

Read the left half nearest first. Write K for 10, L for 0, H for
000 and J for 0010. A pass at the frontier follows `Pass`. Its
only rule with a second recursive call consumes a gap of length
one. Counting gaps congruent to one modulo three removes that rule.
The remaining relation `Flat` is a finite transduction.
-/

namespace Decidability.M4N2.Heavy.H63

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev L (w : Word) : Word := O :: w
abbrev K (w : Word) : Word := I :: O :: w
abbrev H (w : Word) : Word := L (L (L w))
abbrev J (w : Word) : Word := L (L (K w))

def zeros : Nat → Word → Word
  | 0, w => w
  | n+1, w => L (zeros n w)

def ks : Nat → Word → Word
  | 0, w => w
  | n+1, w => K (ks n w)

inductive Pass : Word → Word → Prop where
  | first : Pass (I :: w) (L (L w))
  | pair : Pass w x → Pass x y → Pass (L (K w)) (K y)
  | even (n) : Pass w x → Pass (zeros (2*n+2) (K w)) (J (ks n x))
  | odd (n) : Pass w x → Pass (zeros (2*n+3) (K w)) (K (H (ks n x)))

/-- The subrelation which preserves the number of exceptional gaps. -/
inductive Flat : Word → Word → Prop where
  | first : Flat (I :: w) (L (L w))
  | even (n) : (2*n+2) % 3 ≠ 1 → Flat w x →
      Flat (zeros (2*n+2) (K w)) (J (ks n x))
  | odd (n) : (2*n+3) % 3 ≠ 1 → Flat w x →
      Flat (zeros (2*n+3) (K w)) (K (H (ks n x)))

/-- Open. The successor is the first argument of the accessibility
relation. -/
def Termination : Prop := ∀ w, Acc (fun y x => Flat x y) w

/-- Count a gap just before each 1. After a 1 the counter starts at
minus one modulo three, so the 0 in a K is excluded from the gap.
This convention works even for adjacent 1s. -/
def count : Nat → Word → Nat
  | _, [] => 0
  | n, i :: w =>
    if i == O then count ((n+1)%3) w
    else count 2 w + if n%3 = 1 then 1 else 0

abbrev defects := count 0

theorem count_zeros (n r w) :
    count (r%3) (zeros n w) = count ((r+n)%3) w := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change count ((r%3+1)%3) (zeros n w) = _
    rw [show (r%3+1)%3 = (r+1)%3 by omega, ih]
    rw [show r+1+n = r+(n+1) by omega]

theorem gap (n w) :
    defects (zeros n (K w)) = defects w + if n%3 = 1 then 1 else 0 := by
  rw [show defects (zeros n (K w)) = count ((0+n)%3) (K w) from count_zeros n 0 _]
  rw [Nat.zero_add, count, if_neg (by decide : ¬ (I == O) = true), Nat.mod_mod]
  rfl

theorem defects_ks (n w) : defects (ks n w) = defects w := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

variable {w x : Word}

theorem Pass.cert (p : Pass w x) :
    defects x ≤ defects w ∧ (defects x = defects w → Flat w x) := by
  induction p with
  | first => exact ⟨Nat.le_refl _, fun _ => .first⟩
  | @pair w x y _ _ g h =>
    change defects y ≤ defects w + 1 ∧ (defects y = defects w + 1 → _)
    have l := Nat.le_trans h.1 g.1
    exact ⟨Nat.le.step l, fun e => False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le l) e)⟩
  | @even w x n _ g =>
    change defects (ks n x) ≤ _ ∧ (defects (ks n x) = _ → _)
    rw [defects_ks, gap]
    have l := g.1
    refine ⟨by omega, fun e => ?_⟩
    split at e
    · exfalso; omega
    · exact .even n (by assumption) (g.2 e)
  | @odd w x n _ g =>
    change defects (ks n x) ≤ _ ∧ (defects (ks n x) = _ → _)
    rw [defects_ks, gap]
    have l := g.1
    refine ⟨by omega, fun e => ?_⟩
    split at e
    · exfalso; omega
    · exact .odd n (by assumption) (g.2 e)

theorem Termination.induct (h : Termination) (P : Word → Prop)
    (step : ∀ w, (∀ x, Pass w x → P x) → P w) (w : Word) : P w := by
  generalize he : defects w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have a := h w
    induction a with
    | intro w _ ih =>
      apply step
      intro x p
      obtain ⟨l, f⟩ := p.cert
      rcases Nat.eq_or_lt_of_le l with e | lt
      · exact ih x (f e) (e.trans he)
      · exact prev _ (he ▸ lt) x rfl

end Decidability.M4N2.Heavy.H63
