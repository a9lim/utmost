import Decidability.M4N2.Narrow.N26.Scan

/-!
# Leading cells in returns of #26

An initial 1 forces either a stop or a B or D return starting
with 10. From an initial 10, a D return even starts with 101.
These facts let us keep an arbitrary number of pairs separate
from the part whose binary value must decrease.
-/

namespace Decidability.M4N2.Narrow.N26

open Out

def Head (w : Word) : Prop := ∃ x, w = I :: x
def Paired (w : Word) : Prop := ∃ x, w = P x

variable {w x y : Word} {r : Out}

theorem Paired.head (h : Paired w) : Head w := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨_, rfl⟩

def Shape : Out → Prop
  | b x => Head x
  | _ => True

theorem Scan.shape (p : Scan w r) : Shape r := by
  cases p with
  | d0 => exact ⟨_, rfl⟩
  | @p _ s =>
    cases s with
    | d => exact ⟨_, rfl⟩
    | _ => trivial
  | @b0 _ _ s => cases s <;> trivial
  | _ => trivial

theorem Scan.head (h : Scan w (b x)) : Head x := h.shape

theorem Head.cases (h : Head w) :
    Scan w stop ∨ (∃ x, Scan w (b (P x))) ∨ ∃ x, Scan w (d (P x)) := by
  obtain ⟨t, rfl⟩ := h
  match t with
  | [] => exact Or.inl .single
  | i :: t =>
    rcases bit i with rfl | rfl
    · obtain ⟨u, p⟩ := scans t
      cases u with
      | stop | c => exact Or.inl (.p p)
      | d => exact Or.inr (Or.inl ⟨_, .p p⟩)
      | b => exact Or.inr (Or.inr ⟨_, .p p⟩)
    · exact Or.inr (Or.inr ⟨_, .zz⟩)

theorem Head.b (h : Head w) (p : Scan w (b x)) : Paired x := by
  rcases h.cases with s | ⟨_, s⟩ | ⟨_, s⟩ <;> cases p.unique s
  exact ⟨_, rfl⟩

theorem Head.d (h : Head w) (p : Scan w (d x)) : Paired x := by
  rcases h.cases with s | ⟨_, s⟩ | ⟨_, s⟩ <;> cases p.unique s
  exact ⟨_, rfl⟩

theorem Head.no_c (h : Head w) (p : Scan w (c x)) : False := by
  rcases h.cases with s | ⟨_, s⟩ | ⟨_, s⟩ <;> cases p.unique s

theorem Paired.d (h : Paired w) (p : Scan w (d x)) :
    ∃ t, x = P t ∧ Head t := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨u, s⟩ := scans t
  have eq := p.unique (.p s)
  cases u <;> cases eq
  exact ⟨_, rfl, s.head⟩

/-- 2k and 2k+1 copies of 10. -/
def even : Nat → Word → Word
  | 0, w => w
  | k+1, w => P (P (even k w))

def odd (k : Nat) (w : Word) := P (even k w)

theorem even_p (k w) : even k (P w) = P (even k w) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [even, ih]

theorem odd_p (k w) : odd k (P w) = even (k+1) w := by
  unfold odd
  rw [even_p]
  rfl

theorem Scan.even_b (p : Scan w (b x)) (k) : Scan (even k w) (b (even k x)) := by
  induction k with
  | zero => exact p
  | succ k ih => exact .p (.p ih)

theorem Scan.even_d (p : Scan w (d x)) (k) : Scan (even k w) (d (even k x)) := by
  induction k with
  | zero => exact p
  | succ k ih => exact .p (.p ih)

theorem Scan.even_stop (p : Scan w stop) (k) : Scan (even k w) stop := by
  induction k with
  | zero => exact p
  | succ k ih => exact .p (.p ih)

theorem Scan.odd_d (p : Scan w (d x)) (k) : Scan (odd k w) (b (odd k x)) :=
  .p (p.even_d k)

theorem Scan.odd_b (p : Scan w (b x)) (k) : Scan (odd k w) (d (odd k x)) :=
  .p (p.even_b k)

theorem Scan.odd_stop (p : Scan w stop) (k) : Scan (odd k w) stop := .p (p.even_stop k)

theorem Scan.odd_c (p : Scan w (c x)) (k) : Scan (odd k w) stop := by
  induction k with
  | zero => exact .p p
  | succ k ih => exact .p (.p ih)

end Decidability.M4N2.Narrow.N26
