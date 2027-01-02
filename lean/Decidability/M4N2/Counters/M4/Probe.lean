import Decidability.M4N2.Counters.M4.Visits

/-!
# Counting A returns before a B in M4
-/

namespace Decidability.M4N2.Counters.M4

open Out Mode

/-- The parameter counts A returns, with the final B left uncounted. -/
inductive Probe : Word → Nat → Word → Prop where
  | done : Scan w (b x) → Probe w 0 x
  | more : Scan w (a x) → Probe x k y → Probe w (k+1) y

variable {x y z u v w : Word} {i j k n : Nat} {r : Out}

abbrev F (i : Nat) (w : Word) (k : Nat) (y : Word) := Probe (X i w) k y

theorem Probe.length (p : Probe w k y) : y.length + k + 2 = w.length := by
  induction p with
  | done h => exact h.fits
  | more h _ ih =>
    have e := h.fits
    simp only [Fits] at e
    omega

theorem Probe.even (h : Probe w (2*k) y) : Seq w (a (X k y)) := by
  induction k generalizing w with
  | zero => cases h with | done h => exact .done h
  | succ k ih =>
    rw [Nat.mul_succ] at h
    cases h with
    | more p h =>
      cases h with
      | more q h => exact .more p (.more q (ih h))

theorem Probe.odd (h : Probe w (2*k+1) y) : Seq w (b (X k y)) := by
  cases h with
  | more p h => exact .more p h.even

theorem Seq.count (p : Seq w r) :
    match r with
    | stop => True
    | a v => ∃ j y, v = X j y ∧ Probe w (2*j) y
    | b v => ∃ j y, v = X j y ∧ Probe w (2*j+1) y := by
  induction p with
  | fail => trivial
  | done h => exact ⟨0,_,rfl,.done h⟩
  | @more w x r h _ ih =>
    cases r with
    | stop => trivial
    | a =>
      obtain ⟨j,y,rfl,p⟩ := ih
      exact ⟨j,y,rfl,.more h p⟩
    | b =>
      obtain ⟨j,y,rfl,p⟩ := ih
      exact ⟨j+1,y,rfl,by rw [Nat.mul_succ]; exact .more h p⟩

theorem X_inj (e : X i x = X j y) : i = j ∧ x = y := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => cases e; exact ⟨rfl,rfl⟩
    | succ => cases e
  | succ i ih =>
    cases j with
    | zero => cases e
    | succ j =>
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj (List.cons.inj e).2).2
      exact ⟨rfl,rfl⟩

theorem Seq.even (p : Seq w (a (X j y))) : Probe w (2*j) y := by
  obtain ⟨i,x,e,h⟩ := p.count
  obtain ⟨rfl,rfl⟩ := X_inj e
  exact h

theorem Seq.odd (p : Seq w (b (X j y))) : Probe w (2*j+1) y := by
  obtain ⟨i,x,e,h⟩ := p.count
  obtain ⟨rfl,rfl⟩ := X_inj e
  exact h

theorem Probe.unique (p : Probe w i x) (q : Probe w j y) : i = j ∧ x = y := by
  induction p generalizing j with
  | done h =>
    cases q with
    | done t => cases h.unique t; exact ⟨rfl,rfl⟩
    | more t _ => cases h.unique t
  | more h _ ih =>
    cases q with
    | done t => cases h.unique t
    | more t g =>
      cases h.unique t
      obtain ⟨rfl,rfl⟩ := ih g
      exact ⟨rfl,rfl⟩

theorem Probe.unmore (p : Probe w k y) (g : Scan w (a x)) :
    ∃ n, k = n+1 ∧ Probe x n y := by
  cases p with
  | done h => cases h.unique g
  | more h q => cases h.unique g; exact ⟨_,rfl,q⟩

theorem Probe.peel (p : Probe w (k+1) y) (g : Scan w (a x)) : Probe x k y := by
  obtain ⟨n,e,h⟩ := p.unmore g
  cases e
  exact h

theorem Probe.ends (p : Probe w 0 y) : Scan w (b y) := by
  cases p with | done h => exact h

theorem probe_or_stop (w) : G (U w) stop ∨ ∃ k y, Probe w k y := by
  obtain ⟨r,g⟩ := seqs w
  cases r with
  | stop => exact .inl g.scan
  | a | b =>
    obtain ⟨_,_,_,p⟩ := g.count
    exact .inr ⟨_,_,p⟩

end Decidability.M4N2.Counters.M4
