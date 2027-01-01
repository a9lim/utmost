import Decidability.M4N2.Gliders.Scan.Odd

/-!
# Odd gaps in the A returns of T19

Every return in A has at least two leading ones followed by a
positive even gap and another one. Starting on such a word forces
two more gaps in the answer, both positive and odd.
-/

namespace Decidability.M4N2.Gliders.Scan.T19

open Utmost

abbrev Run := Eval .t19

/-- A gap of k zeros followed by a one. -/
abbrev gap (k : Nat) (w : Word) := put O k (I :: w)
abbrev odd (k : Nat) (w : Word) := gap (2*k+1) w
abbrev even (k : Nat) (w : Word) := gap (2*k+2) w
abbrev box (i m : Nat) (t : Word) := put I (i+2) (even m t)
abbrev core (n m : Nat) (t : Word) := box (2*n+1) m t

def Normal (P : Word → Prop) (x : Word) :=
  ∃ i m t, x = box i m t ∧ P t

abbrev AnyTail : Word → Prop := fun _ => True
def More (P : Word → Prop) (t : Word) :=
  ∃ k w, t = odd k w ∧ P w

abbrev Basic := Normal AnyTail
abbrev Single := Normal (More AnyTail)
abbrev Double := Normal (More (More AnyTail))

/-- The gap to the second one is even, including zero. -/
def Short (w : Word) : Prop := ∃ k u, w = chunk (2*k) u

/-- A D return is possible only after an even leading run. -/
def DForm (w x : Word) : Prop :=
  ∃ n v, x = gap (2*n) v ∧
    ((w = put I (2*n) [] ∧ v = []) ∨ w = put I (2*n) (O :: v))

variable {w x y : Word} {k i m : Nat} {P : Word → Prop}

theorem d_form (h : Run w (.d x)) : DForm w x := by
  generalize e : Out.d x = u at h
  induction h generalizing x with
  | blank => cases e; exact ⟨0, [], rfl, .inl ⟨rfl, rfl⟩⟩
  | zero w => cases e; exact ⟨0, w, rfl, .inr rfl⟩
  | back k h ih =>
    cases k with
    | succ => cases e
    | zero =>
      cases e
      obtain ⟨n, v, rfl, a⟩ := ih rfl
      refine ⟨n+1, v, ?_, ?_⟩
      · rw [Nat.mul_succ]; rfl
      · rw [Nat.mul_succ]
        rcases a with ⟨rfl, rfl⟩ | rfl
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr rfl
  | again k h g ih ig => rename_i a; cases a <;> cases e
  | last | wall | long | done => contradiction

theorem ones_nil_ne (i j : Nat) (x : Word) :
    put I i (O :: x) ≠ put I j [] := by
  induction i generalizing j with
  | zero => cases j <;> simp [put, O, I]
  | succ i ih =>
    cases j with
    | zero => simp [put]
    | succ j => intro e; exact ih j (List.cons.inj e).2

theorem ones_eq {i j : Nat} (e : put I i (O :: x) = put I j (O :: y)) :
    i = j ∧ x = y := by
  induction i generalizing j with
  | zero => cases j <;> simp [put, I, O] at e ⊢; exact e
  | succ i ih =>
    cases j with
    | zero => simp [put, I, O] at e
    | succ j =>
      obtain ⟨rfl, rfl⟩ := ih (List.cons.inj e).2
      exact ⟨rfl, rfl⟩

theorem d_box (h : Run (box i m w) (.d x)) :
    ∃ n, i = 2*n ∧ x = even n (odd m w) := by
  obtain ⟨n, v, rfl, a⟩ := d_form h
  change (put I (i+2) (O :: odd m w) = _ ∧ _) ∨
    put I (i+2) (O :: odd m w) = _ at a
  rcases a with ⟨a, _⟩ | a
  · exact (ones_nil_ne _ _ _ a).elim
  obtain ⟨e, rfl⟩ := ones_eq a
  refine ⟨n-1, by omega, ?_⟩
  rw [show 2*n = 2*(n-1)+2 by omega]

theorem Normal.prefix (g : Normal P x) (k) : Normal P (put I k x) := by
  obtain ⟨i, m, w, rfl, h⟩ := g
  exact ⟨k+i, m, w, by rw [box, box, ← put_add, Nat.add_assoc], h⟩

theorem crossed_d (s : Normal P w) (h : Run w (.d x)) (k) :
    Normal (More P) (put I k (pair .t19 x)) := by
  obtain ⟨i, m, w, rfl, p⟩ := s
  obtain ⟨n, _, rfl⟩ := d_box h
  exact Normal.prefix ⟨0, n, odd m w, rfl, m, w, rfl, p⟩ k

theorem zeros_eq {i j : Nat} (e : gap i x = gap j y) : i = j ∧ x = y := by
  induction i generalizing j with
  | zero => cases j <;> simp [gap, put, O, I] at e ⊢; exact e
  | succ i ih =>
    cases j with
    | zero => simp [gap, put, O, I] at e
    | succ j =>
      obtain ⟨rfl, rfl⟩ := ih (List.cons.inj e).2
      exact ⟨rfl, rfl⟩

theorem short_even (s : Short (chunk k w)) : ∃ n, k = 2*n := by
  obtain ⟨n, v, e⟩ := s
  exact ⟨n, (zeros_eq (List.cons.inj e).2).1⟩

theorem basic_chunk (s : Basic (chunk k w)) (h : Run w (.a x)) : Short w := by
  obtain ⟨i, m, t, e, _⟩ := s
  cases k with
  | succ => cases e
  | zero =>
    have u : w = put I i (even m t) := (List.cons.inj (List.cons.inj e).2).2
    subst w
    cases i with
    | zero =>
      change Run (O :: _) (.a x) at h
      cases h
    | succ i =>
      cases i with
      | zero => exact ⟨m+1, t, by rw [Nat.mul_succ]; rfl⟩
      | succ i => exact ⟨0, _, rfl⟩

theorem Normal.mono {Q : Word → Prop} (s : Normal P x) (h : ∀ t, P t → Q t) :
    Normal Q x := by
  obtain ⟨i, m, t, rfl, p⟩ := s
  exact ⟨i, m, t, rfl, h t p⟩

theorem Double.single (s : Double x) : Single x := by
  apply s.mono
  rintro t ⟨k, y, rfl, _⟩
  exact ⟨k, y, rfl, trivial⟩

def Info (w x : Word) : Prop :=
  Basic x ∧ (Short w → Single x ∨ ∃ i m t, x = core i m t) ∧ (Basic w → Double x)

theorem info_of_double (w : Word) (s : Double x) : Info w x :=
  ⟨s.mono (by intros; trivial), fun _ => .inl s.single, fun _ => s⟩

theorem info (h : Run w (.a x)) : Info w x := by
  generalize e : Out.a x = u at h
  induction h generalizing x with
  | blank | zero | last | wall | long | done => contradiction
  | back k h _ =>
    cases k with
    | zero => cases e
    | succ k =>
      cases e
      obtain ⟨n, v, rfl, _⟩ := d_form h
      rw [show put I k (pair .t19 (O :: O :: gap (2*n) v)) = box k n v by
        rw [box, put_add]; rfl]
      refine ⟨⟨k, n, v, rfl, trivial⟩, ?_, ?_⟩
      · intro t
        obtain ⟨j, hj⟩ := short_even t
        exact .inr ⟨j-1, n, v, by rw [show k = 2*(j-1)+1 by omega]⟩
      · rintro ⟨_, _, _, eq, _⟩
        cases eq
  | again k h g ih ig =>
    rename_i w x a
    have r := ih rfl
    cases a with
    | done => cases e
    | a y =>
      cases e
      apply info_of_double
      exact (((ig rfl).2.2 r.1).prefix 1).prefix k
    | d y =>
      cases e
      have s : Single (put I k (pair .t19 y)) := crossed_d r.1 g k
      refine ⟨s.mono (by intros; trivial), fun _ => .inl s, ?_⟩
      intro b
      rcases r.2.1 (basic_chunk b h) with t | ⟨i, m, u, rfl⟩
      · exact crossed_d t g k
      · obtain ⟨_, a, _⟩ := d_box g
        exfalso
        omega

end Decidability.M4N2.Gliders.Scan.T19
