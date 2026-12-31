/-!
# Processing prefixes of the #53 pass

A stack is a sequence of operations to apply from left to right.
At a single bit, the first operation emits a prefix and leaves a
stack acting on the remaining input. Only successful exits through
the entire stack are recorded in `Eval`.
-/

namespace Decidability.M4N2.Narrow.N53

abbrev Word := List (Fin 2)
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem bit (a : Fin 2) : a = O ∨ a = I :=
  (by decide : ∀ a : Fin 2, a = O ∨ a = I) a

inductive Op where
  | t | u | k | r | f
  deriving DecidableEq, Repr

open Op

abbrev Stack := List Op

def rule : Op → Fin 2 → Option (Word × Stack)
  | t, 0 => some ([], [u])
  | t, 1 => some ([O,O], [])
  | u, 0 => some ([], [k])
  | u, 1 => none
  | k, 0 => some ([I,O,O], [r])
  | k, 1 => some ([I], [t,f,t])
  | r, 0 => some ([I], [r])
  | r, 1 => some ([], [t,f])
  | f, 0 => some ([O,O], [])
  | f, 1 => some ([I], [t])

inductive Eval : Stack → Word → Word → Prop where
  | nil : Eval [] w w
  | step : rule o i = some (v, s) → Eval s w x → Eval p (v ++ x) y →
      Eval (o :: p) (i :: w) y

namespace Eval

variable {s p : Stack} {w x y z v : Word}

theorem det (e : Eval s w x) (d : Eval s w y) : x = y := by
  induction e generalizing y with
  | nil => cases d; rfl
  | step a _ _ b c =>
    cases d with
    | step a' g h =>
      cases a.symm.trans a'
      cases b g
      exact c h

theorem append (a : Eval s w x) (b : Eval p x y) : Eval (s ++ p) w y := by
  induction a with
  | nil => exact b
  | step h g _ _ ih => exact .step h g (ih b)

theorem split (a : Eval (s ++ p) w y) : ∃ x, Eval s w x ∧ Eval p x y := by
  induction s generalizing w with
  | nil => exact ⟨_, .nil, a⟩
  | cons o s ih =>
    cases a with
    | step h g d =>
      obtain ⟨_, b, c⟩ := ih d
      exact ⟨_, .step h g b, c⟩

theorem cons {o i} (h : rule o i = some (v, s)) :
    Eval (o :: p) (i :: w) y ↔ ∃ x, Eval s w x ∧ Eval p (v ++ x) y := by
  constructor
  · intro a
    cases a with
    | step g a b =>
      cases h.symm.trans g
      exact ⟨_, a, b⟩
  · rintro ⟨_, a, b⟩
    exact .step h a b

end Eval

/-- Bounded evaluation of a known prefix. The fuel bounds the
depth of the checker only. Exhaustion never proves a claim. -/
inductive Result where
  | timeout | impossible
  | ok (head : Word) (rest : Stack)
  deriving DecidableEq, Repr

def emit (v : Word) : Result → Result
  | .ok x p => .ok (v ++ x) p
  | z => z

def read : Nat → Stack → Word → Result
  | 0, _, _ => .timeout
  | _+1, [], w => .ok w []
  | _+1, s, [] => .ok [] s
  | n+1, o :: p, i :: w =>
    match rule o i with
    | none => .impossible
    | some (v, s) =>
      match read n p v with
      | .timeout => .timeout
      | .impossible => .impossible
      | .ok a q => emit a (read n (s ++ q) w)

def Sound (s : Stack) (w : Word) : Result → Prop
  | .timeout => True
  | .impossible => ∀ x y, Eval s (w ++ x) y → False
  | .ok a p => ∀ x y, Eval s (w ++ x) y ↔ ∃ z, Eval p x z ∧ y = a ++ z

theorem read_sound (n s w) : Sound s w (read n s w) := by
  induction n generalizing s w with
  | zero => trivial
  | succ n ih =>
    match s, w with
    | [], w =>
      intro x y
      constructor
      · intro h
        cases h
        exact ⟨_, .nil, rfl⟩
      · rintro ⟨_, h, rfl⟩
        cases h
        exact .nil
    | o :: p, [] =>
      intro x y
      constructor
      · intro h; exact ⟨_, h, rfl⟩
      · rintro ⟨_, h, rfl⟩; exact h
    | o :: p, i :: w =>
      rw [read]
      cases h : rule o i with
      | none =>
        intro x y g
        cases g with | step e _ _ => rw [h] at e; contradiction
      | some pair =>
        obtain ⟨v, t⟩ := pair
        dsimp only
        have b := ih p v
        cases a : read n p v with
        | timeout => trivial
        | impossible =>
          rw [a] at b
          intro x y g
          obtain ⟨_, _, c⟩ := (Eval.cons h).mp g
          exact b _ _ c
        | ok u q =>
          rw [a] at b
          dsimp only
          have d := ih (t ++ q) w
          cases c : read n (t ++ q) w with
          | timeout => trivial
          | impossible =>
            rw [c] at d
            intro x y g
            obtain ⟨_, z, e⟩ := (Eval.cons h).mp g
            obtain ⟨_, f, _⟩ := (b _ _).mp e
            exact d _ _ (z.append f)
          | ok j k =>
            rw [c] at d
            intro x y
            constructor
            · intro g
              obtain ⟨_, z, e⟩ := (Eval.cons h).mp g
              obtain ⟨_, f, rfl⟩ := (b _ _).mp e
              obtain ⟨_, a, rfl⟩ := (d _ _).mp (z.append f)
              exact ⟨_, a, (List.append_assoc ..).symm⟩
            · rintro ⟨z, e, rfl⟩
              have g := (d _ (j ++ z)).mpr ⟨_, e, rfl⟩
              obtain ⟨_, f, a⟩ := g.split
              exact (Eval.cons h).mpr ⟨_, f, (b _ _).mpr ⟨_, a, List.append_assoc ..⟩⟩

end Decidability.M4N2.Narrow.N53
