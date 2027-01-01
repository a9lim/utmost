/-!
# The D scan of #8

D scans a word to the right, returning across the left boundary
in A with 1x, B with 11x, or C with x. The other outcome is a
halt or a rightward walk on blanks. Only a B return under a
leading zero makes a second call on the returned word.
-/

namespace Decidability.M4N2.Few2.F8

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (x : Word) := I :: I :: x
abbrev Q (x : Word) := I :: P x
abbrev L (x : Word) := O :: Q x

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Out where
  | stop
  | a (x : Word)
  | b (x : Word)
  | c (x : Word)
  deriving DecidableEq, Repr

open Out

def pair : Out → Out
  | stop | a _ => stop
  | b x => c (L x)
  | c x => b x

def again : Out → Out
  | stop | a _ => stop
  | b x => a (L x)
  | c x => c (Q x)

inductive Eval : Word → Out → Prop where
  | nil : Eval [] stop
  | one : Eval [I] (c [O,I])
  | ten : Eval (I :: O :: w) (c (O :: I :: w))
  | two : Eval w r → Eval (P w) (pair r)
  | end0 : Eval w stop → Eval (O :: w) stop
  | onA : Eval w (a x) → Eval (O :: w) (b x)
  | onC : Eval w (c x) → Eval (O :: w) (c (O :: x))
  | call : Eval w (b x) → Eval x r → Eval (O :: w) (again r)

variable {w x : Word} {r : Out}

theorem Eval.unique (p : Eval w r) : ∀ {s}, Eval w s → r = s := by
  induction p with
  | nil | one | ten => intro _ h; cases h; rfl
  | two _ ih =>
    intro _ h
    cases h with
    | two q => exact congrArg pair (ih q)
  | end0 _ ih | onA _ ih | onC _ ih =>
    intro _ h
    cases h with
    | end0 p | onA p | onC p | call p _ => cases ih p <;> rfl
  | call _ _ ih jh =>
    intro _ h
    cases h with
    | end0 p | onA p | onC p => cases ih p
    | call p q =>
      cases ih p
      exact congrArg again (jh q)

inductive Edge : Word → Word → Prop where
  | zero {w : Word} : Edge w (O :: w)
  | two {w : Word} : Edge w (P w)
  | nested {w x : Word} : Eval w (b x) → Edge x (O :: w)

def Total : Prop := ∀ w, ∃ r, Eval w r

theorem Eval.acc (p : Eval w r) : Acc Edge w := by
  induction p with
  | nil | one | ten => constructor; intro _ h; cases h
  | two _ ih =>
    constructor
    intro _ h
    cases h
    exact ih
  | end0 p ih | onA p ih | onC p ih =>
    constructor
    intro _ h
    cases h with
    | zero => exact ih
    | nested f => cases p.unique f
  | call p _ ih jh =>
    constructor
    intro _ h
    cases h with
    | zero => exact ih
    | nested f => cases p.unique f; exact jh

theorem eval_of_acc (h : Acc Edge w) : ∃ r, Eval w r := by
  induction h with
  | intro w _ prev =>
    match w with
    | [] => exact ⟨_,.nil⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · obtain ⟨r,p⟩ := prev _ .zero
        cases r with
        | stop => exact ⟨_,.end0 p⟩
        | a => exact ⟨_,.onA p⟩
        | c => exact ⟨_,.onC p⟩
        | b =>
          obtain ⟨_,q⟩ := prev _ (.nested p)
          exact ⟨_,.call p q⟩
      · match w with
        | [] => exact ⟨_,.one⟩
        | j :: w =>
          rcases bit j with rfl | rfl
          · exact ⟨_,.ten⟩
          · obtain ⟨_,q⟩ := prev _ .two
            exact ⟨_,.two q⟩

theorem total_iff : Total ↔ WellFounded Edge := by
  refine ⟨fun h => ⟨?_⟩,fun h w => eval_of_acc (h.apply w)⟩
  intro w
  obtain ⟨_,p⟩ := h w
  exact p.acc

end Decidability.M4N2.Few2.F8
