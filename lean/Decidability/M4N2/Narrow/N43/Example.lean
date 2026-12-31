import Decidability.M4N2.Narrow.N43.Prefix

/-!
# An explicit stack for checking long digit derivations

The initial stack requests a fixed number of A calls. The soundness
lemma only works backwards from an empty stack, so exhausting a
step budget never suffices.
-/

namespace Decidability.M4N2.Narrow.N43

open Op

inductive Cmd where
  | call (o : Op)
  | cons (i : Fin 2)

open Cmd

abbrev State := List Cmd × Word

inductive Done : State → Prop where
  | nil {x} : Done ([],x)
  | call {o x y r} : Digit o x y → Done (r,y) → Done (Cmd.call o :: r,x)
  | cons {i x r} : Done (r,i :: x) → Done (Cmd.cons i :: r,x)

def odd : Word → Bool
  | 0 :: x => !odd x
  | _ => false

def step : State → State
  | (cons i :: r,x) => (r,i :: x)
  | (call a :: r,1 :: x) => (call f :: call s :: r,x)
  | (call a :: r,0 :: 0 :: x) => (call a :: call s :: r,x)
  | (call s :: r,x) => match x with
    | 0 :: y => if odd y then (call a :: cons O :: r,x) else (call d :: cons I :: cons I :: r,y)
    | _ => (call a :: cons O :: r,x)
  | (call d :: r,1 :: x) => (r,O :: x)
  | (call d :: r,0 :: 0 :: x) => (call d :: cons I :: r,x)
  | (call f :: r,1 :: x) => (r,I :: O :: x)
  | (call f :: r,0 :: x) => (call f :: cons O :: r,x)
  | t => t

def run : Nat → State → State
  | 0, t => t
  | k+1,t => run k (step t)

def witness : Word :=
  [0,0,1,1,1,0,1,0,1,1,0,1,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,0,0,1,1,0,0,0,1,1,
   1,0,1,0,0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,1,0,1,1,0,0,1,0,0,1,1,1,1,
   0,0,1,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1]

def init : State := (List.replicate 25 (call a), witness)

theorem step_sound (t) (h : Done (step t)) : Done t := by
  unfold step at h
  split at h <;> subst_vars
  · exact .cons h
  · cases h with
    | call f t =>
      cases t with
      | call s r => exact .call (.aOne f s) r
  · cases h with
    | call a t =>
      cases t with
      | call s r => exact .call (.aPair a s) r
  · split at h
    · split at h
      · cases h with
        | call a t =>
          cases t with
          | cons r => exact .call (.sMore a) r
      · cases h with
        | call d t =>
          cases t with
          | cons t =>
            cases t with
            | cons r => exact .call (.sEnd d) r
    · cases h with
      | call a t =>
        cases t with
        | cons r => exact .call (.sMore a) r
  · exact .call .dEnd h
  · cases h with
    | call d t =>
      cases t with
      | cons r => exact .call (.dPair d) r
  · exact .call .fEnd h
  · cases h with
    | call f t =>
      cases t with
      | cons r => exact .call (.fOne f) r
  · exact h

theorem back (n) (x y) (e : run n x = y) (h : Done y) : Done x := by
  induction n generalizing x with
  | zero => rw [run] at e; exact e.symm ▸ h
  | succ n ih => exact step_sound _ (ih _ e)

inductive Chain : Nat → Word → Prop where
  | nil {x} : Chain 0 x
  | cons {x y n} : Jump y x → Chain n y → Chain (n+1) x

theorem chain (n x) (h : Done (List.replicate n (call a),x)) : Chain n x := by
  induction n generalizing x with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | call p h => exact .cons p (ih _ h)

end Decidability.M4N2.Narrow.N43
