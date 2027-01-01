import Decidability.M4N2.Gliders.Scan.T19Beyond

/-!
# Iteration at pairs of leading ones on T19
-/

namespace Decidability.M4N2.Gliders.Scan.T19

open Utmost

/-- One scan, crossing its result, with no pending zeros. -/
inductive H (w : Word) : Word → Prop where
  | a {x} : Run w (.a x) → H w (I :: x)
  | d {x} : Run w (.d x) → H w (I :: I :: x)

/-- A sequence of n crossings. -/
inductive Walk : Nat → Word → Word → Prop where
  | nil (x) : Walk 0 x x
  | cons {x y z n} : H x y → Walk n y z → Walk (n+1) x z

variable {w x y z t : Word} {n i m k : Nat}

theorem pair_a (a : Run w (.a x)) (h : H x y) : Run (chunk 0 w) (.a y) := by
  cases h with
  | a t => exact .again 0 a t
  | d t => exact .again 0 a t

theorem pairs_a (a : Run w (.a x)) (h : Walk n x y) :
    Run (put I (2*n) w) (.a y) := by
  induction h generalizing w with
  | nil => exact a
  | cons h t ih =>
    rw [Nat.mul_succ, put_add]
    exact ih (pair_a a h)

theorem again (k : Nat) (a : Run w (.a x)) (h : H x y) :
    Run (chunk k w) (.a (put I k y)) := by
  cases h with
  | a t => exact .again k a t
  | d t => exact .again k a t

theorem step_even (i m t) : H (box (2*i) m t) (box 0 i (odd m t)) := by
  rw [box, box, ← Nat.mul_succ]
  exact .d (pairs_d (.zero (odd m t)) (i+1))

def chain : Nat → Word → Word
  | 0, t => t
  | n+1, t => chain n (odd 0 t)

theorem chain_succ (n t) : chain (n+1) t = odd 0 (chain n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ih (odd 0 t)

theorem walk_even (n i m t) :
    Walk (n+2) (box (2*i) m t) (box 0 0 (chain n (odd i (odd m t)))) := by
  refine .cons (step_even i m t) (.cons (step_even 0 _ _) ?_)
  generalize odd i (odd m t) = x
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih =>
    refine .cons (step_even 0 0 _) ?_
    exact ih (odd 0 x)

theorem core_run (a : Run (core 0 m t) (.a x)) (h : Walk n x y) :
    Run (core n m t) (.a y) := by
  rw [core_eq]
  exact pairs_a a h

theorem peel (h : H (core m 0 w) y) : Run (core 0 m (O :: w)) (.a y) :=
  pair_a (back_core m (r := 0) (v := w) (.zero w)) h

end Decidability.M4N2.Gliders.Scan.T19
