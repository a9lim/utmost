import Decidability.M4N2.Gliders.Scan.T19Walk

/-!
# Direct T19 evaluation when the suffix returns in D

After the two odd gaps the suffix can start with an even number of
ones (including zero). For such an input, a single peel gives a
word on which all the crossings but the last are even.
-/

namespace Decidability.M4N2.Gliders.Scan.T19

open Utmost

variable {t v : Word} {r : Nat}

theorem init (h : Run t (.d (gap (2*r) v))) (j : Nat) :
    Run (I :: odd j t) (.a (box (2*j) r v)) := by
  rw [box, put_add]
  exact .back (2*j+1) h

theorem middle (h : Run t (.d (gap (2*r) v))) (k j : Nat) :
    Run (core 0 0 (gap k (odd j t))) (.a (box k 1 (odd j (odd r v)))) := by
  induction k with
  | zero =>
    have u : Run (chunk 2 (I :: odd j t)) (.a (box 2 j (odd r v))) :=
      again 2 (init h j) (step_even j r v)
    exact pair_a u (step_even 1 j (odd r v))
  | succ k ih => exact peel (.a ih)

theorem first (h : Run t (.d (gap (2*r) v))) (i j : Nat) :
    Run (core 0 0 (odd i (odd j t))) (.a (core i 1 (odd j (odd r v)))) :=
  peel (.a (middle h (2*i) j))

theorem second (h : Run t (.d (gap (2*r) v))) (i j : Nat) :
    Run (core 0 1 (odd i (odd j t))) (.a (core 0 i (odd 1 (odd j (odd r v))))) :=
  peel (.a (core_run (middle h (2*i) j) (.cons (step_even i 1 _) (.nil _))))

theorem more (h : Run t (.d (gap (2*r) v))) (m i j : Nat) :
    Run (core 0 (m+2) (odd i (odd j t)))
      (.a (core 0 0 (chain m (odd i (odd 1 (odd j (odd r v))))))) :=
  peel (.a (core_run (middle h (2*i) j) (walk_even m i 1 _)))

def Flip (w : Word) : Prop := ∃ i m u, H w (box (2*i) m u) ∧ (i ≤ 1 ∨ m = 1)

theorem flip (h : Run t (.d (gap (2*r) v))) (m i j) :
    Flip (core 0 m (odd i (odd j t))) := by
  match m with
  | 0 => exact ⟨i+1, 1, _, by rw [Nat.mul_succ]; exact .a (first h i j), .inr rfl⟩
  | 1 => exact ⟨1, i, _, .a (second h i j), .inl (by decide)⟩
  | m+2 => exact ⟨1, 0, _, .a (more h m i j), .inl (by decide)⟩

theorem flip_three (m i j l w) : Flip (core 0 m (odd i (odd j (odd l w)))) :=
  flip (t := odd l w) (r := 0) (v := gap (2*l) w) (.zero _) m i j

theorem flip_chain (m i j l w) :
    Flip (core 0 0 (chain m (odd i (odd j (odd l w))))) := by
  match m with
  | 0 => exact flip_three _ _ _ _ _
  | 1 => exact flip_three 0 0 i j (odd l w)
  | 2 => exact flip_three 0 0 0 i (odd j (odd l w))
  | m+3 => rw [chain_succ, chain_succ, chain_succ]; exact flip_three _ _ _ _ _

def Solved (w : Word) := ∃ a, Run w a

def EvenAnswer (w : Word) : Prop :=
  ∃ i m u, Run w (.a (box (2*i) m u)) ∧ (i ≤ 1 ∨ m = 1)

theorem finish {m : Nat} {w x : Word} (h : Run (core 0 m w) (.a x))
    (f : Flip x) (n) : EvenAnswer (core (n+1) m w) := by
  obtain ⟨i, k, v, a, hk⟩ := f
  match n with
  | 0 => exact ⟨i, k, v, core_run h (.cons a (.nil _)), hk⟩
  | 1 => exact ⟨0, i, _, core_run h (.cons a (.cons (step_even i k v) (.nil _))), .inl (by decide)⟩
  | n+2 => exact ⟨0, 0, _, core_run h (.cons a (walk_even n i k v)), .inl (by decide)⟩

theorem regular (h : Run t (.d (gap (2*r) v))) (n m i j) :
    EvenAnswer (core (n+1) (m+1) (odd i (odd j t))) := by
  cases m with
  | zero => exact finish (second h i j) (flip_three _ _ _ _ _) n
  | succ m => exact finish (more h m i j) (flip_chain _ _ _ _ _) n

end Decidability.M4N2.Gliders.Scan.T19
