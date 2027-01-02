import Decidability.M4N2.Gliders.Scan.T19Regular

/-!
# Finite sequences of T19 crossings
-/

namespace Decidability.M4N2.Gliders.Scan.T19

open Utmost

/-- Perform up to n crossings, stopping at any certified escape. -/
def Depth : Nat → Word → Prop
  | 0, _ => True
  | n+1, w => Run w .done ∨ ∃ x, H w x ∧ Depth n x

/-- After the first crossing, insert one extra leading one. -/
def Extra (n : Nat) (w : Word) : Prop :=
  Run w .done ∨ ∃ x, H w x ∧ Depth n (I :: x)

variable {n i m : Nat} {w x : Word}

theorem depth_succ (h : H w x) (t : Depth n x) : Depth (n+1) w :=
  Or.inr ⟨x, h, t⟩

theorem depth_even (n i m w) : Depth n (box (2*i) m w) := by
  induction n generalizing i m w with
  | zero => trivial
  | succ n ih => exact depth_succ (step_even i m w) (ih 0 i _)

theorem depth_flip (f : Flip w) (n) : Depth n w := by
  obtain ⟨i, m, v, h, _⟩ := f
  cases n with
  | zero => trivial
  | succ n => exact depth_succ h (depth_even n i m v)

theorem Depth.consume (d : Depth n x) (a : Run w (.a x)) : Solved (put I (2*n) w) := by
  induction n generalizing x w with
  | zero => exact ⟨_, a⟩
  | succ n ih =>
    rw [Nat.mul_succ, put_add]
    rcases d with t | ⟨y, h, t⟩
    · exact ⟨_, pairs_done (.again 0 a t) n⟩
    exact ih t (pair_a a h)

theorem Extra.consume (d : Extra n x) (a : Run w (.a x)) : Depth (n+1) (chunk 0 w) := by
  rcases d with t | ⟨y, h, t⟩
  · exact Or.inl (.again 0 a t)
  exact depth_succ (.a (pair_a a h)) t

def OddTail (w : Word) := ∃ i u, w = put I (2*i+1) u ∧ (u = [] ∨ ∃ v, u = O :: v)

theorem tail_split (w : Word) : OddTail w ∨ ∃ r v, Run w (.d (gap (2*r) v)) := by
  have two : ∀ i : Nat, (∃ n, i = 2*n) ∨ ∃ n, i = 2*n+1 := by
    intro i
    rcases Nat.lt_or_ge (i%2) 1 with h | h
    · exact .inl ⟨i/2, by omega⟩
    · exact .inr ⟨i/2, by omega⟩
  rcases leading w with ⟨i, rfl⟩ | ⟨i, v, rfl⟩ <;> rcases two i with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact .inr ⟨n, [], pairs_d .blank n⟩
  · exact .inl ⟨n, [], rfl, .inl rfl⟩
  · exact .inr ⟨n, v, pairs_d (.zero v) n⟩
  · exact .inl ⟨n, _, rfl, .inr ⟨v, rfl⟩⟩

/-- The suffix after the first two odd gaps starts with an odd number
of ones. The second test is needed only for a first gap of four zeros. -/
structure Tests : Prop where
  depth : ∀ n m i j t, OddTail t → ∀ k, Depth (k+1) (core n m (odd i (odd j t)))
  extra : ∀ n i j t, OddTail t → ∀ k, Extra k (core n 1 (odd i (odd j t)))

theorem tests_of_total (h : Total .t19) : Tests := by
  have d : ∀ n w, Depth n w := by
    intro n
    induction n with
    | zero => intro; trivial
    | succ n ih =>
      intro w
      obtain ⟨a, e⟩ := h w
      cases a with
      | done => exact Or.inl e
      | a x => exact depth_succ (.a e) (ih _)
      | d x => exact depth_succ (.d e) (ih _)
  refine ⟨fun _ _ _ _ _ _ _ => d _ _, ?_⟩
  intro n i j t _ k
  obtain ⟨a, e⟩ := h (core n 1 (odd i (odd j t)))
  cases a with
  | done => exact .inl e
  | a x => exact .inr ⟨_, .a e, d _ _⟩
  | d x => exact .inr ⟨_, .d e, d _ _⟩

end Decidability.M4N2.Gliders.Scan.T19
