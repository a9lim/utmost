import Decidability.M4N2.Gliders.Scan.T19Depth

/-!
# Only suffixes starting with an odd number of ones need tests on T19
-/

namespace Decidability.M4N2.Gliders.Scan.T19

open Utmost

variable {n m k i j : Nat} {t x : Word}

theorem box_eq {u v : Word} {l : Nat} (e : box i m u = box j l v) :
    i = j ∧ m = l ∧ u = v := by
  obtain ⟨a, b⟩ := ones_eq (x := odd m u) (y := odd l v) (i := i+2) (j := j+2) e
  obtain ⟨c, d⟩ := zeros_eq b
  exact ⟨by omega, by omega, d⟩

def Stable (n m : Nat) := n ≤ 1 ∨ m = 1

def Covered (k : Nat) :=
  ∀ n m i j t, Stable n m → Depth k (core n m (odd i (odd j t)))

theorem covered_answer (ih : Covered k)
    (a : EvenAnswer (core n m t)) : Depth (k+1) (core n m t) := by
  obtain ⟨l, r, u, h, p⟩ := a
  obtain ⟨_, _, _, e, i, _, rfl, j, v, rfl, _⟩ :=
    (info h).2.2 ⟨_, _, _, rfl, trivial⟩
  obtain ⟨_, _, rfl⟩ := box_eq e
  exact depth_succ (.a h) (ih l r i j v p)

theorem extra_answer (k : Nat) (a : EvenAnswer x) : Extra k x := by
  obtain ⟨l, r, u, h, _⟩ := a
  exact .inr ⟨_, .a h, by
    have d := depth_even k (l+1) r u
    rw [Nat.mul_succ] at d
    exact d⟩

theorem extra (test : Tests) (ih : Covered k) (n i j t) :
    Extra k (core n 1 (odd i (odd j t))) := by
  rcases tail_split t with a | ⟨r, v, a⟩
  · exact test.extra n i j t a k
  cases n with
  | zero =>
    exact .inr ⟨_, .a (second a i j), ih 1 i 1 j (odd r v) (.inl (by decide))⟩
  | succ n => exact extra_answer k (regular a n 0 i j)

theorem covered (test : Tests) (k) : Covered k := by
  induction k with
  | zero => intro _ _ _ _ _ _; trivial
  | succ k ih =>
    intro n m i j t p
    rcases tail_split t with a | ⟨r, v, a⟩
    · exact test.depth n m i j t a k
    match n, m with
    | 0, m => exact depth_flip (flip a m i j) _
    | n+1, m+1 => exact covered_answer ih (regular a n m i j)
    | 1, 0 => exact (extra test ih i j r v).consume (first a i j)
    | n+2, 0 => unfold Stable at p; exfalso; omega

theorem needed (test : Tests) : Need := by
  intro n m i j t _
  rcases tail_split t with a | ⟨r, v, a⟩
  · rcases test.depth n m i j t a 0 with d | ⟨_, h, _⟩
    · exact ⟨_, d⟩
    cases h with
    | a h => exact ⟨_, h⟩
    | d h => exact ⟨_, h⟩
  match n, m with
  | n, 0 =>
    rw [core_eq]
    exact (covered test n i 1 j r v (.inr rfl)).consume (first a i j)
  | 0, 1 => exact ⟨_, second a i j⟩
  | 0, m+2 => exact ⟨_, more a m i j⟩
  | n+1, m+1 =>
    obtain ⟨_, _, _, h, _⟩ := regular a n m i j
    exact ⟨_, h⟩

theorem tests_iff : Tests ↔ Total .t19 :=
  ⟨fun h => complete (remaining (needed h)), tests_of_total⟩

theorem decided_of_tests (h : Tests) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (tests_iff.mp h)) :=
  code_decided _

end Decidability.M4N2.Gliders.Scan.T19
