import Decidability.M4N2.Zigzags.T14.Pass

/-!
# The drifting bouncer of T14

In four visits to the right end, the left word acquires two
blocks of 1000 before the marker 01111 and four zeros after it.
Nothing past the marker is needed to continue.
-/

namespace Decidability.M4N2.Zigzags.T14

open Utmost Phase

theorem wall_step (n w) :
    Reaches machine (step machine (visit n (W w))) (visit (n+2) (W (O :: Z w))) := by
  have a : Reaches machine (step machine (visit n (W w)))
      (visit (n+1) (zeros 5 (I :: I :: w))) :=
    Scan.one.delayed n 0
  exact a.trans ((show Reaches machine _ (step machine _) from ⟨1, rfl⟩).trans
    (Scan.one.delayed (n+1) 4))

theorem wall_of (n w) : wall (blocks n (W w)) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem of_wall (w : Word) (h : wall w = true) : ∃ n v, w = blocks n (W v) := by
  fun_induction wall w with
  | case1 w ih =>
    obtain ⟨n, v, rfl⟩ := ih h
    exact ⟨n+1, v, rfl⟩
  | case2 => exact ⟨0, _, rfl⟩
  | case3 => contradiction

theorem of_safe (w : Word) (h : safe w = true) : ∃ n v, w = O :: P (blocks n (W v)) := by
  unfold safe at h
  split at h
  · obtain ⟨n, v, rfl⟩ := of_wall _ h
    exact ⟨n, v, rfl⟩
  · contradiction

theorem wall_runs (k : Nat) (n w) : (run machine k (visit n (W w))).isHalted = false := by
  induction k generalizing n w with
  | zero => rfl
  | succ k ih =>
    obtain ⟨m, hm⟩ := wall_step n w
    have a := ih (n+2) (O :: Z w)
    rw [← hm, ← run_add, Nat.add_comm, run_add] at a
    rw [run]
    cases e : run machine k (step machine (visit n (W w))) with
    | running => rfl
    | halted => rw [e, run_halted] at a; contradiction

theorem escape_runs (k : Nat) (r) :
    (run machine k (.running 0 ⟨[], O, r⟩)).isHalted = false := by
  induction k using Nat.strongRecOn generalizing r with
  | _ k prev =>
    match k with
    | 0 | 1 | 2 => rfl
    | n+3 => exact prev n (by omega) (I :: r)

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, b⟩⟩
  · exact Bool.false_ne_true ((escape_runs k r).symm.trans hk)
  · obtain ⟨n, v, rfl⟩ := of_safe l b
    exact Bool.false_ne_true ((wall_runs k n v).symm.trans hk)

theorem wall_settles (w n) : Settles (visit n (W w)) := ⟨0, wall_of n w⟩

end Decidability.M4N2.Zigzags.T14
