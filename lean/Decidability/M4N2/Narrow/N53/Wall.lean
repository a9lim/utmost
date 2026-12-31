import Decidability.M4N2.Narrow.N53.Total

/-!
# An indefinitely growing family on the right frontier

Sixteen successive T passes take the 49-bit wall to itself
followed by another 16 bits. Any suffix beyond it is copied.
-/

namespace Decidability.M4N2.Narrow.N53

open Utmost

def extra : Word := [I,O,O,I,I,I,O,O,O,O,I,I,I,O,O,O]

set_option maxHeartbeats 3000000 in
theorem wall_check :
    read 128 (List.replicate 16 .t) wall = .ok (wall ++ extra) [] := by decide +kernel

theorem wall_step (w : Word) :
    Eval (List.replicate 16 .t) (wall ++ w) (wall ++ (extra ++ w)) := by
  have g := read_sound 128 (List.replicate 16 .t) wall
  rw [wall_check] at g
  exact (g _ _).mpr ⟨_, .nil, (List.append_assoc ..).symm⟩

def visit (w) := enter (I :: w) []

theorem jump {w x} (e : Eval [.t] w x) :
    Reaches machine (step machine (visit w)) (visit x) :=
  (fI e.tape) []

theorem many {w x : Word} {n} (e : Eval (List.replicate n .t) w x) :
    Reaches machine (visit w) (visit x) := by
  induction n generalizing w with
  | zero => cases e; exact .refl _ _
  | succ n ih =>
    change Eval ([.t] ++ List.replicate n .t) w x at e
    obtain ⟨_, a, b⟩ := e.split
    exact (show Reaches machine (visit w) (step machine (visit w)) from ⟨1, rfl⟩).trans
      ((jump a).trans (ih b))

theorem safe_next (w : Word) (h : safe w = true) :
    ∃ x, Reaches machine (step machine (enter w [])) (enter x []) ∧ safe x = true := by
  match w with
  | [] => contradiction
  | i :: v =>
    rcases bit i with rfl | rfl
    · exact ⟨O :: O :: v, ⟨2, rfl⟩, rfl⟩
    · obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.mp
        (show wall.isPrefixOf v = true from h)
      have a : Eval ([.t] ++ List.replicate 15 .t) _ _ := wall_step u
      obtain ⟨_, b, c⟩ := a.split
      exact ⟨_, (jump b).trans (many c), List.isPrefixOf_iff_prefix.mpr ⟨_, rfl⟩⟩

theorem safe_runs (k : Nat) (w : Word) (h : safe w = true) :
    (run machine k (enter w [])).isHalted = false := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x, ⟨m, hm⟩, b⟩ := safe_next w h
    have a := ih x b
    rw [← hm, ← run_add, Nat.add_comm, run_add] at a
    rw [run]
    cases e : run machine k (step machine (enter w [])) with
    | running => rfl
    | halted => rw [e, run_halted] at a; contradiction

theorem aux_runs (k : Nat) (b) : (run machine k (aux [] b)).isHalted = false := by
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => rfl
    | n+3 => exact ih n (by omega) (I :: b)

theorem escape_sound (q t) (h : escape q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [escape, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, b⟩⟩
  · exact Bool.false_ne_true ((aux_runs k r).symm.trans hk)
  · exact Bool.false_ne_true ((safe_runs k l b).symm.trans hk)

end Decidability.M4N2.Narrow.N53
