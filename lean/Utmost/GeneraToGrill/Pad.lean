import Utmost.GrillTagSpaced
import Utmost.GeneraToGrill.Program

/-!
# Genera Tag to Grill Tag: a free run, and spaced words

Two facts about the compilation that a machine may lean on
(`Utmost/GrillTagSpaced.lean`).

* **Run 1 is free.** No one is ever read with the pointer at index 1 of the
  program, so the run there can have any length. `runsPad G p` is `runs G`
  with `p` added to that run. Its weight is `p` more (`weight_runsPad`), and
  it fits (`fit_runsPad`), which is what the simulation needs of it:
  `halts_iff_pad` is in `GeneraToGrill.lean`.
* **The word is spaced.** A word in Encoding E is made of blocks of zeros
  and of grills, so every one of it is followed by a zero (`spaced_word`).
-/

namespace Utmost.GeneraToGrill

open GrillTag

variable {k : Nat}

/-! ## One entry of a list lengthened -/

/-- The list `l` with `p` added to its entry at index 1. The three cases do
    not overlap, so the definition depends on no axiom. -/
def bump (p : Nat) : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: l => a :: (b + p) :: l

theorem bump_zero (l : List Nat) : bump 0 l = l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem length_bump (p : Nat) (l : List Nat) : (bump p l).length = l.length := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem getD_bump (p : Nat) (l : List Nat) {i : Nat} (hi : i ≠ 1) :
    (bump p l).getD i 0 = l.getD i 0 := by
  match l, i, hi with
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: _, 1, hi => exact absurd rfl hi
  | _ :: _ :: _, _ + 2, _ => rfl

theorem weight_bump (p : Nat) (l : List Nat) (h : 2 ≤ l.length) :
    GrillTag.weight (bump p l) = GrillTag.weight l + p := by
  match l, h with
  | a :: b :: l, _ =>
    show a + 1 + (b + p + 1 + GrillTag.weight l) = a + 1 + (b + 1 + GrillTag.weight l) + p
    omega

/-! ## The program with run 1 lengthened -/

/-- `runs G` with `p` added to the run at index 1. -/
def runsPad (G : Genera k) (p : Nat) : List Nat := bump p (runs G)

theorem runsPad_zero (G : Genera k) : runsPad G 0 = runs G := bump_zero _

theorem runsPad_length (G : Genera k) (p : Nat) : (runsPad G p).length = 14 * unit k := by
  rw [runsPad, length_bump, runs_length]

theorem weight_runsPad (G : Genera k) (p : Nat) :
    GrillTag.weight (runsPad G p) = GrillTag.weight (runs G) + p := by
  have ha : unit k = 28 * (k + 1) := rfl
  exact weight_bump p _ (by rw [runs_length]; omega)

/-- Away from index 1 the runs are those of `runs G`. -/
theorem runAt_runsPad (G : Genera k) (p : Nat) {q : Nat} (hq : q % (14 * unit k) ≠ 1) :
    runAt (runsPad G p) q = runAt (runs G) q := by
  unfold runAt
  rw [runsPad_length, runs_length]
  exact getD_bump p _ hq

/-- The program with run 1 lengthened has all that the simulation reads. -/
theorem fit_runsPad (G : Genera k) (p : Nat) : Fit G (runsPad G p) :=
  (fit_runs G).of_agree fun _ hq => runAt_runsPad G p hq

/-! ## Spaced words -/

theorem spaced_zeros_append (n : Nat) (u : List Bool) :
    GrillTag.spaced (zeros n ++ u) = GrillTag.spaced u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show GrillTag.spaced (false :: (zeros n ++ u)) = _
    exact ih

/-- A one in front of a grill is followed by the grill's first zero. -/
theorem spaced_one_grill (n : Nat) (u : List Bool) :
    GrillTag.spaced (true :: (grill n ++ u)) = GrillTag.spaced u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show GrillTag.spaced (true :: false :: true :: (grill n ++ u)) = _
    exact ih

theorem spaced_grill_append (n : Nat) (u : List Bool) :
    GrillTag.spaced (grill n ++ u) = GrillTag.spaced u := by
  cases n with
  | zero => rfl
  | succ n =>
    show GrillTag.spaced (false :: true :: (grill n ++ u)) = _
    exact spaced_one_grill n u

/-- Encoding E of a symbol is zeros and grills. -/
theorem spaced_core_append (y z : Nat) (u : List Bool) :
    GrillTag.spaced (core k y z ++ u) = GrillTag.spaced u := by
  unfold core
  simp only [List.append_assoc, spaced_zeros_append, spaced_grill_append]

/-- In a word in Encoding E every one is followed by a zero. -/
theorem spaced_word (G : Genera k) (w : List (Fin k)) : GrillTag.spaced (word G w) = true := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    show GrillTag.spaced (core k y.val _ ++ word G w) = true
    rw [spaced_core_append]
    exact ih

end Utmost.GeneraToGrill
