import Decidability.M4N2.Few.F5.Runs

/-!
# A productive three-step cycle under Y for #5

A B return with counter 2 and a payload beginning YYY reappears
after three more Y frames. Each round inserts XXYXY just after YYY.
Consequently no fixed number of initial Y letters forces a stop.
-/

namespace Decidability.M4N2.Few.F5

open Letter Result

theorem Run.unique {w r s} (h : Run w r) (g : Run w s) : r = s := by
  induction h generalizing s with
  | nil | single | xy => cases g <;> rfl
  | xx _ ih =>
    cases g with
    | xx f => rw [ih f]
  | cut _ ih | halt _ ih | swap _ ih =>
    cases g with
    | cut f | halt f | swap f | call f _ =>
      have e := ih f
      cases e <;> rfl
  | call _ _ ih ig =>
    cases g with
    | cut f | halt f | swap f => cases ih f
    | call f g =>
      cases ih f
      rw [ig g]

namespace YPump

def block (t : Letters) := X :: X :: Y :: X :: Y :: t

def first (t : Letters) := b 2 (Y :: Y :: Y :: t)
def second (t : Letters) := c 0 (Y :: Y :: Y :: X :: Y :: Y :: Y :: t)
def third (t : Letters) := c 1 (Y :: X :: Y :: Y :: X :: Y :: X :: Y :: t)

variable {w t : Letters}

theorem one (h : Run w (first t)) : Run (Y :: w) (second t) :=
  Run.swap h

theorem two (h : Run w (second t)) : Run (Y :: w) (third t) := by
  have a : Run (Y :: X :: Y :: Y :: Y :: t) (b 1 (Y :: X :: Y :: t)) :=
    Run.call Run.xy Run.xy
  have g : Run (Y :: Y :: X :: Y :: Y :: Y :: t) (b 0 (Y :: Y :: X :: Y :: X :: Y :: t)) :=
    Run.swap a
  exact Run.call h (Run.swap g)

theorem three (h : Run w (third t)) : Run (Y :: w) (first (block t)) :=
  Run.call h (Run.call Run.xy Run.xy)

def base : Letters := [X, Y, X, Y, Y, X, X]

theorem seed : Run (Y :: base) (first []) := by
  have a : Run [Y,X,X] (c 1 []) := Run.call Run.nil.xx Run.nil
  have g : Run [Y,Y,X,X] (d 1 [Y,Y]) := Run.call a Run.nil
  exact Run.call Run.xy g.xx

theorem five : Run (List.replicate 5 Y ++ base) (second (block [])) :=
  one (three (two (one seed)))

theorem cycle (h : Run w (first t)) (n : Nat) :
    ∃ z, Run (List.replicate (3*n) Y ++ w) (first z) := by
  induction n with
  | zero => exact ⟨_, h⟩
  | succ n ih =>
    obtain ⟨z, g⟩ := ih
    rw [Nat.mul_succ, List.replicate_succ, List.replicate_succ, List.replicate_succ]
    exact ⟨_, three (two (one g))⟩

theorem no_cutoff (n : Nat) : ∃ w, ¬ Run (List.replicate n Y ++ w) .stop := by
  obtain ⟨z, g⟩ := cycle seed n
  have he : 3*n = n + 2*n := by omega
  have add : ∀ i j, List.replicate (i+j) Y = List.replicate i Y ++ List.replicate j Y := by
    intro i j
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]
  rw [he, add, List.append_assoc] at g
  exact ⟨List.replicate (2*n) Y ++ Y :: base, fun f => by cases g.unique f⟩

end YPump

end Decidability.M4N2.Few.F5
