import Decidability.M4N2.Few.F12.Bottom

/-!
# Reducing #12 to the outputs of shortest growth prefixes

An arbitrary finite number of growths is allowed before reaching
another command. It suffices to prove accessibility for the
output of each shortest growth prefix, minus its inert final T.
-/

namespace Decidability.M4N2.Few.F12

open Utmost Cmd Out

theorem acc_snocT {k} (h : Acc Next k) : Acc Next (k ++ [T]) := by
  induction h with
  | intro k _ ih =>
    constructor
    intro u g
    have e := grow_iff.mpr g
    rw [grow_snocT] at e
    cases t : grow k with
    | none => rw [t] at e; cases e
    | some v =>
      rw [t] at e
      cases e
      exact ih v (grow_iff.mp t)

theorem mass_snoc (k : Stack) (d : Cmd) : mass (k ++ [d]) = mass k + mass [d] := by
  induction k with
  | nil => exact (Nat.zero_add _).symm
  | cons a k ih =>
    cases a <;> simp only [List.cons_append, mass] at * <;> omega

/-- All the growths in this test end in T, which has no effect
on the remaining iteration. Dropping it restores the input mass. -/
def Shortest : Prop := ∀ {x y : Stack}, grow x = none →
    Next (y ++ [T]) (x ++ [R]) → mass y = mass (x ++ [R]) → Acc Next y

theorem Shortest.snoc (h : Shortest) {k} (hk : Acc Next k) (d : Cmd) :
    Acc Next (k ++ [d]) := by
  induction hk with
  | intro k _ ih =>
    constructor
    intro u g
    cases t : grow k with
    | some v =>
      have e := g.unique ((grow_iff.mp t).append [d])
      rw [e]
      exact ih v (grow_iff.mp t)
    | none =>
      cases d with
      | T =>
        have j := grow_iff.mpr g
        rw [grow_snocT,t] at j
        cases j
      | R =>
        obtain ⟨y,rfl⟩ := grow_snocR t g
        have m := g.mass_eq
        rw [mass_snoc y] at m
        exact acc_snocT (h t g (Nat.succ.inj m))

theorem termination_iff_shortest : Termination ↔ Shortest := by
  constructor
  · intro h _ y _ _ _
    exact h.apply y
  · intro h
    constructor
    intro k
    rw [← List.reverse_reverse k]
    induction k.reverse with
    | nil =>
      constructor
      intro u g
      cases grow_iff.mpr g
    | cons d k ih => rw [List.reverse_cons]; exact h.snoc ih d

theorem code_decided_of_shortest (h : Shortest) :
    MachineDecidedBy (TM.ofCode 4 2 837013561)
      (deciderOfTermination (termination_iff_shortest.mpr h)) :=
  code_decided_of_termination (termination_iff_shortest.mpr h)

end Decidability.M4N2.Few.F12
