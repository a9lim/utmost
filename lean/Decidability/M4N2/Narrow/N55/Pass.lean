/-!
# The leftward pass of #55

A on the first cell with a 1 waiting on the right either halts,
escapes, or returns to that 1 in B or D. Both move right to D,
writing 0 or 1. Include that bit in the result. Prepending 1 once
more gives a second pass t. We will prove that every finite
composition of f and t followed by iteration of either terminates.
-/

namespace Decidability.M4N2.Narrow.N55

abbrev Word := List (Fin 2)
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Input := Option Word

theorem bit (a : Fin 2) : a = O ∨ a = I :=
  (by decide : ∀ a : Fin 2, a = O ∨ a = I) a

def z (w : Input) := w.map (O :: ·)
def i (w : Input) := w.map (I :: ·)

def pass : Word → Input
  | 0 :: w => i (pass w)
  | 1 :: 0 :: 0 :: w => z (z (i (pass w)))
  | 1 :: 1 :: w => some (O :: O :: O :: w)
  | _ => none

def f (w : Input) : Input := w.bind pass
def t (w : Input) : Input := i (f w)

theorem f0 (w) : f (z w) = t w := by cases w <;> rfl
theorem f11 (w) : f (i (i w)) = z (z (z w)) := by cases w <;> rfl
theorem f100 (w) : f (i (z (z w))) = z (z (t w)) := by cases w <;> rfl
theorem t0 (w) : t (z w) = i (i (f w)) := by cases w <;> rfl
theorem t11 (w) : t (i (i w)) = i (z (z (z w))) := by cases w <;> rfl
theorem t100 (w) : t (i (z (z w))) = i (z (z (t w))) := by cases w <;> rfl

inductive Done (g : Input → Input) : Input → Prop where
  | stop : Done g none
  | step : Done g (g w) → Done g w

abbrev X := Done f
abbrev Y := Done t

variable {w : Input}

theorem Done.tail {g : Input → Input} (p : Done g w) (h : g none = none) : Done g (g w) := by
  cases p with
  | stop => rw [h]; exact .stop
  | step u => exact u

theorem y100 (h : Y w) : Y (i (z (z w))) := by
  induction h with
  | stop => exact .stop
  | step _ ih =>
    apply Done.step
    rw [t100]
    exact ih

theorem x000 (h : Y w) : X (z (z (z w))) := by
  induction h with
  | stop => exact .stop
  | step _ ih =>
    apply Done.step
    apply Done.step
    rw [f0, t0, f11, f0]
    exact ih

theorem y0 (h : X w) : Y (z w) := by
  induction h with
  | stop => exact .stop
  | step _ ih =>
    apply Done.step
    apply Done.step
    rw [t0, t11]
    exact y100 ih

theorem x0 (h : X (t w)) : X (z w) := by
  apply Done.step
  rw [f0]
  exact h

theorem y11 (h : X w) : Y (i (i w)) := by
  apply Done.step
  rw [t11]
  exact y100 (y0 h)

theorem x11 (h : Y w) : X (i (i w)) := by
  apply Done.step
  rw [f11]
  exact x000 h

theorem x100 (h : Y (f (t w))) : X (i (z (z w))) := by
  apply Done.step
  apply Done.step
  rw [f100, f0, t0]
  exact x11 h

end Decidability.M4N2.Narrow.N55
