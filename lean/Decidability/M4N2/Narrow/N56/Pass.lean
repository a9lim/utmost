/-!
# The rightward pass of #56

Represent a return to the left in C with x by 0x and one in D by
1x. The pass is undefined if it halts or escapes. We propagate
undefinedness through all operations, including prepending a bit.
-/

namespace Decidability.M4N2.Narrow.N56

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
  | 1 :: 0 :: 1 :: w => z (i (i (pass w)))
  | 1 :: 1 :: w => some (O :: I :: O :: w)
  | _ => none

def f (w : Input) : Input := w.bind pass
def t (w : Input) : Input := i (f w)

theorem f0 (w) : f (z w) = i (f w) := by cases w <;> rfl
theorem f101 (w) : f (i (z (i w))) = z (i (i (f w))) := by cases w <;> rfl
theorem f11 (w) : f (i (i w)) = z (i (z w)) := by cases w <;> rfl
theorem f100 (w) : f (i (z (z w))) = none := by cases w <;> rfl

inductive Done (g : Input → Input) : Input → Prop where
  | stop : Done g none
  | step : Done g (g w) → Done g w

abbrev X := Done f
abbrev Y := Done t

variable {w : Input}

theorem y101 (h : Y w) : Y (i (z (i w))) := by
  induction h with
  | stop => exact .stop
  | step _ ih =>
    apply Done.step
    rw [t, f101]
    exact ih

theorem x011 (h : Y w) : X (z (i (i w))) := by
  induction h with
  | stop => exact .stop
  | step _ ih =>
    apply Done.step
    apply Done.step
    rw [f0, f11, f101, f0]
    exact ih

theorem y0 (h : X w) : Y (z w) := by
  induction h with
  | stop => exact .stop
  | step _ ih =>
    apply Done.step
    apply Done.step
    simp only [t, f0, f11]
    exact y101 ih

theorem y11 (h : X w) : Y (i (i w)) := by
  apply Done.step
  rw [t, f11]
  exact y101 (y0 h)

theorem x0 (h : X (i (f w))) : X (z w) := by
  apply Done.step
  rw [f0]
  exact h

theorem x101 (h : Y (f w)) : X (i (z (i w))) := by
  apply Done.step
  rw [f101]
  exact x011 h

theorem x111 (h : Y (f (i (f w)))) : X (i (i (i w))) := by
  apply Done.step
  apply Done.step
  rw [f11, f0, f101]
  exact x101 h

theorem x110 : X (i (i (z w))) := by
  apply Done.step
  apply Done.step
  rw [f11, f0, f100]
  exact .stop

theorem x100 : X (i (z (z w))) := by
  apply Done.step
  rw [f100]
  exact .stop

theorem y100 : Y (i (z (z w))) := by
  apply Done.step
  rw [t, f100]
  exact .stop

end Decidability.M4N2.Narrow.N56
