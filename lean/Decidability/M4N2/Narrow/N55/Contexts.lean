import Decidability.M4N2.Narrow.N55.Pass

/-!
# Passing the input blocks through a finite composition

A context is an iteration (X or Y) with finitely many pending
operations (F or T). We want to remove each of the blocks 0, 11
and 100 at the cost of changing the context. The key identity
is that removing 00 through one pending operation reduces to
removing 11 underneath that operation, whichever operation it is.
-/

namespace Decidability.M4N2.Narrow.N55

inductive Ctx where
  | x | y
  | F (p : Ctx)
  | T (p : Ctx)

open Ctx

def Test : Ctx → Input → Prop
  | x, w => X w
  | y, w => Y w
  | F p, w => Test p (f w)
  | T p, w => Test p (t w)

def wt : Ctx → Nat
  | x | y => 0
  | F p => wt p + 1
  | T p => wt p + 2

def stack : Nat → Ctx → Ctx
  | 0, p => p
  | n+1, p => T (stack n p)

theorem wt_stack (n p) : wt (stack n p) = wt p + 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stack, wt, ih]; omega

def Zero (p q : Ctx) : Prop := ∀ w, Test q w → Test p (z w)
def Pair (p q : Ctx) : Prop := ∀ w, Test q w → Test p (i (i w))
def Block (p q : Ctx) : Prop := ∀ w, Test q w → Test p (i (z (z w)))
def Double (p q : Ctx) : Prop := ∀ w, Test q w → Test p (z (z w))

variable {p q r : Ctx}

theorem zeroF (p) : Zero (F p) (T p) := by
  intro w h
  change Test p (f (z w))
  rw [f0]
  exact h

theorem Pair.zeroT (h : Pair p q) : Zero (T p) (F q) := by
  intro w g
  change Test p (t (z w))
  rw [t0]
  exact h _ g

theorem Pair.doubleF (h : Pair p q) : Double (F p) (F q) :=
  fun w g => zeroF p (z w) (h.zeroT w g)

theorem Pair.doubleT (h : Pair p q) : Double (T p) (T q) :=
  fun w g => h.zeroT (z w) (zeroF q w g)

theorem Double.pairF (h : Double p q) (g : Zero q r) : Pair (F p) r := by
  intro w u
  change Test p (f (i (i w)))
  rw [f11]
  exact h _ (g _ u)

theorem Block.pairT (h : Block p q) (g : Zero q r) : Pair (T p) r := by
  intro w u
  change Test p (t (i (i w)))
  rw [t11]
  exact h _ (g _ u)

theorem Double.blockF (h : Double p q) : Block (F p) (T q) := by
  intro w u
  change Test p (f (i (z (z w))))
  rw [f100]
  exact h _ u

theorem Block.blockT (h : Block p q) : Block (T p) (T q) := by
  intro w u
  change Test p (t (i (z (z w))))
  rw [t100]
  exact h _ u

theorem Block.stack (h : Block p q) (n) :
    Block (N55.stack n p) (N55.stack n q) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.blockT

theorem Pair.ff (h : Pair p q) : Pair (F (F p)) (T q) :=
  h.doubleF.pairF (zeroF q)

theorem Pair.tf (h : Pair p q) (g : Pair q r) : Pair (F (T p)) (F r) :=
  h.doubleT.pairF g.zeroT

theorem stack_T (n p) : stack n (T p) = T (stack n p) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg T ih

theorem Pair.fft (h : Pair p q) (n) (g : Pair (stack n (F q)) r) :
    Pair (stack (n+1) (F (F p))) (F r) :=
  (h.doubleF.blockF.stack n).pairT (by rw [stack_T]; exact g.zeroT)

theorem Pair.tft (h : Pair p q) (n) (g : Pair (stack (n+1) q) r) :
    Pair (stack (n+1) (F (T p))) (F r) :=
  (h.doubleT.blockF.stack n).pairT (by rw [stack_T, stack_T]; exact g.zeroT)

theorem pairX : Pair x y := fun _ h => x11 h
theorem pairY : Pair y x := fun _ h => y11 h

theorem pairXT (n) (h : Pair (stack n (F y)) r) : Pair (stack (n+1) x) (F r) := by
  have g : Block x (T (F y)) := fun _ u => x100 u
  exact (g.stack n).pairT (by rw [stack_T]; exact h.zeroT)

theorem stack_imp (h : ∀ w, Test p w → Test q w) (n) :
    ∀ w, Test (stack n p) w → Test (stack n q) w := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun w u => ih (t w) u

theorem pairXF {n} (g : Pair (stack n x) r) : Pair (stack n (F x)) r := by
  intro w h
  exact stack_imp (p := x) (q := F x) (fun _ u => Done.tail u rfl) n _ (g _ h)

theorem pairYF {n} (g : Pair (stack n (F (T y))) r) : Pair (stack n (F y)) r := by
  intro w h
  exact stack_imp (p := F (T y)) (q := F y) (fun _ u => Done.step u) n _ (g _ h)

theorem pairYT (n) : Pair (stack n y) x := by
  induction n with
  | zero => exact pairY
  | succ n ih =>
    rw [stack, ← stack_T]
    exact fun w h => stack_imp (p := y) (q := T y) (fun _ u => Done.tail u rfl) n _ (ih _ h)

end Decidability.M4N2.Narrow.N55
