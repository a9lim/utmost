import Decidability.M4N2.Gliders.T2.Tape

/-!
# Four word recursions for T2

M starts on a leading 1. P and F already have 101 and 1011 in
front of their inputs. Z acts under the pending run of ones.
The effects on length are exact. In particular P always delivers
a word starting in 1 for the nested call to M.
-/

namespace Decidability.M4N2.Gliders.T2

open Utmost

inductive Mode where
  | m | p | f | z

open Mode

inductive Eval : Mode → Word → Word → Prop where
  | m11 {w} : Eval m (J w) (A w)
  | m101 {w x} : Eval p w x → Eval m (X w) x
  | p0 {w x} : Eval z w x → Eval p (O :: w) (X x)
  | p1 {w x} : Eval f w x → Eval p (I :: w) x
  | f1 {w x} : Eval f w x → Eval f (I :: w) (I :: x)
  | f01 {w x y} : Eval p w x → Eval m x y → Eval f (A w) (X y)
  | z0 {w x} : Eval z w x → Eval z (O :: w) (I :: x)
  | z11 {w} : Eval z (J w) (Y w)
  | z101 {w x y} : Eval p w x → Eval m x y → Eval z (X w) (I :: y)

def Meaning : Mode → Word → Word → Prop
  | m, w, x => Ret w x
  | p, w, x => Ret (X w) x
  | f, w, x => Ret (X (I :: w)) x
  | z, w, x => Pending w x

def gain : Mode → Nat
  | m => 0
  | p => 3
  | f => 4
  | z => 1

variable {a : Mode} {w x y : Word}

theorem Eval.sound (h : Eval a w x) : Meaning a w x := by
  induction h with
  | m11 => exact two _
  | m101 _ ih | p1 _ ih => exact ih
  | p0 _ ih => exact frontZero ih
  | f1 _ ih => exact frontOne ih
  | f01 _ _ ih jh => exact frontNested ih jh
  | z0 _ ih => exact waitZero ih
  | z11 => exact waitTwo _
  | z101 _ _ ih jh => exact waitNested ih jh

theorem Eval.len (h : Eval a w x) : x.length = w.length + gain a := by
  induction h with
  | m11 | z11 => rfl
  | m101 _ ih | p1 _ ih => exact ih
  | p0 _ ih => exact congrArg (· + 3) ih
  | f1 _ ih | z0 _ ih => exact congrArg Nat.succ ih
  | f01 _ _ ih jh => exact congrArg (· + 3) (jh.trans ih)
  | z101 _ _ ih jh => exact congrArg Nat.succ (jh.trans ih)

theorem Eval.leadF (h : Eval f w x) : ∃ t, x = I :: t := by
  cases h <;> exact ⟨_,rfl⟩

theorem Eval.lead (h : Eval p w x) : ∃ t, x = I :: t := by
  cases h with
  | p0 => exact ⟨_,rfl⟩
  | p1 h => exact h.leadF

def K (w y) := ∃ x, Eval f w x ∧ Eval m x y

/-- At the right edge, J takes two restarts to remove the leading
bit of the P result. -/
def Jump (w t) := Eval p w (I :: t)

def wall (w) := D (X w) []
def base (w) := wall (Y w)

theorem wall11 (w) : Reaches machine (D (J w) []) (wall w) := ⟨7,rfl⟩

theorem Jump.reaches (h : Jump w x) : Reaches machine (wall w) (wall x) :=
  (down (X w) []).trans (((show Ret (X w) (I :: x) from Eval.sound h) [I]).trans
    ((up (I :: x) []).trans (wall11 x)))

theorem jumpY (w) : Jump (Y w) (A (Y w)) := Eval.p0 .z11

theorem K.reaches (h : K w y) : Reaches machine (base w) (base y) := by
  obtain ⟨x, h, g⟩ := h
  have j : Jump (A (Y w)) (Y y) := Eval.p0 (.z101 (.p1 h) g)
  exact (jumpY w).reaches.trans j.reaches

end Decidability.M4N2.Gliders.T2
