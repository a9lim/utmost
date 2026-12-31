import Decidability.M4N2.CDScan.All

/-!
# Two word operations for M6 and M7

R is the next frontier word. J on x is R on 1x. On an odd
initial run of zeros J flips all but the first output bit to
ones and moves the delimiter. On an even run it prepends zero
to R. The machines differ in just the first bit of the odd rule.
-/

namespace Decidability.M4N2.CDScan

open Variant Out

def zeros : Nat → Word → Word
  | 0, x => x
  | n+1, x => O :: zeros n x

def ones : Nat → Word → Word
  | 0, x => x
  | n+1, x => I :: ones n x

theorem zeros_add (m n x) : zeros (m+n) x = zeros n (zeros m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (O :: ·) ih

theorem ones_add (m n x) : ones (m+n) x = ones n (ones m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (I :: ·) ih

inductive Op where
  | wall | inner

inductive Act (v : Variant) : Op → Word → Word → Prop where
  | odd (k x) : Act v .inner (zeros (2*k+1) (I :: x)) (lead v :: ones (2*k+2) (O :: x))
  | even : Act v .wall x y → Act v .inner x (O :: y)
  | one : Act v .inner x y → Act v .wall (I :: x) y
  | pair : Act v .wall x y → Act v .inner y z → Act v .wall (P x) z

abbrev R (v) := Act v .wall
abbrev J (v) := Act v .inner

variable {v : Variant} {x y z : Word}

theorem odd_eval (v k x) :
    Eval v (zeros (2*k+1) (I :: x)) (a (ones (2*k+2) (O :: x))) := by
  induction k with
  | zero => exact .hit
  | succ k ih => rw [Nat.mul_succ]; exact .pass ih

theorem push_resumes (hv : v ≠ plain) {t} (p : Resume v t x) :
    Resume v (push v t) (O :: x) := by
  cases p with
  | onC => exact .onC
  | onB => simp only [push, if_neg hv]; exact .onC

def Meaning (v : Variant) : Op → Word → Word → Prop
  | .wall, x, y => Return v x y
  | .inner, x, y => ∃ t, Eval v x t ∧ Resume v (push v t) y

theorem Act.meaning (hv : v ≠ plain) {q} (p : Act v q x y) : Meaning v q x y := by
  induction p with
  | odd k x => exact ⟨_, odd_eval v k x, .onB hv⟩
  | even _ ih =>
    obtain ⟨_,g,h⟩ := ih
    exact ⟨_,g,push_resumes hv h⟩
  | one _ ih =>
    obtain ⟨_,g,h⟩ := ih
    exact ⟨_,.one g,h⟩
  | pair _ _ ih jh =>
    obtain ⟨_,g,h⟩ := ih
    obtain ⟨_,p,q⟩ := jh
    exact ⟨_,.call g h p,q⟩

def Recipe (v : Variant) (x : Word) (t : Out) :=
  (∀ y, t = a y → ∃ k w, x = zeros (2*k+1) (I :: w) ∧ y = ones (2*k+2) (O :: w)) ∧
  (∀ y, Resume v t y → R v x y)

theorem Recipe.inner (hv : v ≠ plain) {t}
    (h : Recipe v x t) (p : Resume v (push v t) y) : J v x y := by
  cases t with
  | a u =>
    obtain ⟨k,w,rfl,rfl⟩ := h.1 _ rfl
    cases p
    exact .odd k w
  | b u =>
    simp only [push, if_neg hv] at p
    cases p
    exact .even (h.2 _ (.onB hv))
  | c u =>
    cases p
    exact .even (h.2 _ .onC)

theorem push_ne (v t x) : push v t ≠ a x := by cases t <;> intro e <;> cases e

theorem Eval.recipe (hv : v ≠ plain) {t} (p : Eval v x t) : Recipe v x t := by
  induction p with
  | hit =>
    exact ⟨fun _ e => by cases e; exact ⟨0,_,rfl,rfl⟩, fun _ h => by cases h⟩
  | @one _ t _ g =>
    exact ⟨fun _ e => False.elim (push_ne v t _ e), fun _ h => .one (g.inner hv h)⟩
  | pass _ g =>
    refine ⟨?_, fun _ h => by cases h⟩
    intro y e
    cases e
    obtain ⟨k,w,rfl,rfl⟩ := g.1 _ rfl
    exact ⟨k+1,w,by rw [Nat.mul_succ]; rfl,by rw [Nat.mul_succ]; rfl⟩
  | keep e => exact False.elim (hv e)
  | @call _ _ _ u _ p _ g f =>
    exact ⟨fun _ e => False.elim (push_ne v u _ e), fun _ h => .pair (g.2 _ p) (f.inner hv h)⟩

theorem r_iff (hv : v ≠ plain) : R v x y ↔ Return v x y := by
  refine ⟨fun h => h.meaning hv, ?_⟩
  rintro ⟨_,f,g⟩
  exact (f.recipe hv).2 _ g

theorem Act.sound (hv : v ≠ plain) (h : R v x y) :
    Utmost.Reaches (machine v) (wall x) (wall y) :=
  ((r_iff hv).mp h).sound

end Decidability.M4N2.CDScan
