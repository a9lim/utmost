/-!
# A recursion on two letters for machine #5

The letters X and Y stand for 1 and 101 on the tape, nearest cell
first. A run groups consecutive returns in A into a count. Only a
return in C at a Y needs a second call on a newly written word.
-/
namespace Decidability.M4N2.Few.F5

inductive Letter where
  | X | Y
  deriving DecidableEq, Repr

abbrev Letters := List Letter
open Letter

/-- A stop, or the first return outside A after `n` returns in A. -/
inductive Result (α : Type) where
  | stop
  | b (n : Nat) (x : α)
  | c (n : Nat) (x : α)
  | d (n : Nat) (x : α)
  deriving Repr

namespace Result

variable {α β : Type}

def map (f : α → β) : Result α → Result β
  | stop => stop
  | b k x => b k (f x)
  | c k x => c k (f x)
  | d k x => d k (f x)

def All (L : α → Prop) : Result α → Prop
  | stop => True
  | b _ x | c _ x | d _ x => L x

def inc : Result α → Result α
  | stop => stop
  | b k x => b (k+1) x
  | c k x => c (k+1) x
  | d k x => d (k+1) x

/-- Return through two zeroes written by the outgoing scan. -/
def push (y : α → α) : Result α → Result α
  | stop => stop
  | b k x => d k (y x)
  | c k x => b k (y x)
  | d k x => c k x

/-- Each return in A contributes two extra pairs. -/
def pairs (y : α → α) : Nat → Result α → Result α
  | 0, u => u
  | n+1, u => push y (push y (pairs y n u))

def turn (x y : α → α) (r s : Result α) : Result α :=
  match r with
  | stop | d .. => stop
  | b n w => pairs y n (b 0 (x w))
  | c n _ => pairs y n s.inc

theorem turn_inc (x y : α → α) (r s) :
    turn x y (inc r) s = push y (push y (turn x y r s)) := by
  cases r <;> rfl

theorem All.mono {L K : α → Prop} {r : Result α} (h : r.All L)
    (le : ∀ w, L w → K w) : r.All K := by
  cases r with
  | stop => trivial
  | _ => exact le _ h

theorem All.push {L : α → Prop} {r : Result α} (h : r.All L)
    {y} (hy : ∀ w, L w → L (y w)) : (r.push y).All L := by
  cases r with
  | stop => trivial
  | d => exact h
  | _ => exact hy _ h

theorem All.inc {L : α → Prop} {r : Result α} (h : r.All L) : r.inc.All L := by
  cases r <;> exact h

theorem All.pairs {L : α → Prop} {r : Result α} (h : r.All L)
    {y} (hy : ∀ w, L w → L (y w)) (n) : (pairs y n r).All L := by
  induction n with
  | zero => exact h
  | succ _ ih => exact (ih.push hy).push hy

end Result

abbrev putX (w : Letters) := X :: w
abbrev putY (w : Letters) := Y :: w

open Result

/-- The termination problem. The call on `x` in the last rule has
no a priori size restriction. -/
inductive Run : Letters → Result Letters → Prop where
  | nil : Run [] (.d 0 [])
  | single : Run [X] .stop
  | xy : Run (X :: Y :: w) (.c 0 (X :: w))
  | xx : Run w r → Run (X :: X :: w) (push putY r)
  | cut : Run w .stop → Run (Y :: w) .stop
  | halt : Run w (.d n x) → Run (Y :: w) .stop
  | swap : Run w (.b n x) → Run (Y :: w) (push putY (pairs putY n (.b 0 (X :: x))))
  | call : Run w (.c n x) → Run x s →
      Run (Y :: w) (push putY (pairs putY n s.inc))

def Total : Prop := ∀ w, ∃ r, Run w r

end Decidability.M4N2.Few.F5
