import Decidability.M4N2.Gliders.Scan.Stops

/-!
# One word suffices for the three gliders

A scan starts in B on the first input cell with a zero immediately
to its left. It can stop or return across that zero to the preceding
cell, either in A with output x or in D with output 0x.

On 10 the 1 glides across the 0. Upon reaching a second 1, the
machine writes 10 and scans the remaining word. An A return makes
a second scan on its output. The only parameter in the return
rules is the pair of bits left by crossing a zero in D.
-/

namespace Decidability.M4N2.Gliders.Scan

open Utmost

def pair : Kind → Word → Word
  | .f14, x => O :: O :: x
  | .t20, x => I :: O :: x
  | .t19, x => I :: I :: x

def put (i : Fin 2) : Nat → Word → Word
  | 0, w => w
  | k+1, w => i :: put i k w

abbrev chunk (k : Nat) (w : Word) := I :: put O k (I :: w)

inductive Out where
  | done
  | a (x : Word)
  | d (x : Word)

def cross (p : Kind) (k : Nat) : Out → Out
  | .done => .done
  | .a x => .a (put I k (I :: x))
  | .d x => .a (put I k (pair p x))

def turn (p : Kind) : Nat → Word → Out
  | 0, x => .d (O :: O :: x)
  | k+1, x => .a (put I k (pair p (O :: O :: x)))

/-- The outstanding totality question involves only this recursion. -/
inductive Eval (p : Kind) : Word → Out → Prop where
  | blank : Eval p [] (.d [I])
  | zero (w) : Eval p (O :: w) (.d (I :: w))
  | last (k) : Eval p (I :: put O k []) .done
  | wall : Eval p (Scan.wall p) .done
  | long : p = .f14 → Eval p longWall .done
  | done (k) {w} : Eval p w .done → Eval p (chunk k w) .done
  | back (k) {w x} : Eval p w (.d x) → Eval p (chunk k w) (turn p k x)
  | again (k) {w x a} : Eval p w (.a x) → Eval p x a → Eval p (chunk k w) (cross p k a)

def Total (p : Kind) := ∀ w, ∃ a, Eval p w a

def Return (p : Kind) (c : Config 4 2) (l : Word) : Out → Prop
  | .done => Settles p c
  | .a x => Reaches (table p) c (A x l)
  | .d x => Reaches (table p) c (D x l)

variable {p : Kind} {w x l : Word} {c c' : Config 4 2} {a : Out}

theorem Return.pre (t : Return p c' l a) (r : Reaches (table p) c c') : Return p c l a := by
  cases a with
  | done => exact Rank.reaches_of_reaches r t
  | a _ | d _ => exact r.trans t

theorem glide_step (p w l) : Reaches (table p) (B (I :: O :: w) l) (B (I :: w) (O :: l)) :=
  ⟨3, rfl⟩

theorem put_end (i k x) : put i k (i :: x) = i :: put i k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons i) ih

theorem glide_over (p k w l) :
    Reaches (table p) (B (I :: put O k w) l) (B (I :: w) (put O k l)) := by
  induction k generalizing l with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have u := ih (O :: l)
    rw [put_end] at u
    exact (glide_step _ _ _).trans u

theorem chunk_step (p k w l) : Reaches (table p) (B (chunk k w) l) (S w (I :: put O k l)) :=
  (glide_over _ _ _ _).trans ⟨2, by cases w <;> rfl⟩

theorem zeroA (p x l) : Reaches (table p) (A x (O :: l)) (A (I :: x) l) :=
  ⟨1, by cases l <;> rfl⟩

theorem zeroD (p x l) : Reaches (table p) (D x (O :: l)) (A (pair p x) l) := by
  cases p with
  | f14 | t20 => exact ⟨1, by cases l <;> rfl⟩
  | t19 => exact ⟨3, by cases l <;> rfl⟩

theorem zerosA (p k x l) : Reaches (table p) (A x (put O k l)) (A (put I k x) l) := by
  induction k generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have u := ih (I :: x)
    rw [put_end] at u
    exact (zeroA _ _ _).trans u

theorem Return.crossed (k) (t : Return p c (put O k (O :: l)) a) :
    Return p c l (cross p k a) := by
  rw [put_end] at t
  cases a with
  | done => exact t
  | a _ => exact Reaches.trans t ((zeroA _ _ _).trans (zerosA _ _ _ _))
  | d _ => exact Reaches.trans t ((zeroD _ _ _).trans (zerosA _ _ _ _))

theorem turn_back (p k x l) : Return p (D x (I :: put O k (O :: l))) l (turn p k x) := by
  have r : Reaches (table p) (D x (I :: put O k (O :: l))) (D (O :: O :: x) (put O k l)) := by
    rw [put_end]
    exact ⟨2, by cases put O k l <;> rfl⟩
  cases k with
  | zero => exact r
  | succ k => exact r.trans ((zeroD _ _ _).trans (zerosA _ _ _ _))

theorem oneA (p x l) : Reaches (table p) (A x (I :: l)) (S x l) :=
  ⟨1, by cases x <;> rfl⟩

theorem Eval.sound (t : Eval p w a) (l) : Return p (S w l) l a := by
  induction t generalizing l with
  | blank => exact ⟨2, by cases l <;> rfl⟩
  | zero _ => exact ⟨2, by cases l <;> rfl⟩
  | last k =>
    have u : Settles p (B [I] (put O k (O :: l))) := ⟨0, rfl⟩
    exact Rank.reaches_of_reaches (glide_over p k [] (O :: l)) u
  | wall => exact ⟨0, by cases p <;> rfl⟩
  | long e => subst p; exact ⟨0, rfl⟩
  | done k _ ih =>
    exact Rank.reaches_of_reaches (chunk_step p k _ (O :: l)) (ih _)
  | back k _ ih =>
    exact (turn_back _ _ _ _).pre ((chunk_step _ _ _ _).trans (ih _))
  | again k _ _ ih ih' =>
    exact ((ih' _).crossed k).pre ((chunk_step _ _ _ _).trans
      (Reaches.trans (ih _) (oneA _ _ _)))

end Decidability.M4N2.Gliders.Scan
