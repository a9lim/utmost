import Decidability.M4N2.BDScan.Reduction

/-!
# #19 from the left

Move left over a word, nearest cell first, with two ones waiting
on the right. Every successful exit across both ones is in B with
01 followed by the answer left behind. A result of none certifies
settlement, which includes reaching the known infinite right scan.
-/

namespace Decidability.M4N2.Few6.F19

open Utmost Decidability.M4N2.BDScan Variant

abbrev M := machine keep
abbrev Ends := Settles keep
abbrev Goes := Reaches M

def ones : Nat → Word → Word
  | 0, w => w
  | n+1, w => I :: ones n w

def zeros : Nat → Word → Word
  | 0, w => w
  | n+1, w => O :: zeros n w

def alts : Nat → Word → Word
  | 0, w => w
  | n+1, w => U (alts n w)

abbrev enter (q : Tag) (w r : Word) := out q r w
abbrev startF (w r : Word) := enter .b w (J r)
abbrev B (w r : Word) : Config 4 2 := .running 1 (Tape.atR (U w) r)
abbrev C (w r : Word) : Config 4 2 := .running 2 (Tape.atR (I :: w) r)

def Arrive (s : Config 4 2) (r : Word) : Option Word → Prop
  | none => Ends s
  | some w => Goes s (B w r)

def Pass (w : Word) (t : Option Word) := ∀ r, Arrive (startF w r) r t

theorem before {s s' r t} (p : Goes s s') (h : Arrive s' r t) : Arrive s r t := by
  cases t with
  | none => exact Rank.reaches_of_reaches p h
  | some => exact p.trans h

theorem after {s r z t} (p : Arrive s r t) (f : Word → Word)
    (h : ∀ w, Goes (B w r) (B (f w) z)) : Arrive s z (t.map f) := by
  cases t with
  | none => exact p
  | some w => exact Reaches.trans p (h w)

theorem sweep (q n w r) : Goes (enter q (ones n w) r) (enter q w (zeros n r)) := by
  induction n generalizing r with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    have e (k) : zeros k (O :: r) = O :: zeros k r := by
      induction k with
      | zero => rfl
      | succ _ h => exact congrArg (O :: ·) h
    exact (consume keep q _ _).trans (by rw [zeros,← e]; exact ih _)

theorem bZero (w r) : Goes (enter .b (O :: w) r) (C w r) := start keep _ _
theorem bNil (r) : Goes (enter .b [] r) (C [] r) := start keep _ []

theorem dZero (w r) : Goes (enter .d (U w) r) (startF w r) := turn keep _ _

theorem c0 (v r) : Goes (C v (O :: r)) (B v r) := ⟨1,by cases r <;> rfl⟩
theorem b0 (v r) : Goes (B v (O :: r)) (C (U v) r) := ⟨1,by cases r <;> rfl⟩

theorem c1 (v r) : Goes (C v (I :: r)) (enter .d (I :: v) (O :: r)) := ⟨1,rfl⟩

theorem b1 (v r) : Goes (B v (I :: r)) (B (I :: v) r) := ⟨3,by cases r <;> rfl⟩

theorem twoZeros (n r) : zeros (n+2) r = zeros n (P r) := by
  induction n with
  | zero => rfl
  | succ _ h => exact congrArg (O :: ·) h

theorem cPairs (n v r) : Goes (C v (zeros (2*n) r)) (C (alts n v) r) := by
  induction n generalizing r with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,twoZeros]
    exact (ih _).trans ((c0 _ _).trans (b0 _ _))

theorem bPairs (n v r) : Goes (B v (zeros (2*n) r)) (B (alts n v) r) := by
  induction n generalizing r with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,twoZeros]
    exact (ih _).trans ((b0 _ _).trans (c0 _ _))

end Decidability.M4N2.Few6.F19
