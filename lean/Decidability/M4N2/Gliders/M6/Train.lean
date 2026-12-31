import Decidability.M4N2.CDScan.Power

/-!
# Powers of J on M6

The two-step identities here move one 10 from a repeated block
or build such a block at the front. They give a uniform formula
for the inner part of the two-parameter drift.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant

abbrev inner := J clear
abbrev twice := Power clear 2
abbrev A (x : Word) := I :: H x
abbrev U (x : Word) := O :: I :: x
abbrev tail (n : Nat) (x : Word) := ones (2*n+2) (U x)

def train : Nat → Word → Word
  | 0, x => x
  | a+1, x => T (train a x)

/-- A block with a growing leading run of zeros and a growing
middle run of 10's. -/
abbrev block (k a : Nat) (s : Word) := zeros (2*k+1) (I :: I :: train a s)

theorem first (x) : inner (U x) (A x) := .odd 0 _

theorem advance (k a s) : twice (block k a s) (block (k+1) (a+1) s) := by
  have g : inner (block k a s) (ones (2*k+3) (U (train a s))) :=
    .odd k _
  exact .two g ((first _).shift (2*k+3))

theorem advanceN (k a m s) :
    Power clear (2*m) (block k a s) (block (k+m) (a+m) s) := by
  induction m with
  | zero => exact .refl
  | succ m ih => exact ih.trans (advance _ _ _)

variable {x y : Word}

/-- On H = 110, one extra input 1 turns into one extra output zero. -/
theorem promote (p : twice (H x) y) : twice (H (I :: x)) (O :: y) :=
  .two (first x).inc.inc p.inner

theorem weave (p : twice x y) : twice (U (U x)) (zeros 4 y) :=
  .two (first (U x)) p.inner.inc.inc.inc

theorem weaveN (a : Nat) (x y) (p : twice (O :: x) y) :
    twice (O :: train (2*a) x) (zeros (4*a) y) := by
  induction a with
  | zero => exact p
  | succ a ih => exact weave ih

theorem afterPair (p : twice x y) (q : inner (zeros 3 y) z) :
    twice (H (O :: I :: x)) z :=
  .two p.inner.inc.inc q

theorem atTail (n x) :
    twice (H (O :: tail n x)) (I :: I :: A (tail n (T x))) := by
  have p : twice (ones (2*n+1) (U x)) (ones (2*n+3) (O :: H x)) :=
    .two ((first x).shift (2*n+1)) (.odd n _)
  exact afterPair p (.odd 1 _)

theorem base (n x) :
    twice (H (A (tail n x))) (block 1 0 (A (tail n (T x)))) :=
  promote (promote (promote (atTail n x)))

theorem mid (a n x) :
    twice (O :: train (2*a) (A (tail n x))) (zeros (4*a+3) (A (T (tail n x)))) := by
  have p : twice (O :: A (tail n x)) (zeros 3 (A (T (tail n x)))) :=
    .two (first _) (first _).inc.inc.inc
  rw [show 4*a+3 = 3+4*a by omega, zeros_add]
  exact weaveN a _ _ p

theorem runPairs (a n x) :
    twice (H (train (2*a) (A (tail n x)))) (block (a+1) a (A (tail n (T x)))) := by
  cases a with
  | zero => exact base n x
  | succ a =>
    have g := advanceN 0 0 (a+1) (A (tail n (T x)))
    rw [Nat.zero_add] at g
    have p : Power clear (2*(a+1)+2) (H (T (tail n x)))
        (block (a+1) (a+1) (A (tail n (T x)))) :=
      (promote (atTail n x)).swap g
    have h := p.inner
    rw [show 2*(2*(a+1)+1) = 4*a+3+3 by omega, zeros_add] at h
    exact promote (afterPair (mid a n x) h)

end Decidability.M4N2.Gliders.M6
