import Decidability.M4N2.Gliders.M6.Restricted

/-!
# An arbitrary odd run at the end of an even train

The drift calculation extends from three ones to any odd number
at least three. The excess moves into the leading zeros after
two returns. The new train length is independent of that excess.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

abbrev line (r b n : Nat) (x : Word) := train r (B b (tail n x))
abbrev long (a r b n : Nat) (x : Word) := start a 0 (line r b n x)

theorem promote_n (k : Nat) {x y} (p : twice (H x) y) :
    twice (H (ones k x)) (zeros k y) := by
  induction k with
  | zero => exact p
  | succ k ih => exact promote ih

theorem beforeLine (b n : Nat) (x : Word) :
    twice (H (D b (tail n x))) (block b 0 (A (tail n (T x)))) :=
  promote_n (2*b+1) (atTail n x)

theorem alongLine (s b n : Nat) (x : Word) :
    twice (O :: line (2*s) b n x) (zeros (4*s+3) (A (D b (tail n x)))) := by
  have p : twice (O :: B b (tail n x)) (zeros 3 (A (D b (tail n x)))) :=
    .two (first _) (first _).inc.inc.inc
  rw [show 4*s+3 = 3+4*s by omega, zeros_add]
  exact weaveN s _ _ p

theorem completeLine (s b n : Nat) (x : Word) :
    twice (H (line (2*s) b n x)) (block (b+s+1) s (A (tail n (T x)))) := by
  cases s with
  | zero => exact promote (promote (beforeLine b n x))
  | succ s =>
    have g := advanceN b 0 (s+1) (A (tail n (T x)))
    rw [Nat.zero_add] at g
    have p := ((beforeLine b n x).swap g).inner
    rw [show 2*(2*(s+1)+1) = 4*s+3+3 by omega, zeros_add] at p
    exact promote (afterPair (alongLine s b n x) p)

theorem arrive (r s b n : Nat) (x : Word) :
    Power clear (2*r+2) (H (line (2*s) b n x))
      (block (b+(s+r)+1) (s+r) (A (tail n (T x)))) := by
  rw [show b+(s+r)+1 = b+s+1+r by omega]
  exact (completeLine s b n x).swap (advanceN _ _ r _)

theorem evenEndReturn (r s b n : Nat) (x : Word) :
    R clear (long (2*r) (2*s) b n x)
      (block (b+(s+r)+1) (s+r) (A (tail n (T x)))) :=
  (arrive r s b n x).resume

theorem oddEndReturn (r s b n : Nat) (x : Word) :
    R clear (long (2*r+1) (2*s) b n x)
      (B (b+(s+r)+1) (I :: line (s+r) 0 n (T x))) :=
  ((arrive r s b n x).last (.odd (b+(s+r)+1) _)).resume

end Decidability.M4N2.Gliders.M6
