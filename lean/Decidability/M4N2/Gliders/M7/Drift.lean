import Decidability.M4N2.CDScan.Power

/-!
# The one-parameter drift of M7

For every odd j > 0 the word 00 1111 0 111 0 1^j 01 at the
frontier reproduces itself with an extra 0 after it. There is
no condition on the suffix. In particular every member of the
family, including all its continuations, runs forever.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

abbrev inner := J turn
abbrev twice := Power turn 2
abbrev A (x) := I :: I :: I :: O :: x
abbrev B (x) := I :: A x
abbrev tail (j : Nat) (x : Word) := ones (2*j+1) (O :: I :: x)
abbrev key (j x) := P (B (A (tail j x)))

theorem first (x) : inner (O :: I :: x) (O :: H x) := .odd 0 _

theorem third (x) : inner (O :: O :: O :: I :: x) (O :: B x) := .odd 1 _

theorem promote {x y} (p : twice (T x) y) : twice (T (I :: x)) (O :: y) :=
  .two (first x).inc p.inner

theorem through (j) {v w} (r : inner (O :: v) (O :: I :: w)) :
    twice (T (O :: ones (2*j+1) (O :: v))) (O :: B (ones (2*j+1) (O :: w))) := by
  have p := r.shift (2*j)
  have e : zeros (2*j) (O :: I :: w) = zeros (2*j+1) (I :: w) := by
    rw [show 2*j+1 = 1+2*j by omega, zeros_add]
    rfl
  rw [e] at p
  have h : twice (ones (2*j) (O :: v))
      (O :: ones (2*j+2) (O :: w)) :=
    .two p (.odd j _)
  exact .two h.inner.inc (third _)

theorem block (j x) :
    twice (T (O :: tail j x)) (O :: B (tail j (O :: x))) :=
  through j (first x)

theorem returns (j x) : R turn (key j x) (key j (O :: x)) := by
  have f := promote (promote (block j x))
  have p : Power turn 3 (T (I :: I :: O :: tail j x)) (O :: B (A (tail j (O :: x)))) :=
    f.last (third _)
  exact (Power.two ((first _).inc.inc.inc) p.inner).resume

theorem drift (j x) : Reaches (machine turn) (wall (key j x)) (wall (key j (O :: x))) :=
  (returns j x).sound (by decide)

theorem forever (j x) : ¬ Halts (machine turn) (wall (key j x)) := by
  refine perpetual (key j) (O :: ·) (drift j) ?_ x
  intro s e
  have le := ((r_iff (by decide : turn ≠ plain)).mp (returns j s)).size
  rw [e] at le
  omega

end Decidability.M4N2.Gliders.M7
