import Decidability.M4N2.Gliders.M7.Cut

/-!
# Four variable runs at the M7 frontier

Consider words 00 1^(2b+2) 0 1^(2i+1) 0 1^(2j+1) 0^(2m+1) 1 x.
The return on this whole family can be computed without looking
at x. Only the cases b = 0, b = 1 and b ≥ 2 need separate rules.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant

abbrev oddRun (i : Nat) (x : Word) := ones (2*i+1) (O :: x)
abbrev evenRun (b : Nat) (x : Word) := ones (2*b+2) (O :: x)
abbrev runs (b i j m : Nat) (x : Word) :=
  P (evenRun b (oddRun i (oddRun j (zeros (2*m) (I :: x)))))

def copies : Nat → Word → Word
  | 0, x => x
  | k+1, x => T (copies k x)

theorem promote_n {x y} (p : twice (T x) y) (n) :
    twice (T (ones n x)) (zeros n y) := by
  induction n with
  | zero => exact p
  | succ n ih => exact promote ih

abbrev middle (i t) := T (ones (2*i) (O :: t))

theorem start {b i t y} (h : Power turn (b+2) (middle i t) y) :
    R turn (P (evenRun b (oddRun i t))) (O :: y) := by
  have p := (first (ones (2*i) (O :: t))).shift (2*b+1)
  have e : zeros (2*b+1) (O :: H (ones (2*i) (O :: t))) =
      zeros (2*(b+1)) (I :: middle i t) := by
    rw [show 2*(b+1) = 1+(2*b+1) by omega, zeros_add 1 (2*b+1)]
    rfl
  rw [e] at p
  exact (Power.two p h.inner).resume

theorem at_two (i j m x) : twice (middle i (oddRun j (zeros (2*m) (I :: x))))
    (zeros (2*i+1) (B (oddRun j (oddRun m x)))) := by
  have r : inner (O :: zeros (2*m) (I :: x)) (O :: I :: oddRun m x) := .odd m x
  have h := promote_n (through j r) (2*i)
  rw [show 2*i+1 = 1+2*i by omega, zeros_add]
  exact h

theorem at_three (i j m x) : Power turn 3 (middle i (oddRun j (zeros (2*m) (I :: x))))
    (O :: evenRun i (A (oddRun j (oddRun m x)))) :=
  (at_two i j m x).last (.odd i _)

theorem copies_more (k x) :
    Power turn k (O :: H x) (O :: H (copies k x)) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact ih.last (first _)

theorem two (i j m x) :
    R turn (runs 0 i j m x) (zeros (2*i+2) (B (oddRun j (oddRun m x)))) :=
  start (b := 0) (at_two i j m x)

theorem four (i j m x) : R turn (runs 1 i j m x) (runs i 1 j 0 (ones (2*m) (O :: x))) :=
  start (b := 1) (at_three i j m x)

theorem many (k i j m x) : R turn (runs (k+2) i j m x)
    (P (H (copies k (oddRun i (A (oddRun j (oddRun m x))))))) := by
  have h := (at_three i j m x).last (first _)
  have p := h.swap (copies_more k _)
  exact start (b := k+2) p

end Decidability.M4N2.Gliders.M7
