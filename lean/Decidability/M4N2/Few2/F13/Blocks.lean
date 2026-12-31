import Decidability.M4N2.Few2.F13.Scan

/-!
# Scans that preserve the number of adjacent ones

A restart prefixes 1010 to a D result. A scan that reads a pair of
adjacent ones loses at least one pair. If it loses none, the part
it examines admits the block alphabet 0 and 10. Stop parsing at the
first 11. One virtual final blank lets 01 at the end use the same
base rule as 010 inside the word.
-/

namespace Decidability.M4N2.Few2.F13

open Exit

inductive Block where
  | zero | ten
  deriving DecidableEq

abbrev Blocks := List Block
abbrev Z (x : Blocks) := Block.zero :: x
abbrev P (x : Blocks) := Block.ten :: x

/-- All the return rules needed at constant pair count. -/
inductive Pure : Blocks → Exit → Blocks → Prop where
  | base : Pure (Z (P w)) b (Z w)
  | push : Pure w q x → Pure (Z (Z (P w))) q (P (P x))
  | once : Pure w b x → Pure (P w) d (Z x)
  | twiceB : Pure w d x → Pure (P x) b y → Pure (P w) d (P y)
  | twiceD : Pure w d x → Pure (P x) d y → Pure (P w) b (P (P y))

def first : Word → Nat
  | [] => 0
  | a :: _ => a.val

def pairs : Word → Nat
  | [] => 0
  | a :: w => a.val * first w + pairs w

def blocks : Word → Blocks
  | [] => Z []
  | [a] => if a = O then Z (Z []) else P []
  | a :: i :: w =>
    if a = O then Z (blocks (i :: w))
    else if i = O then P (blocks w)
    else []

variable {q : Exit} {w x : Word}

theorem pairs_z (w) : pairs (O :: w) = pairs w := by simp [pairs, O]
theorem pairs_p (w) : pairs (p w) = pairs w := by simp [pairs, first, O]
theorem pairs_I (w) : pairs (I :: w) = first w + pairs w := by simp [pairs, I]
theorem first_O (w) : first (O :: w) = 0 := rfl
theorem first_I (w) : first (I :: w) = 1 := rfl
theorem blocks_z (w) : blocks (z w) = Z (blocks w) := by cases w <;> rfl
theorem blocks_p (w) : blocks (p w) = P (blocks w) := rfl

theorem Scan.count (s : Scan w q x) : pairs x ≤ pairs w := by
  induction s <;>
    simp only [three, two, pairs_z, pairs_I, first_I, first_O] at * <;> omega

theorem Scan.pure (s : Scan w q x) (h : pairs x = pairs w) :
    Pure (blocks w) q (blocks x) := by
  induction s with
  | @base w =>
    rw [pairs_z, pairs_I] at h
    match w with
    | [] => exact .base
    | a :: w =>
      rcases bit a with rfl | rfl
      · rw [show blocks (O :: w) = Z (blocks w) from blocks_z w]
        exact .base
      · rw [first_I] at h
        exfalso
        omega
  | pair | triple =>
    simp only [three, two, pairs_z, pairs_I, first_I] at h
    exfalso
    omega
  | push s ih =>
    simp only [pairs_z, pairs_p] at h
    simp only [blocks_z, blocks_p]
    exact .push (ih h)
  | swapB s | swapD s =>
    have u := s.count
    simp only [pairs_z, pairs_I, first_I, first_O] at h
    exfalso
    omega
  | once s ih =>
    rw [pairs_z, pairs_p] at h
    rw [blocks_p, blocks_z]
    exact .once (ih h)
  | twiceB s t ih ig =>
    have u := s.count
    have v := t.count
    simp only [pairs_p] at h v
    rw [blocks_p, blocks_p]
    exact .twiceB (ih (by omega)) (ig (by rw [pairs_p]; omega))
  | twiceD s t ih ig =>
    have u := s.count
    have v := t.count
    simp only [pairs_p] at h v
    rw [blocks_p, blocks_p, blocks_p]
    exact .twiceD (ih (by omega)) (ig (by rw [pairs_p]; omega))

end Decidability.M4N2.Few2.F13
