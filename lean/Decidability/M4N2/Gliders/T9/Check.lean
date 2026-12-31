import Decidability.M4N2.Gliders.T9.Data

/-!
# Finite checks for the T9 scans

Every recursive rule starts with one C call. A nested rule also
starts G on the returned word, unless already in the cycle. Check
both strict inequalities at the call sites, and the change in cost
of the completed return. The credits themselves need no sign test
because the support is stored separately as lists of entries.
-/

namespace Decidability.M4N2.Gliders.T9

open Mode Tag

def next (s : Fin 2) (j : Color) : Color :=
  if s = O then (row j).z else (row j).i

def weight (s : Fin 2) (j : Color) : Nat :=
  if s = O then (row j).wz else (row j).wi

def pre : Word → Color → Color
  | [], j => j
  | s :: w, j => next s (pre w j)

def add : Word → Color → Nat
  | [], _ => 0
  | s :: w, j => add w j + weight s (pre w j)

def bonus : Mode → Color → Nat
  | c, i => (row i).bc
  | g, i => (row i).bg

def table : Tag → Color → Entries
  | a, i => (row i).a
  | b, i => (row i).b
  | r, i => (row i).r

abbrev Offer (q i j m n) :=
  ∃ e ∈ table q i, e.1 = j ∧ m + e.2 ≤ n

abbrev Base (v z q i) :=
  Offer q (pre v i) (pre z i) (add z i) (add v i + 1024)

abbrev Simple (v z p q i) :=
  ∀ e ∈ table p i, Offer q (pre v i) (pre z e.1) (add z e.1) (add v i + e.2)

abbrev First (v m i) := bonus c i < add v i + bonus m (pre v i)

abbrev Nested (v z m p q i) :=
  ∀ e ∈ table p i, e.1 ≠ cut →
    1024 + bonus g e.1 < add v i + bonus m (pre v i) + e.2 ∧
    ∀ d ∈ table r e.1,
      Offer q (pre v i) (pre z d.1) (add z d.1 + 1024) (add v i + e.2 + d.2)

set_option maxHeartbeats 3000000
set_option Elab.async false

theorem stamp_check : ∀ i s, stamp (next s i) = none ∨
    stamp (next s i) = (stamp i).map (s :: ·) := by decide +kernel

theorem blank_check : Base [] [I] a 0 := by decide +kernel
theorem single_check : Base [I] [I] b 0 := by decide +kernel
theorem emptyG_check : Base [] [O,I,O,I,O,O,I] r 0 := by decide +kernel
theorem zero_check : ∀ i, Base [O] [I] a i := by decide +kernel

theorem first10_check : ∀ i, First [I,O] c i := by decide +kernel
theorem first11_check : ∀ i, First [I,I] c i := by decide +kernel
theorem firstG0_check : ∀ i, First [O] g i := by decide +kernel
theorem firstG1_check : ∀ i, First [I] g i := by decide +kernel

theorem tenA_check : ∀ i, Simple [I,O] [] a b i := by decide +kernel
theorem elevenA_check : ∀ i, Simple [I,I] [O,O] a a i := by decide +kernel
theorem elevenB_check : ∀ i, Simple [I,I] [O,I,O,I] b a i := by decide +kernel
theorem gOneA_check : ∀ i, Simple [I] [I,O,I,O,O] a r i := by decide +kernel
theorem gOneB_check : ∀ i, Simple [I] [I,O,I,O,I,O,I] b r i := by decide +kernel

theorem tenB_check : ∀ i, Nested [I,O] [] c b a i := by decide +kernel
theorem gZeroA_check : ∀ i, pre [O] i ≠ cut → Nested [O] [O] g a r i := by decide +kernel
theorem gZeroB_check : ∀ i, pre [O] i ≠ cut → Nested [O] [I,O,I] g b r i := by decide +kernel

end Decidability.M4N2.Gliders.T9
