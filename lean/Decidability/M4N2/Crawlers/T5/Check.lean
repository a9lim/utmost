import Decidability.M4N2.Crawlers.T5.Data

/-!
# Checking the T5 certificate

First and Inner check the strict decrease at a call. Base, Simple
and Nested propagate output colors and cost bounds. At a T return
the height drops after prepending the indicated bit to the output.
-/

namespace Decidability.M4N2.Crawlers.T5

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
  | f, i => (row i).bf
  | g, i => (row i).bg
  | t, i => (row i).bt
  | a, i => (row i).ba

def table : Mode → Tag → Color → Entries
  | f, b, i => (row i).fb
  | f, d, i => (row i).fd
  | g, z, i => (row i).gz
  | g, o, i => (row i).go
  | t, z, i => (row i).tz
  | t, o, i => (row i).to
  | a, b, i => (row i).ab
  | _, _, _ => []

abbrev Offer (m q i j u v) :=
  ∃ e ∈ table m q i, e.1 = j ∧ u + e.2 ≤ v

abbrev Base (v y m q i) :=
  Offer m q (pre v i) (pre y i) (add y i) (add v i + 32)

abbrev First (v m k i) := bonus k i < add v i + bonus m (pre v i)

abbrev Simple (v y m q k p i) :=
  ∀ e ∈ table k p i, Offer m q (pre v i) (pre y e.1) (add y e.1) (add v i + e.2)

abbrev Inner (v m k p h i) :=
  ∀ e ∈ table k p i, 32 + bonus h e.1 < add v i + bonus m (pre v i) + e.2

abbrev Nested (v y m q k p h r i) :=
  ∀ e ∈ table k p i, ∀ u ∈ table h r e.1,
    Offer m q (pre v i) (pre y u.1) (add y u.1 + 32) (add v i + e.2 + u.2)

abbrev Drop (p s i) := ∀ e ∈ table t p i, (row (next s e.1)).height < (row i).height

set_option maxHeartbeats 3000000
set_option Elab.async false

theorem last_check : Base [I] [] f b 0 := by decide +kernel
theorem ten_check : ∀ i, Base [I,O] [] f b i := by decide +kernel
theorem eleven_check : ∀ i, Base [I,I] [] f d i := by decide +kernel
theorem auxOne_check : ∀ i, Base [I] [O,O,O] a b i := by decide +kernel

theorem first01_check : ∀ i, First [O,I] f f i := by decide +kernel
theorem first00_check : ∀ i, First [O,O] f g i := by decide +kernel
theorem firstG0_check : ∀ i, First [O] g g i := by decide +kernel
theorem firstG1_check : ∀ i, First [I] g t i := by decide +kernel
theorem firstA_check : ∀ i, First [O] a a i := by decide +kernel
theorem firstT_check : ∀ i, First [] t f i := by decide +kernel

theorem pairB_check : ∀ i, Simple [O,I] [I,I] f b f b i := by decide +kernel
theorem pairD_check : ∀ i, Simple [O,I] [O,O] f d f d i := by decide +kernel
theorem zerosZ_check : ∀ i, Simple [O,O] [O] f b g z i := by decide +kernel
theorem zerosO_check : ∀ i, Simple [O,O] [I] f b g o i := by decide +kernel
theorem gOneZ_check : ∀ i, Simple [I] [] g z t z i := by decide +kernel
theorem gOneO_check : ∀ i, Simple [I] [] g o t o i := by decide +kernel
theorem tD_check : ∀ i, Simple [] [O,O] t z f d i := by decide +kernel
theorem auxZero_check : ∀ i, Simple [O] [I] a b a b i := by decide +kernel

theorem tB_lt : ∀ i, Inner [] t f b a i := by decide +kernel
theorem gZero_lt : ∀ i, Inner [O] g g o t i := by decide +kernel
theorem tB_check : ∀ i, Nested [] [] t o f b a b i := by decide +kernel
theorem gAfterZ_check : ∀ i, Nested [O] [O] g o g o t z i := by decide +kernel
theorem gAfterO_check : ∀ i, Nested [O] [I] g o g o t o i := by decide +kernel

theorem dropZ_check : ∀ i, Drop z O i := by decide +kernel
theorem dropO_check : ∀ i, Drop o I i := by decide +kernel

end Decidability.M4N2.Crawlers.T5
