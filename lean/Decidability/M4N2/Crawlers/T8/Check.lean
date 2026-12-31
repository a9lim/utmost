import Decidability.M4N2.Crawlers.T8.Tape

/-!
# Weighted automaton and return table for T8

Read the left word from the far end, starting at color 0.
The color stores the next three bits with the nearest bit
least significant, using blanks beyond the word. Each row gives
the two weights followed by the allowed (output color, credit)
pairs for each return. The output cost can exceed the input
cost by at most 3 minus the credit.
-/

namespace Decidability.M4N2.Crawlers.T8

abbrev Color := Fin 8
abbrev Entries := List (Color × Nat)

structure Row where
  wz : Nat
  wi : Nat
  fb : Entries
  fc : Entries
  fd : Entries
  jb : Entries
  jc : Entries
  jd : Entries
  pb : Entries

def row (i : Color) : Row :=
  match i.val with
  | 0 => ⟨2, 1, [], [], [], [], [(3, 4), (7, 5)], [(3, 6), (7, 7)], [(2, 0)]⟩
  | 1 => ⟨2, 2, [], [(3, 5), (7, 6)], [(2, 7), (3, 7), (6, 7), (7, 8)], [], [], [], []⟩
  | 2 => ⟨1, 1, [(0, 6), (1, 7), (2, 7), (3, 7), (4, 8), (5, 6), (6, 7), (7, 6)], [], [], [], [(2, 5), (6, 5)], [], [(6, 1)]⟩
  | 3 => ⟨2, 1, [(2, 5), (6, 5)], [], [], [(6, 3)], [], [(2, 5), (6, 5)], [(2, 1)]⟩
  | 4 => ⟨2, 1, [], [], [], [], [], [(2, 6), (3, 6), (6, 6)], [(2, 2)]⟩
  | 5 => ⟨1, 1, [], [(2, 6), (3, 6), (6, 6)], [], [(2, 4), (6, 4)], [], [], [(2, 0)]⟩
  | 6 => ⟨1, 1, [(2, 5), (6, 5)], [], [], [], [(2, 5), (3, 5), (6, 5)], [], [(6, 1)]⟩
  | _ => ⟨1, 2, [(2, 6), (6, 4)], [], [(2, 6), (6, 6)], [(2, 4), (6, 4)], [], [], [(2, 0)]⟩

def next (s : Fin 2) (i : Color) : Color := ⟨(2 * i.val + s.val) % 8, by omega⟩

def weight (s : Fin 2) (j : Color) : Nat :=
  if s = O then (row j).wz else (row j).wi

def pre : Word → Color → Color
  | [], j => j
  | s :: w, j => next s (pre w j)

def add : Word → Color → Nat
  | [], _ => 0
  | s :: w, j => add w j + weight s (pre w j)

open Mode Tag

def table : Mode → Tag → Color → Entries
  | f, b, i => (row i).fb
  | f, c, i => (row i).fc
  | f, d, i => (row i).fd
  | j, b, i => (row i).jb
  | j, c, i => (row i).jc
  | j, d, i => (row i).jd
  | p, b, i => (row i).pb
  | _, _, _ => []

abbrev Offer (m q i j u v) :=
  ∃ e ∈ table m q i, e.1 = j ∧ u + e.2 ≤ v

abbrev Base (v y m q i) :=
  Offer m q (pre v i) (pre y i) (add y i) (add v i + 3)

abbrev Simple (v y m q k p i) :=
  ∀ e ∈ table k p i, Offer m q (pre v i) (pre y e.1) (add y e.1) (add v i + e.2)

abbrev Inner (v k p i) :=
  ∀ e ∈ table k p i, 3 < add v i + e.2

abbrev Nested (v y m q k p h r i) :=
  ∀ e ∈ table k p i, ∀ u ∈ table h r e.1,
    Offer m q (pre v i) (pre y u.1) (add y u.1 + 3) (add v i + e.2 + u.2)

set_option Elab.async false

theorem lastF_check : Base [O,I] [] f b 0 := by decide +kernel
theorem baseF_check : ∀ i, Base [O,I,O] [] f b i := by decide +kernel
theorem lastP_check : Base [] [O,I] p b 0 := by decide +kernel
theorem baseP_check : ∀ i, Base [O] [O,I] p b i := by decide +kernel

theorem f1B_check : ∀ i, Simple [I] [] f b j b i := by decide +kernel
theorem f1C_check : ∀ i, Simple [I] [] f c j c i := by decide +kernel
theorem f1D_check : ∀ i, Simple [I] [] f d j d i := by decide +kernel
theorem j0B_check : ∀ i, Simple [O] [] j c j b i := by decide +kernel
theorem j0C_check : ∀ i, Simple [O] [] j d j c i := by decide +kernel
theorem j0D_check : ∀ i, Simple [O] [I,I] j c j d i := by decide +kernel
theorem j1B_check : ∀ i, Simple [I] [O,I] j b f b i := by decide +kernel
theorem j1D_check : ∀ i, Simple [I] [O,I,I,I] j b f d i := by decide +kernel
theorem f011B_check : ∀ i, Simple [O,I,I] [O,I,I] f b f b i := by decide +kernel
theorem f011C_check : ∀ i, Simple [O,I,I] [O,I,O,I] f b f c i := by decide +kernel
theorem p1B_check : ∀ i, Simple [I] [O,I,O,I,I] p b f b i := by decide +kernel
theorem p1C_check : ∀ i, Simple [I] [O,I,O,I,O,I] p b f c i := by decide +kernel
theorem j1C_lt : ∀ i, Inner [I] f c i := by decide +kernel
theorem j1C_check : ∀ i, Nested [I] [] j d f c p b i := by decide +kernel
theorem f011D_lt : ∀ i, Inner [O,I,I] f d i := by decide +kernel
theorem f011D_check : ∀ i, Nested [O,I,I] [O,I,I,I] f b f d p b i := by decide +kernel
theorem p1D_lt : ∀ i, Inner [I] f d i := by decide +kernel
theorem p1D_check : ∀ i, Nested [I] [O,I,O,I,I,I] p b f d p b i := by decide +kernel

end Decidability.M4N2.Crawlers.T8
