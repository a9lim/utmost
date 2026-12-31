import Decidability.M4N2.Gliders.T2.Rules

/-!
# A nine-state weight for T2

Read from the far end of the left word. A row gives the two
transitions, their weights, a final bonus and a list of possible
returns for each of the four modes. An entry (j,c) bounds the
increase in weight by 8 − c when returning in color j. K composes
F and M. Its total weight including the bonus strictly decreases
except in color 7, which forces the glider.
-/

namespace Decidability.M4N2.Gliders.T2

open Mode

abbrev Color := Fin 9
abbrev Entries := List (Color × Nat)

structure Row where
  z : Color
  i : Color
  wz : Nat
  wi : Nat
  bonus : Nat
  rm : Entries
  rp : Entries
  rf : Entries
  rz : Entries

def row : Color → Row
  | 0 => ⟨0, 1, 8, 4, 6,
      [], [(5,2), (8,2)], [(5,6), (8,6)], [(2,2), (4,2)]⟩
  | 1 => ⟨0, 2, 0, 4, 7,
      [(1,8), (5,4), (8,10)], [(5,4), (8,10)], [(2,4)], [(2,4), (4,10)]⟩
  | 2 => ⟨3, 4, 0, 2, 5,
      [(0,12), (7,8)], [(2,8)], [(4,6)], [(3,8)]⟩
  | 3 => ⟨0, 5, 0, 0, 4,
      [], [(1,8)], [(5,8), (8,14)], [(5,8)]⟩
  | 4 => ⟨6, 4, 0, 8, 11,
      [(3,10), (6,16)], [(4,8)], [(4,0)], [(6,8)]⟩
  | 5 => ⟨7, 2, 0, 0, 3,
      [(1,12), (5,8), (8,14)], [(5,8), (8,14)], [(2,8)], [(2,8), (4,14)]⟩
  | 6 => ⟨0, 8, 0, 0, 10,
      [], [(1,8)], [(1,6)], [(8,8)]⟩
  | 7 => ⟨0, 1, 4, 0, 2,
      [], [(5,6), (8,6)], [(5,4)], [(2,6), (4,6)]⟩
  | 8 => ⟨7, 2, 0, 6, 9,
      [(2,10), (4,16)], [(1,6)], [(2,2)], [(1,10), (5,18), (8,24)]⟩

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

def table : Mode → Color → Entries
  | m, i => (row i).rm
  | p, i => (row i).rp
  | f, i => (row i).rf
  | z, i => (row i).rz

abbrev Offer (a i j u v) :=
  ∃ e ∈ table a i, e.1 = j ∧ u + e.2 ≤ v

abbrev Base (v y a i) :=
  Offer a (pre v i) (pre y i) (add y i) (add v i + 8)

abbrev Simple (v y a k i) :=
  ∀ e ∈ table k i, Offer a (pre v i) (pre y e.1) (add y e.1) (add v i + e.2)

abbrev Nested (v y a i) :=
  ∀ e ∈ table p i, ∀ u ∈ table m e.1,
    Offer a (pre v i) (pre y u.1) (add y u.1 + 8) (add v i + e.2 + u.2)

abbrev Drop (i : Color) :=
  i ≠ 7 → ∀ e ∈ table f i, ∀ u ∈ table m e.1,
    16 + (row u.1).bonus < (row i).bonus + e.2 + u.2

theorem m11_check : ∀ i, Base [I,I] [O,I] m i := by decide +kernel
theorem m101_check : ∀ i, Simple [I,O,I] [] m p i := by decide +kernel
theorem p0_check : ∀ i, Simple [O] [I,O,I] p z i := by decide +kernel
theorem p1_check : ∀ i, Simple [I] [] p f i := by decide +kernel
theorem f1_check : ∀ i, Simple [I] [I] f f i := by decide +kernel
theorem f01_check : ∀ i, Nested [O,I] [I,O,I] f i := by decide +kernel
theorem z0_check : ∀ i, Simple [O] [I] z z i := by decide +kernel
theorem z11_check : ∀ i, Base [I,I] [O,I,I] z i := by decide +kernel
theorem z101_check : ∀ i, Nested [I,O,I] [I] z i := by decide +kernel
theorem drop_check : ∀ i, Drop i := by decide +kernel

def color (w) := pre w 0
def cost (w) := add w 0
def measure (w) := cost w + (row (color w)).bonus

theorem color_append (v w) : color (v ++ w) = pre v (color w) := by
  induction v with
  | nil => rfl
  | cons i v ih => exact congrArg (next i) ih

theorem cost_append (v w) : cost (v ++ w) = cost w + add v (color w) := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    change cost (v ++ w) + weight i (color (v ++ w)) = _
    rw [ih, color_append, add, Nat.add_assoc]

def Bound (a w x) := Offer a (color w) (color x) (cost x) (cost w + 8)

variable {v y w x u : Word} {a k : Mode}

theorem base_bound (e : Base v y a (color w)) : Bound a (v ++ w) (y ++ w) := by
  unfold Bound
  rw [color_append, color_append, cost_append, cost_append]
  obtain ⟨_, he, hj, hm⟩ := e
  exact ⟨_, he, hj, by omega⟩

theorem Bound.direct (e : Bound k w x) (s : Simple v y a k (color w)) :
    Bound a (v ++ w) (y ++ x) := by
  unfold Bound
  rw [color_append, color_append, cost_append, cost_append]
  obtain ⟨d, he, hj, hm⟩ := e
  have b := s d he
  rw [hj] at b
  obtain ⟨_, hd, dk, dm⟩ := b
  exact ⟨_, hd, dk, by omega⟩

theorem Bound.nest (e : Bound p w x) (s : Nested v y a (color w))
    (d : Bound m x u) : Bound a (v ++ w) (y ++ u) := by
  unfold Bound
  rw [color_append, color_append, cost_append, cost_append]
  obtain ⟨j, he, hj, hm⟩ := e
  obtain ⟨l, hd, dk, dm⟩ := d
  have b := s j he
  rw [hj] at b
  have c := b l hd
  rw [dk] at c
  obtain ⟨_, hf, fk, fm⟩ := c
  exact ⟨_, hf, fk, by omega⟩

theorem Eval.bound (h : Eval a w x) : Bound a w x := by
  induction h with
  | m11 => exact base_bound (m11_check _)
  | m101 _ ih => exact ih.direct (m101_check _)
  | p0 _ ih => exact ih.direct (p0_check _)
  | p1 _ ih => exact ih.direct (p1_check _)
  | f1 _ ih => exact ih.direct (f1_check _)
  | f01 _ _ ih jh => exact ih.nest (f01_check _) jh
  | z0 _ ih => exact ih.direct (z0_check _)
  | z11 => exact base_bound (z11_check _)
  | z101 _ _ ih jh => exact ih.nest (z101_check _) jh

theorem K.drop (h : K w y) (g : color w ≠ 7) : measure y < measure w := by
  obtain ⟨x, b, d⟩ := h
  obtain ⟨j, he, hj, hm⟩ := b.bound
  obtain ⟨l, hd, dk, dm⟩ := d.bound
  have p := drop_check _ g j he
  rw [hj] at p
  have q := p l hd
  rw [dk] at q
  unfold measure
  omega

abbrev Prev (s : Fin 2) (a b : List Color) :=
  (0 : Color) ∉ a ∧ ∀ i j, next i j ∈ a → i = s ∧ j ∈ b

theorem peel {s a b} (r : Prev s a b) (h : color w ∈ a) :
    ∃ t, w = s :: t ∧ color t ∈ b := by
  cases w with
  | nil => exact False.elim (r.1 h)
  | cons i w =>
    obtain ⟨rfl,p⟩ := r.2 i (color w) h
    exact ⟨_,rfl,p⟩

theorem seven (h : color w = 7) : ∃ t, w = G t := by
  have e : color w ∈ [7] := List.mem_singleton.mpr h
  obtain ⟨a,rfl,ha⟩ := peel (by decide +kernel : Prev O [7] [5,8]) e
  obtain ⟨b,rfl,hb⟩ := peel (by decide +kernel : Prev I [5,8] [3,6]) ha
  obtain ⟨c,rfl,hc⟩ := peel (by decide +kernel : Prev O [3,6] [2,4]) hb
  obtain ⟨d,rfl,hd⟩ := peel (by decide +kernel : Prev I [2,4] [1,2,4,5,8]) hc
  obtain ⟨t,rfl,_⟩ := peel (by decide +kernel :
    Prev I [1,2,4,5,8] [0,1,2,3,4,5,6,7,8]) hd
  exact ⟨_,rfl⟩

end Decidability.M4N2.Gliders.T2
