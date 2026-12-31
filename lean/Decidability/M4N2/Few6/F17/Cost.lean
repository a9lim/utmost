import Decidability.M4N2.Few6.F17.Scan

/-!
# A nine-state cost for #17

Read the right word from the far end. Zeros cost one. A one costs
zero, one or two according to the automaton state of the suffix.
For each input state, return phase and output state, the table below
certifies a lower bound on the decrease. Zero means that the triple
is excluded. Only the finite inequalities are needed to check the
table, independently of the search that found it.
-/

namespace Decidability.M4N2.Few6.F17

open Phase

abbrev Color := Fin 9

private def pick {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) (i : Color) : α :=
  match i.val with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
  | 5 => x5 | 6 => x6 | 7 => x7 | _ => x8

def z : Color → Color := pick 0 6 7 8 0 8 0 0 0
def u : Color → Color := pick 1 2 2 2 2 2 3 4 5
def weight : Color → Nat := pick 1 1 1 2 2 1 0 0 1

def color : Word → Color
  | [] => 0
  | i :: w => if i = O then z (color w) else u (color w)

def cost : Word → Nat
  | [] => 0
  | i :: w => cost w + if i = O then 1 else weight (color w)

def credit (q : Phase) (i : Color) : Color → Nat :=
  match q, i.val with
  | a, 2 => pick 0 2 2 3 3 2 0 0 0
  | b, 0 => pick 0 0 1 0 0 0 0 0 0
  | b, 2 => pick 1 0 1 0 0 0 1 0 1
  | b, 7 => pick 0 1 1 2 0 1 0 0 0
  | c, 1 => pick 1 0 0 0 2 0 2 2 2
  | c, 2 => pick 1 0 1 0 0 0 0 0 0
  | c, 3 => pick 0 1 0 0 0 0 0 0 0
  | c, 4 => pick 0 0 1 0 0 0 0 0 0
  | c, 5 => pick 0 0 0 2 0 2 0 0 0
  | d, 0 | d, 2 => pick 0 2 2 3 3 2 0 0 0
  | d, 6 => pick 2 0 0 0 3 0 3 3 3
  | d, 7 => pick 2 0 2 0 0 0 0 0 0
  | d, 8 => pick 0 2 0 3 0 2 0 0 0
  | _, _ => fun _ => 0

def inc (q : Phase) (j : Color) := if q = c then j else u j
def charge (q : Phase) (j : Color) := if q = c then 0 else weight j
def pairCost (i : Color) := weight i + weight (u i)
def blockCost (i : Color) := weight i + 1 + weight (z (u i)) + 1

theorem turn_check : ∀ i : Color,
    0 < credit c (u (z i)) i ∧ credit c (u (z i)) i ≤ 1 + weight (z i) := by
  decide +kernel

theorem zero_check (q : Phase) : ∀ i j : Color, q ≠ a → 0 < credit q i j →
    0 < credit (up q) (z i) (inc q j) ∧
    charge q j + credit (up q) (z i) (inc q j) ≤ credit q i j + 1 := by
  cases q <;> decide +kernel

theorem flat_check (q : Phase) : ∀ i j : Color, ¬ Nest q → 0 < credit q i j →
    0 < credit (cross q) (u (u i)) (z (u (z (u j)))) ∧
    blockCost j + credit (cross q) (u (u i)) (z (u (z (u j)))) ≤
      credit q i j + pairCost i := by
  cases q <;> decide +kernel

theorem pair_check (q r : Phase) : ∀ i j k : Color,
    Nest q → r ≠ a → 0 < credit q i j → 0 < credit r (u j) k →
    0 < credit (nested q r) (u (u i)) (u (inc r k)) ∧
    weight j + charge r k + weight (inc r k) +
      credit (nested q r) (u (u i)) (u (inc r k)) ≤
      credit q i j + credit r (u j) k + pairCost i := by
  cases q <;> cases r <;> decide +kernel

theorem shorter : ∀ i : Color, 0 < pairCost i := by decide +kernel

theorem nested_check (q : Phase) : ∀ i j : Color, Nest q → 0 < credit q i j →
    weight j < credit q i j + pairCost i := by
  cases q <;> decide +kernel


theorem color_grow (q x) : color (grow q x) = inc q (color x) := by cases q <;> rfl
theorem cost_grow (q x) : cost (grow q x) = cost x + charge q (color x) := by cases q <;> rfl
theorem color_one (x) : color (one x) = u (color x) := rfl
theorem cost_one (x) : cost (one x) = cost x + weight (color x) := rfl
theorem cost_zero (x) : cost (O :: x) = cost x + 1 := rfl

theorem cost_two (x) : cost (two x) = cost x + pairCost (color x) :=
  Nat.add_assoc _ _ _

theorem cost_block (x) : cost (block x) = cost x + blockCost (color x) := by
  change cost x + weight (color x) + 1 + weight (z (u (color x))) + 1 = _
  simp only [blockCost, Nat.add_assoc]

variable {q : Phase} {w x : Word}

theorem Scan.bound (s : Scan w q x) :
    0 < credit q (color w) (color x) ∧
    cost x + credit q (color w) (color x) ≤ cost w := by
  induction s with
  | last => decide +kernel
  | @turn v =>
    obtain ⟨pos, le⟩ := turn_check (color v)
    refine ⟨pos, ?_⟩
    change cost v + credit c (u (z (color v))) (color v) ≤ cost v + 1 + weight (z (color v))
    omega
  | @zero w q x _ h ih =>
    obtain ⟨pos, le⟩ := zero_check q (color w) (color x) h ih.1
    rw [color_grow, cost_grow, cost_zero]
    refine ⟨pos, ?_⟩
    change _ + credit (up q) (z (color w)) (inc q (color x)) ≤ _
    omega
  | @flat w q x _ h ih =>
    obtain ⟨pos, le⟩ := flat_check q (color w) (color x) h ih.1
    rw [cost_two, cost_block]
    refine ⟨pos, ?_⟩
    change _ + credit (cross q) (u (u (color w))) (z (u (z (u (color x))))) ≤ _
    omega
  | @pair w q x r y _ h _ ne ih ig =>
    rw [color_one] at ig
    obtain ⟨pos, le⟩ := pair_check q r (color w) (color x) (color y) h ne ih.1 ig.1
    rw [cost_two, cost_one, cost_grow, color_one (grow r y), color_grow]
    rw [cost_one] at ig
    refine ⟨pos, ?_⟩
    change _ + credit (nested q r) (u (u (color w))) (u (inc r (color y))) ≤ _
    omega

theorem first_lt (w) : cost w < cost (two w) := by
  rw [cost_two]
  exact Nat.lt_add_of_pos_right (shorter _)

theorem Scan.second_lt (s : Scan w q x) (h : Nest q) : cost (one x) < cost (two w) := by
  obtain ⟨pos, le⟩ := s.bound
  have lt := nested_check q (color w) (color x) h pos
  rw [cost_one, cost_two]
  omega

end Decidability.M4N2.Few6.F17
