import Decidability.M4N2.Narrow.N36.Scan

/-!
# A six-state weight for #36

Read from the far end of the word. For a return in phase q from a
word of color i to a word of color j the table entry is positive
and the change in cost is at most 5 minus the entry. Two C returns
followed by prepending 101 decrease the cost with the final bonus.
-/

namespace Decidability.M4N2.Narrow.N36

open Phase Out

abbrev Color := Fin 6

private def pick {α : Type} (a b c d e f : α) (i : Color) : α :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

def c0 : Color → Color := pick 0 0 3 0 0 0
def c1 : Color → Color := pick 1 2 4 5 4 2
def w0 : Color → Nat := pick 0 5 0 0 0 0
def w1 : Color → Nat := pick 1 1 1 1 1 2
def bonus : Color → Nat := pick 8 0 3 3 0 0

def color : Word → Color
  | [] => 0
  | i :: w => if i = O then c0 (color w) else c1 (color w)

def cost : Word → Nat
  | [] => 0
  | i :: w => cost w + if i = O then w0 (color w) else w1 (color w)

def measure (w : Word) : Nat := cost w + bonus (color w)

def credit : Phase → Color → Color → Nat
  | c => pick
    (pick 5 10 0 5 5 5)
    (pick 0 0 0 0 0 9)
    (pick 0 0 0 5 0 10)
    (pick 0 0 5 0 0 0)
    (pick 0 0 0 9 0 14)
    (pick 0 0 0 0 0 8)
  | d => pick
    (pick 0 0 0 0 0 0)
    (pick 0 5 0 0 0 6)
    (pick 0 9 0 0 0 10)
    (pick 0 0 0 0 0 0)
    (pick 0 10 0 0 0 11)
    (pick 0 0 0 0 0 11)
  | a => pick
    (pick 0 0 0 0 0 0)
    (pick 6 11 1 1 6 3)
    (pick 0 0 0 0 0 13)
    (pick 0 0 0 0 0 0)
    (pick 0 0 6 0 0 8)
    (pick 0 0 0 6 0 11)

def Bound (w : Word) : Out → Prop
  | stop => True
  | ret q x =>
    0 < credit q (color w) (color x) ∧
    cost x + credit q (color w) (color x) ≤ cost w + 5

theorem zero_check : ∀ i, 0 < credit c (c0 i) i ∧
    credit c (c0 i) i ≤ w0 i + 5 := by decide +kernel

theorem back_check : ∀ i j, 0 < credit d i j →
    0 < credit c (c1 i) (c0 (c1 j)) ∧
    w1 j + w0 (c1 j) + credit c (c1 i) (c0 (c1 j)) ≤ w1 i + credit d i j := by
  decide +kernel

theorem cc_check : ∀ i j, 0 < credit c i j → ∀ k, 0 < credit c j k →
    0 < credit a (c1 i) k ∧
    credit a (c1 i) k + 5 ≤ w1 i + credit c i j + credit c j k := by decide +kernel

theorem cd_check : ∀ i j, 0 < credit c i j → ∀ k, 0 < credit d j k →
    0 < credit c (c1 i) (c1 (c0 (c1 k))) ∧
    w1 k + w0 (c1 k) + w1 (c0 (c1 k)) + credit c (c1 i) (c1 (c0 (c1 k))) + 5 ≤
      w1 i + credit c i j + credit d j k := by decide +kernel

theorem ca_check : ∀ i j, 0 < credit c i j → ∀ k, 0 < credit a j k →
    0 < credit d (c1 i) (c1 (c0 (c1 k))) ∧
    w1 k + w0 (c1 k) + w1 (c0 (c1 k)) + credit d (c1 i) (c1 (c0 (c1 k))) + 5 ≤
      w1 i + credit c i j + credit a j k := by decide +kernel

theorem c_check : ∀ i j, 0 < credit c i j → 5 ≤ credit c i j := by decide +kernel

theorem drop_check : ∀ i j, 0 < credit c i j → ∀ k, 0 < credit c j k →
    w1 k + w0 (c1 k) + w1 (c0 (c1 k)) + bonus (c1 (c0 (c1 k))) + 10 <
      credit c i j + credit c j k + bonus i := by decide +kernel

end Decidability.M4N2.Narrow.N36
