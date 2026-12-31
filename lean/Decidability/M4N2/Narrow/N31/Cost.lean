import Decidability.M4N2.Narrow.N31.Scan

/-!
# A twelve-state cost for #31

Prepending a bit changes the color and adds a weight. The final
color contributes a bonus at the frontier. The colors come from
tracking two alternating stretches modulo four, then merging
states. The credit tables certify the weight inequalities for
all scans, before the bonus. Each entry has six bits, with the
first output color in the low bits. Zero rules out a transition.
-/

namespace Decidability.M4N2.Narrow.N31

open Phase Out

abbrev Color := Fin 12

private def pick {α : Type} (a b c d e f g h i j k l : α) (x : Color) : α :=
  match x.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
  | 6 => g | 7 => h | 8 => i | 9 => j | 10 => k | _ => l

def c0 : Color → Color := pick 1 1 4 6 0 8 0 0 1 1 11 0
def c1 : Color → Color := pick 2 3 5 5 7 9 9 9 10 9 5 5
def w0 : Color → Nat := pick 7 9 0 0 3 0 5 0 2 0 0 10
def w1 : Color → Nat := pick 0 0 8 10 0 14 0 7 0 9 3 0
def bonus : Color → Nat := pick 2 4 8 10 0 11 0 4 9 6 3 0

def color : Word → Color
  | [] => 0
  | i :: w => if i = O then c0 (color w) else c1 (color w)

def cost : Word → Nat
  | [] => 0
  | i :: w => cost w + if i = O then w0 (color w) else w1 (color w)

def measure (w : Word) : Nat := cost w + bonus (color w)

private def row : Phase → Color → Nat
  | b => pick
      0x600000440000000 0x215805006c0a1a000 0x0 0x0
      0x616000 0x0 0x1b700680540594000 0x0
      0x440000000000000 0x0 0x0 0x0
  | c => pick
      0x50000e00f00d000553 0x48000c00d00b0004d1 0x11000000000600 0x84001b02801a000594
      0x0 0x0 0x0 0x18016000000
      0x0 0x6c001501601400071a 0x440 0x0
  | d => pick
      0x80061a59b01900085f 0x7955985196d771a7dd 0x616 0x54001b01c01a000594
      0x11000000000600000 0x11000000000 0x1ba00680840594000 0x440000018000000000
      0x0 0x6c0021016014000a1a 0x0 0x440000

def credit (q : Phase) (i j : Color) : Nat := (row q i >>> (6 * j.val)) &&& 63

def Bound (w : Word) : Out → Prop
  | stop => True
  | ret q x =>
    0 < credit q (color w) (color x) ∧
    cost x + credit q (color w) (color x) ≤ cost w + 16

theorem pair_check : ∀ i : Color,
    0 < credit d (c1 (c1 i)) (c0 (c1 (c0 i))) ∧
    w0 i + w1 (c0 i) + w0 (c1 (c0 i)) + credit d (c1 (c1 i)) (c0 (c1 (c0 i))) ≤
      w1 i + w1 (c1 i) + 16 := by decide +kernel

theorem ib_check : ∀ i j : Color, 0 < credit b (c0 i) j →
    0 < credit c (c1 (c0 i)) (c0 j) ∧
    w0 j + credit c (c1 (c0 i)) (c0 j) ≤ w1 (c0 i) + credit b (c0 i) j := by
  decide +kernel

theorem id_check : ∀ i j : Color, 0 < credit d (c0 i) j →
    0 < credit d (c1 (c0 i)) (c0 j) ∧
    w0 j + credit d (c1 (c0 i)) (c0 j) ≤ w1 (c0 i) + credit d (c0 i) j := by
  decide +kernel

theorem oc_check : ∀ i j : Color, 0 < credit c i j →
    0 < credit d (c0 i) (c1 j) ∧
    w1 j + credit d (c0 i) (c1 j) ≤ w0 i + credit c i j := by decide +kernel

theorem od_check : ∀ i j : Color, 0 < credit d i j →
    0 < credit b (c0 i) (c1 j) ∧
    w1 j + credit b (c0 i) (c1 j) ≤ w0 i + credit d i j := by decide +kernel

theorem again_check (q : Phase) : ∀ i j : Color, 0 < credit b i j →
    ∀ k : Color, 0 < credit q j k →
    0 < credit q (c0 i) k ∧
    credit q (c0 i) k + 16 ≤ w0 i + credit b i j + credit q j k := by
  cases q <;> decide +kernel

theorem pair_bonus : ∀ i : Color,
    w0 i + w1 (c0 i) + w0 (c1 (c0 i)) + bonus (c0 (c1 (c0 i))) <
      w1 i + bonus (c1 i) := by decide +kernel

theorem b_bonus : ∀ i j : Color, 0 < credit b (c0 i) j →
    w0 j + w0 (c0 j) + w1 (c0 (c0 j)) + w0 (c1 (c0 (c0 j))) +
      bonus (c0 (c1 (c0 (c0 j)))) + 16 < bonus (c0 i) + credit b (c0 i) j := by
  decide +kernel

theorem d_bonus : ∀ i j : Color, 0 < credit d (c0 i) j →
    w0 j + bonus (c0 j) + 16 < bonus (c0 i) + credit d (c0 i) j := by decide +kernel

end Decidability.M4N2.Narrow.N31
