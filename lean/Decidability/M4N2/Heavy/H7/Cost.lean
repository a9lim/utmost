import Decidability.M4N2.Heavy.H7.Rules

/-!
# A 23-state cost for #7

Prepending a letter changes the color of a word and adds a nonnegative
weight. Each pair of colors and each phase has a credit, packed here
in five-bit fields with the first output color in the low bits. Zero
excludes the combination. For a positive credit c the output costs
at most 15 - c more than the input. For both C phases, c exceeds 15.

The finite checks below certify all the inequalities used in the proof.
-/

namespace Decidability.M4N2.Heavy.H7

open Letter Phase

abbrev Color := Fin 23

private def pick {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : α) (i : Color) : α :=
  match i.val with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
  | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9
  | 10 => x10 | 11 => x11 | 12 => x12 | 13 => x13 | 14 => x14
  | 15 => x15 | 16 => x16 | 17 => x17 | 18 => x18 | 19 => x19
  | 20 => x20 | 21 => x21 | _ => x22

def cX : Color → Color := pick 1 3 6 9 11 1 14 11 17 19 11 3 6 17 9 11 11 3 6 19 11 11 11
def cY : Color → Color := pick 2 4 7 10 7 12 15 16 18 10 20 15 7 18 10 21 22 4 7 10 16 16 22
def cZ : Color → Color := pick 0 5 8 5 8 13 5 8 13 5 8 5 8 0 5 8 8 5 8 5 8 8 8
def wX : Color → Nat := pick 2 2 2 3 1 7 1 0 7 1 1 5 1 2 2 0 1 3 2 1 0 0 1
def wY : Color → Nat := pick 2 1 3 2 3 6 4 1 6 2 3 7 4 1 1 2 2 2 3 2 1 1 2
def wZ : Color → Nat := pick 4 1 1 0 1 9 3 0 10 0 1 4 2 6 1 0 3 0 3 2 2 2 1

def color : Word → Color
  | [] => 0
  | X :: w => cX (color w)
  | Y :: w => cY (color w)
  | Z :: w => cZ (color w)

def cost : Word → Nat
  | [] => 0
  | X :: w => cost w + wX (color w)
  | Y :: w => cost w + wY (color w)
  | Z :: w => cost w + wZ (color w)

private def row : Phase → Color → Nat
  | b => pick
      0x3400000000000000000 0x1ef0000000000000008000003c00 0 0x44000000e000000000004400 0
      0x4200002409001000000002000 0xe00000 0 0x3800000000000e00200000000 0 0
      0x50000034000000000000 0 0x6000003000000000000000000 0x380000000000000000003800 0 0
      0x3c000000f00000000007000000000 0 0x3e100000f00000000000000000000 0 0 0
  | cy => pick
      0 0 0 0x8c40004412002200480004400 0 0 0 0 0 0x5694000159000004c009001104400 0 0 0 0 0 0 0 0
      0 0x46520441100012000000000004400 0 0 0
  | cz => pick
      0 0 0x500000000000000000004c11 0 0 0 0 0x22000000000000000088240 0 0
      0x4a730001488000048008800000000 0 0x9000004c000001300000 0 0 0x28000017002c000012
      0x900000440000000 0 0x4a730501400013000009800000000 0 0x9800000000002200000000000
      0x5000000000000098000 0x900000000000000
  | v => pick
      0x200000000000000000000000 0x7000000000000000 0x2800000000000a00000000000
      0x2800001806000000000000000 0 0x80000001000000000000000 0x7000000000000000
      0x2000000000000800000000000 0x40000000000000000000400 0x2800000000000000000000000
      0x1800000000000000000000000 0x6000000000000000 0x2000000000000000000000000
      0x180000000000000000000000 0x7000000000000000 0x800000000000 0xa00000000000
      0x6000000000000000 0x2800000000000000000000000 0x2800000006000000000000000
      0x2000000000000c00000000000 0x3000000000000800000000000 0xa00000000000

def credit (q : Phase) (i j : Color) : Nat := (row q i >>> (5 * j.val)) &&& 31

def Bound (q : Phase) (w z : Word) : Prop :=
  0 < credit q (color w) (color z) ∧
  cost z + credit q (color w) (color z) ≤ cost w + 15

theorem xy_check : ∀ i : Color,
    0 < credit b (cX (cY i)) (cY (cX i)) ∧
    wY (cX i) + wX i + credit b (cX (cY i)) (cY (cX i)) ≤
      wX (cY i) + wY i + 15 := by decide +kernel

theorem xz_check : ∀ i : Color,
    0 < credit b (cX (cZ i)) (cY (cY i)) ∧
    wY (cY i) + wY i + credit b (cX (cZ i)) (cY (cY i)) ≤
      wX (cZ i) + wZ i + 15 := by decide +kernel

theorem yy_check : ∀ i : Color,
    0 < credit cz (cY (cY i)) (cX i) ∧
    wX i + credit cz (cY (cY i)) (cX i) ≤
      wY (cY i) + wY i + 15 := by decide +kernel

theorem yz_check : ∀ i : Color,
    0 < credit cz (cY (cZ i)) (cY i) ∧
    wY i + credit cz (cY (cZ i)) (cY i) ≤
      wY (cZ i) + wZ i + 15 := by decide +kernel

theorem xxb_check : ∀ i j : Color, 0 < credit b i j →
    0 < credit cy (cX (cX i)) j ∧
    0 + credit cy (cX (cX i)) j ≤
      wX (cX i) + wX i + credit b i j := by decide +kernel

theorem xxy_check : ∀ i j : Color, 0 < credit cy i j →
    0 < credit b (cX (cX i)) (cY (cY j)) ∧
    wY (cY j) + wY j + credit b (cX (cX i)) (cY (cY j)) ≤
      wX (cX i) + wX i + credit cy i j := by decide +kernel

theorem xxz_check : ∀ i j : Color, 0 < credit cz i j →
    0 < credit b (cX (cX i)) (cY (cZ j)) ∧
    wY (cZ j) + wZ j + credit b (cX (cX i)) (cY (cZ j)) ≤
      wX (cX i) + wX i + credit cz i j := by decide +kernel

theorem yxy_check : ∀ i j : Color, 0 < credit cy i j →
    0 < credit cz (cY (cX i)) (cY j) ∧
    wY j + credit cz (cY (cX i)) (cY j) ≤
      wY (cX i) + wX i + credit cy i j := by decide +kernel

theorem yxz_check : ∀ i j : Color, 0 < credit cz i j →
    0 < credit cz (cY (cX i)) (cZ j) ∧
    wZ j + credit cz (cY (cX i)) (cZ j) ≤
      wY (cX i) + wX i + credit cz i j := by decide +kernel

theorem zx_check : ∀ i j : Color, 0 < credit v i j →
    0 < credit b (cZ (cX i)) j ∧
    0 + credit b (cZ (cX i)) j ≤
      wZ (cX i) + wX i + credit v i j := by decide +kernel

theorem zy_check : ∀ i j : Color, 0 < credit v i j →
    0 < credit b (cZ (cY i)) (cX j) ∧
    wX j + credit b (cZ (cY i)) (cX j) ≤
      wZ (cY i) + wY i + credit v i j := by decide +kernel

theorem zz_check : ∀ i j : Color, 0 < credit v i j →
    0 < credit b (cZ (cZ i)) (cX (cX j)) ∧
    wX (cX j) + wX j + credit b (cZ (cZ i)) (cX (cX j)) ≤
      wZ (cZ i) + wZ i + credit v i j := by decide +kernel

theorem vb_check : ∀ i j : Color, 0 < credit b i j →
    ∀ k : Color, 0 < credit cz (cY j) k →
    0 < credit v i (cY (cZ k)) ∧
    wY j + wY (cZ k) + wZ k + credit v i (cY (cZ k)) + 15 ≤
      credit b i j + credit cz (cY j) k := by decide +kernel

theorem vy_check : ∀ i j : Color, 0 < credit cy i j →
    ∀ k : Color, 0 < credit v j k →
    0 < credit v i (cX (cX k)) ∧
    0 + wX (cX k) + wX k + credit v i (cX (cX k)) + 15 ≤
      credit cy i j + credit v j k := by decide +kernel

theorem vz_check : ∀ i j : Color, 0 < credit cz i j →
    ∀ k : Color, 0 < credit v j k →
    0 < credit v i (cX (cX (cX k))) ∧
    0 + wX (cX (cX k)) + wX (cX k) + wX k + credit v i (cX (cX (cX k))) + 15 ≤
      credit cz i j + credit v j k := by decide +kernel

theorem xx_cost : ∀ i : Color, 0 < wX (cX i) + wX i := by decide +kernel

theorem yx_cost : ∀ i : Color, 0 < wY (cX i) + wX i := by decide +kernel

theorem zx_cost : ∀ i : Color, 0 < wZ (cX i) + wX i := by decide +kernel

theorem zy_cost : ∀ i : Color, 0 < wZ (cY i) + wY i := by decide +kernel

theorem zz_cost : ∀ i : Color, 0 < wZ (cZ i) + wZ i := by decide +kernel

theorem cy_credit : ∀ i j : Color, 0 < credit cy i j →
    15 < credit cy i j := by decide +kernel

theorem cz_credit : ∀ i j : Color, 0 < credit cz i j →
    15 < credit cz i j := by decide +kernel

end Decidability.M4N2.Heavy.H7
