import Decidability.M4N2.Narrow.N31.Tape

/-!
# A twelve-state cost for #31

Prepending a bit changes the color and adds a weight. The final
color contributes a bonus at the frontier. The colors come from
tracking two alternating stretches modulo four, then merging
states. The credit tables bound the cost of a scan's answer by the
cost of its word, before the bonus; `Scan.lean` checks them on the
rules, and the bonus gives the descent at the frontier. Each entry has six bits, with the first output color in the
low bits. Zero rules out a return. Phases 0, 1, 2 are returns in
B, C, D.
-/

namespace Decidability.M4N2.Narrow.N31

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

private def row (q : Fin 3) : Color → Nat :=
  match q.val with
  | 0 => pick
      0x600000440000000 0x215805006c0a1a000 0x0 0x0
      0x616000 0x0 0x1b700680540594000 0x0
      0x440000000000000 0x0 0x0 0x0
  | 1 => pick
      0x50000e00f00d000553 0x48000c00d00b0004d1 0x11000000000600 0x84001b02801a000594
      0x0 0x0 0x0 0x18016000000
      0x0 0x6c001501601400071a 0x440 0x0
  | _ => pick
      0x80061a59b01900085f 0x7955985196d771a7dd 0x616 0x54001b01c01a000594
      0x11000000000600000 0x11000000000 0x1ba00680840594000 0x440000018000000000
      0x0 0x6c0021016014000a1a 0x0 0x440000

def credit (q : Fin 3) (i j : Color) : Nat := (row q i >>> (6 * j.val)) &&& 63

theorem pair_bonus : ∀ i : Color,
    w0 i + w1 (c0 i) + w0 (c1 (c0 i)) + bonus (c0 (c1 (c0 i))) <
      w1 i + bonus (c1 i) := by decide +kernel

/-- A C return from a scan of `1 0 w` leaves `1 0 1 0 x` at the frontier, and `0 1 0 x`
    measures less than `0 w`. -/
theorem c_bonus : ∀ i j : Color, 0 < credit 1 (c1 (c0 i)) j →
    w1 (c0 i) + w0 j + w1 (c0 j) + w0 (c1 (c0 j)) + bonus (c0 (c1 (c0 j))) + 16 <
      bonus (c0 i) + credit 1 (c1 (c0 i)) j := by decide +kernel

/-- A D return from a scan of `1 w` leaves `1 x` at the frontier, and `x` measures less than
    `w`. -/
theorem d_bonus : ∀ i j : Color, 0 < credit 2 (c1 i) j →
    w1 i + bonus j + 16 < bonus i + credit 2 (c1 i) j := by decide +kernel

end Decidability.M4N2.Narrow.N31
