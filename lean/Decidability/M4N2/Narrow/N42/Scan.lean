/-!
# Right scans of #42

Start in B on 00w. Return on the cell to the left, omitting
zero, one, two or three leading zeros according to the state.
Only successful returns are recorded here.
-/

namespace Decidability.M4N2.Narrow.N42

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev Z (x : Word) := O :: x
abbrev T (x : Word) := Z (Z x)
abbrev P (x : Word) := I :: Z x
abbrev Q (x : Word) := T (T x)

theorem bit : ∀ i : Fin 2, i = O ∨ i = I := by decide

inductive Tag where
  | b | d | c | a
  deriving DecidableEq

open Tag

inductive Inc : Tag → Tag → Prop where
  | bd : Inc b d
  | dc : Inc d c
  | ca : Inc c a

def pad : Tag → Word → Word
  | b, x => x
  | d, x => Z x
  | c, x => T x
  | a, x => Z (T x)

inductive Scan : Word → Tag → Word → Prop where
  | hit : Scan (O :: I :: x) b (P (T x))
  | one : Scan x q y → Inc q r → Scan (I :: x) r y
  | pass : Scan x b y → Scan (T x) b (P y)
  | fill : Scan x c y → Scan (T x) b (Q y)
  | twice : Scan x d y → Scan y q z → Inc q r → Scan (T x) r z

theorem Scan.length_eq {x q y} (s : Scan x q y) : (pad q y).length = x.length + 2 := by
  induction s with
  | hit => rfl
  | pass _ ih | fill _ ih => simp [pad,P,T,Q,Z] at *; omega
  | one _ f _ | twice _ _ f _ _ =>
    cases f <;> simp [pad,T,Z] at * <;> omega

inductive Jump : Word → Word → Prop where
  | b : Scan x .b y → Jump y x
  | d : Scan x .d y → Jump y x
  | c : Scan x .c y → Jump (Z y) x

abbrev Terminates := ∀ x, Acc Jump x

end Decidability.M4N2.Narrow.N42
