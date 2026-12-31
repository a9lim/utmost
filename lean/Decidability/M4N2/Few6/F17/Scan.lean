/-!
# The word recursion of #17

Start B on the right word w with a 0 immediately to its left.
A scan returning left of that 0 has one of four phases, named
by the state on return. We omit 10101, 01, 101 or 0101 from the
right word in A, B, C or D respectively.

A leading 0 extends the scan by a single 1 on the left. A leading
11 pushes two zeros there. Crossing the zeros from B or C can
launch a second scan, on the returned word prefixed by a 1.
-/

namespace Decidability.M4N2.Few6.F17

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev one (w : Word) := I :: w
abbrev two (w : Word) := I :: I :: w
abbrev block (x : Word) := O :: I :: O :: I :: x

inductive Phase where
  | a | b | c | d
  deriving DecidableEq

open Phase

def up (q : Phase) := if q = b then b else d
def grow (q : Phase) (x : Word) := if q = c then x else one x
def cross (q : Phase) := if q = a then c else b

def Nest (q : Phase) : Prop := q = b ∨ q = c
instance (q) : Decidable (Nest q) := inferInstanceAs (Decidable (_ ∨ _))

def nested (q r : Phase) : Phase :=
  if q = b then up r else if r = b then c else a

/-- Only returning scans have a derivation. Totality will also allow
halting or reaching the checked closed set. -/
inductive Scan : Word → Phase → Word → Prop where
  | last : Scan [I] c []
  | turn : Scan (I :: O :: v) c v
  | zero : Scan w q x → q ≠ a → Scan (O :: w) (up q) (grow q x)
  | flat : Scan w q x → ¬ Nest q → Scan (two w) (cross q) (block x)
  | pair : Scan w q x → Nest q → Scan (one x) r y → r ≠ a →
      Scan (two w) (nested q r) (one (grow r y))

variable {q r : Phase} {w x y : Word}

/-- Parity of the initial run of ones. -/
def odd : Word → Bool
  | [] => false
  | i :: v => if i = I then !odd v else false

theorem Scan.parity (s : Scan w q x) : odd w = decide (q = a ∨ q = c) := by
  induction s with
  | last | turn => rfl
  | @zero _ q _ _ ne _ => cases q <;> first | contradiction | rfl
  | @flat _ q _ _ h ih =>
    simp only [odd, if_true, Bool.not_not, ih]
    cases q <;> first | rfl | exact absurd (by decide) h
  | @pair _ q _ r _ _ h _ ne ih _ =>
    simp only [odd, if_true, Bool.not_not, ih]
    rcases h with rfl | rfl <;> cases r <;> rfl

theorem Scan.b_even (s : Scan w q x) (hb : q = b) (hi : ∃ t, w = one t) :
    odd x = false := by
  induction s with
  | last | turn => contradiction
  | zero =>
    obtain ⟨_, e⟩ := hi
    exact absurd (List.cons.inj e).1 (by decide)
  | flat => rfl
  | @pair _ q _ r _ _ h _ ne _ ih =>
    rcases h with rfl | rfl <;> cases r <;> try contradiction
    simp only [grow, reduceCtorEq, if_false, one, odd, if_true, Bool.not_not]
    exact ih rfl ⟨_, rfl⟩

end Decidability.M4N2.Few6.F17
