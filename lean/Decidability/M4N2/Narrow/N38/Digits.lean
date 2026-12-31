import Decidability.M4N2.Narrow.N38.Clean

/-!
# The three-digit recursion for #38

A digit counts the ones before the next zero. One extra blank
makes every clean word encodable, including a final run of ones.
The digit rules both lift to and project from W.
-/

namespace Decidability.M4N2.Narrow.N38

open Decidability.M4N2.Triples Decidability.M4N2.BDScan Variant Mode

inductive Digit where
  | a | b | c
  deriving DecidableEq

open Digit

abbrev Digits := List Digit
abbrev A (v : Digits) := a :: a :: v
abbrev B (v : Digits) := c :: v
abbrev D (v : Digits) := a :: a :: b :: v

def enc : Digits → Word
  | [] => []
  | a :: x => O :: enc x
  | b :: x => I :: O :: enc x
  | c :: x => H (enc x)

def addBlock : Mode → Digits → Digits
  | go, x => x
  | high, x => B x
  | low, x => A x

theorem enc_add (t x) : enc (addBlock t x) = push t (enc x) := by cases t <;> rfl

inductive Raise : Digits → Digits → Prop where
  | first {x} : Raise (a :: x) (b :: x)
  | second {x} : Raise (b :: x) (c :: x)

theorem enc_raise {x y} (h : Raise x y) : enc y = I :: enc x := by cases h <;> rfl

inductive Read : Digits → Mode → Digits → Prop where
  | hit {x y} : Raise x y → Read (a :: y) go (D x)
  | one {x y t z} : Raise x y → Read x t z → Read y (tag t) (addBlock t z)
  | wait {x y} : Read x go y → Read (A x) high y
  | emit {x y} : Read x high y → Read (A x) go (D y)
  | call {x y t z} : Read x low y → Read y t z → Read (A x) (tag t) (addBlock t z)

theorem liftRead {x t y} (h : Read x t y) : W (enc x) t (enc y) := by
  induction h with
  | hit p =>
    rw [enc,enc_raise p]
    exact .hit
  | one p _ ih =>
    rw [enc_raise p,enc_add]
    exact .one ih
  | wait _ ih => exact .wait ih
  | emit _ ih => exact .emit ih
  | call _ _ ih jh =>
    rw [enc_add]
    exact .call ih jh

theorem invZero {x w} (h : enc x = O :: w) : ∃ v, x = a :: v ∧ enc v = w := by
  match x with
  | [] => cases h
  | a :: v => exact ⟨_,rfl,(List.cons.inj h).2⟩
  | b :: _ | c :: _ => cases h

theorem invOne {x w} (h : enc x = I :: w) : ∃ v, Raise v x ∧ enc v = w := by
  match x with
  | [] | a :: _ => cases h
  | b :: _ => exact ⟨_,.first,(List.cons.inj h).2⟩
  | c :: _ => exact ⟨_,.second,(List.cons.inj h).2⟩

theorem invPair {x w} (h : enc x = P w) : ∃ v, x = A v ∧ enc v = w := by
  obtain ⟨_,rfl,g⟩ := invZero h
  obtain ⟨_,rfl,u⟩ := invZero g
  exact ⟨_,rfl,u⟩

theorem read_of {w t z} (h : W w t z) {x} (hx : enc x = w) :
    ∃ y, enc y = z ∧ Read x t y := by
  induction h generalizing x with
  | hit =>
    obtain ⟨_,rfl,g⟩ := invZero hx
    obtain ⟨v,p,rfl⟩ := invOne g
    exact ⟨D v,rfl,.hit p⟩
  | one _ ih =>
    obtain ⟨_,p,g⟩ := invOne hx
    obtain ⟨_,rfl,u⟩ := ih g
    exact ⟨_,enc_add _ _,.one p u⟩
  | wait _ ih =>
    obtain ⟨_,rfl,g⟩ := invPair hx
    obtain ⟨_,e,u⟩ := ih g
    exact ⟨_,e,.wait u⟩
  | emit _ ih =>
    obtain ⟨_,rfl,g⟩ := invPair hx
    obtain ⟨v,rfl,u⟩ := ih g
    exact ⟨D v,rfl,.emit u⟩
  | call _ _ ih jh =>
    obtain ⟨_,rfl,g⟩ := invPair hx
    obtain ⟨_,e,u⟩ := ih g
    obtain ⟨_,rfl,v⟩ := jh e
    exact ⟨_,enc_add _ _,.call u v⟩

theorem encode_clean (w) (h : bad w = 0) : ∃ x, enc x = w ++ [O] := by
  suffices ∀ n w, bad w = 0 → w.length < n → ∃ x, enc x = w ++ [O] from
    this _ w h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ g => False.elim (Nat.not_lt_zero _ g)
  | succ n ih =>
    intro w h hl
    match w with
    | [] => exact ⟨[a],rfl⟩
    | i :: w =>
      change w.length + 1 < n+1 at hl
      rcases bit i with rfl | rfl
      · obtain ⟨v,e⟩ := ih w h (by omega)
        exact ⟨a :: v,congrArg (O :: ·) e⟩
      match w with
      | [] => exact ⟨[b],rfl⟩
      | j :: w =>
        change w.length + 2 < n+1 at hl
        rcases bit j with rfl | rfl
        · obtain ⟨v,e⟩ := ih w h (by omega)
          exact ⟨b :: v,congrArg (I :: O :: ·) e⟩
        match w with
        | [] => exact ⟨[c],rfl⟩
        | k :: w =>
          change w.length + 3 < n+1 at hl
          rcases bit k with rfl | rfl
          · obtain ⟨v,e⟩ := ih w h (by omega)
            exact ⟨c :: v,congrArg H e⟩
          cases h


end Decidability.M4N2.Narrow.N38
