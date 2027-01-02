import Decidability.M4N2.Gliders.T19M7.Programs.TriTimer

/-!
# Two unary headers for the bounded M7 computation

Take the finite T19 return P on the original input with headers for
j and j+1. No restarts are made in either test.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

/-- Index j measures the budget of restarts. Index 0 is the program itself. -/
def prefixAt : Nat → Word
 | 0 => []
 | 1 => [I,I]
 | 2 => [I,O,O,I]
 | 3 => [I,O,I,I,I]
 | j+4 => I :: I :: prefixAt (j+2)

theorem longer (j) : (prefixAt (j+2)).length=j+4 := by
  match j with
  | 0 | 1 => rfl
  | j+2 =>
    change (I::I::prefixAt (j+2)).length = _
    rw [List.length_cons,List.length_cons,longer j]

theorem form (j) :
    prefixAt (2*j+2)=put I (2*j+1) [O,O,I] ∧
    prefixAt (2*j+3)=put I (2*j+1) [O,I,I,I] := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [Nat.mul_succ]
    change I::I::prefixAt (2*j+2)= I::I::put I (2*j+1) [O,O,I] ∧
      I::I::prefixAt (2*j+3)=I::I::put I (2*j+1) [O,I,I,I]
    rw [ih.1,ih.2]; exact ⟨rfl,rfl⟩

def input (j : Nat) (w : Word) := M (prefixAt j ++ w)

theorem small (w) : input 1 w=4*M w := by
  simp only [input,prefixAt,List.cons_append,List.nil_append,Double.Seven.start,mi]
  omega

theorem fourfold (w) : M (I::I::w)=4*M w := small w

theorem tail2 (w) : input 2 w=4*(4*M w+3) := by
  change M (I::O::O::I::w)=_
  simp only [Double.Seven.start,mi,mo]
  omega

theorem tail3 (w) : input 3 w=4*(8*M w+1) := by
  change M (I::O::I::I::I::w)=_
  simp only [Double.Seven.start,mi,mo]
  omega

theorem next_input (w j) : input (j+4) w=4*input (j+2) w :=
  fourfold _

theorem high (w j) : E (input (j+2) w) := by
  match j with
  | 0 =>
    rw [tail2,show 4*M w+3=2*(2*M w+1)+1 by omega]
    exact .four (.odd _)
  | 1 =>
    rw [tail3,show 8*M w+1=2*(4*M w)+1 by omega]
    exact .four (.odd _)
  | j+2 => rw [next_input]; exact .four (high w j)

theorem arithmetic (j w) : F (input (j+2) w)=2*response (j+2) (M w) := by
  match j with
  | 0 =>
    rw [tail2,show 4*M w+3=2*(2*M w+1)+1 by omega,Double.Seven.nested (.odd _),
      Double.Seven.odd,Double.Seven.odd]
    rfl
  | 1 =>
    rw [tail3,show 8*M w+1=2*(4*M w)+1 by omega,Double.Seven.nested (.odd _),
      Double.Seven.odd]
    rfl
  | j+2 =>
    rw [next_input,Double.Seven.nested (high w j),arithmetic j w]
    rfl

def bits (w : Word) : Nat :=
  match Space.probe w 0 with
  | some v => mask v
  | none => 0

theorem bits_eq (w) : bits w=F (M w) := by
  rw [bits]
  cases h : Space.probe w 0 with
  | some v => exact (returned h).1.symm
  | none => exact ((no_return _).mpr h).symm

def test : Nat → Word → Nat
 | 0,w => 2*bits w
 | 1,w => bits (prefixAt 1 ++ w)
 | j+2,w => bits (prefixAt (j+2) ++ w)/2

theorem test_eq (j w) : test j w=response j (M w) := by
  match j with
  | 0 => rw [test,bits_eq]; rfl
  | 1 => rw [test,bits_eq,←input,small]; rfl
  | j+2 => rw [test,bits_eq,←input,arithmetic]; omega

def signal (j : Nat) (w : Word) := test j w%2=1 ∨ test (j+1) w%2=1

theorem time_iff (j w) :
    signal j w ↔ ∃ i, i≤j ∧ nth (i+1) (M w)%2=1 := by
  rw [signal,test_eq,test_eq]
  exact red_iff _ _

theorem residual (h : ¬signal j w) : test j w=2*nth (j+1) (M w) := by
  rw [signal,test_eq,test_eq] at h
  rw [test_eq]
  exact (pair h).1

theorem physical (w) :
    Utmost.HaltsFrom Sister.M 0 (Sister.input w) ↔ ∃ j, signal j w := by
  simp only [signal,test_eq]
  exact (Double.Seven.physical _).trans (Timer.hit (by unfold Double.Seven.start; omega))

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
