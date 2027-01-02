import Upstream.M7N3.Program

/-!
# Thirty-two bits carrying two independent answers

Every tile consists of twelve tokens, four of them short. Two offsets
read the first mark or its complement, two others the second. Sampling
a plain tile at 24 positions produces a plain tile followed by any tile.
-/

namespace Upstream.M7N3

open List Utmost.M7N3

structure Mark where
  first : Bool
  second : Bool
  deriving DecidableEq

def clear : Mark := ⟨false,false⟩
def both (b : Bool) : Mark := ⟨b,b⟩
def Mark.get (z : Mark) (p : Bool) := if p then z.second else z.first

private abbrev S := true
private abbrev T := false

def tile : Mark → Word
  | ⟨false,false⟩ => [T,S,S,T,S,S,T,T,T,T,T,T]
  | ⟨false,true⟩  => [T,S,S,T,T,T,T,T,S,S,T,T]
  | ⟨true,false⟩  => [T,T,T,S,S,T,S,S,T,T,T,T]
  | ⟨true,true⟩   => [T,T,T,S,S,T,T,T,S,S,T,T]

/-- Every unit has 64 physical bits and 24 tokens. -/
def unit (z : Mark) := tile clear ++ tile z

def ask (p t : Bool) : ℕ :=
  if p then (if t then 18 else 23) else (if t then 5 else 7)

theorem ask_lt (p t : Bool) : ask p t < 32 := by revert p t; decide

set_option maxRecDepth 4096 in
theorem answer (z : Mark) (p t : Bool) :
    phase (raw (unit z)) (32 + ask p t) = (t ^^ z.get p) := by
  rcases z with ⟨_ | _, _ | _⟩ <;> revert p t <;> decide

private def schedule (z : Mark) : List ℕ :=
  [0,1,2,3,4,6,7,9,10,13,14,16] ++
    match z with
    | ⟨false,false⟩ => [17,18,19,20,21,22,23,25,26,28,29,31]
    | ⟨false,true⟩  => [17,18,19,20,22,23,25,26,27,28,29,31]
    | ⟨true,false⟩  => [17,19,20,21,22,23,24,25,26,28,29,31]
    | ⟨true,true⟩   => [17,19,20,21,22,23,25,26,27,28,29,31]

def tap (z : Mark) (i : ℕ) := (schedule z)[i]?.getD 0

theorem tap_lt (z : Mark) {i : ℕ} (h : i < 24) : tap z i < 32 := by
  suffices ∀ j : Fin 24, tap z j.val < 32 from this ⟨i,h⟩
  rcases z with ⟨_ | _, _ | _⟩ <;> decide

theorem tap_mono (z : Mark) {i j : ℕ} (h : i < j) (hj : j < 24) :
    tap z i < tap z j := by
  have ha : ∀ k : Fin 23, tap z k.val < tap z (k.val+1) := by
    rcases z with ⟨_ | _, _ | _⟩ <;> decide
  induction j with
  | zero => omega
  | succ j ih =>
    have hh := ha ⟨j,by omega⟩
    by_cases he : i = j
    · subst i; exact hh
    · exact lt_trans (ih (by omega) (by omega)) hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem print_unit (z : Mark) {i : ℕ} (hi : i < 24) (k : ℕ) (hk : k < 2) :
    phase (raw (unit clear)) (32*k + tap z i) = phase (unit z) (i+1) := by
  suffices ∀ j : Fin 24, phase (raw (tile clear)) (tap z j.val) =
      phase (unit z) (j.val+1) by
    rw [← this ⟨i,hi⟩]
    have h := tap_lt z hi
    have hl : (raw (tile clear)).length = 32 := rfl
    unfold unit
    rw [raw_append]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.mul_zero,zero_add]
      exact
        phase_left (raw (tile clear)) (raw (tile clear)) (show tap z i ≤ _ by omega)
    · rw [mul_one, ← hl, phase_right, show parity (raw (tile clear)) = false from rfl,
        Bool.false_xor]
  rcases z with ⟨_ | _, _ | _⟩ <;> decide

end Upstream.M7N3
