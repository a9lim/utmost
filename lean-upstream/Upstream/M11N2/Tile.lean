import Universality.M11N2
import Upstream.Paired.Trace
import Upstream.M7N3.Tile

/-!
# A pair of independently readable marks on a binary tape

Each 24-token tile carries two marks. Read them at offsets 53 and
107, or their complements at 59 and 113. Both the reading and the
copying positions lie strictly between tape ones.
-/

namespace Upstream.M11N2

open List Upstream.Paired

local instance : Utmost.Paired.Style := .eleven
open Upstream.M7N3 (Mark clear Word)

private abbrev S := true
private abbrev T := false

def tile : Mark → Word
  | ⟨false,false⟩ => [S,T,T,T,S,T,T,S,T,T,T,S,T,T,S,T,T,T,S,T,T,S,S,T]
  | ⟨false,true⟩  => [S,T,T,T,S,T,T,S,T,T,T,S,T,T,S,S,T,S,S,T,T,T,T,T]
  | ⟨true,false⟩  => [S,T,T,S,S,T,S,T,T,S,T,T,T,T,T,T,T,T,S,T,T,S,S,T]
  | ⟨true,true⟩   => [S,T,T,S,S,T,S,T,T,S,T,T,T,T,T,S,T,S,S,T,T,T,T,T]

def unit (z : Mark) := tile clear ++ tile z

def ask (p t : Bool) : ℕ := (if p then 54 else 0) + (if t then 59 else 53)

theorem ask_lt (p t : Bool) : ask p t < 128 := by revert p t; decide

set_option maxRecDepth 16384 in
theorem answer (z : Mark) (p t : Bool) :
    read (raw (unit z)) (128 + ask p t) = some (t ^^ z.get p) := by
  rcases z with ⟨_ | _, _ | _⟩ <;> revert p t <;> decide

private def schedule (z : Mark) : List ℕ :=
  [2,3,6,12,13,14,18,19,20,24,28,29,30,34,35,36,40,44,45,46,50,51,56,57] ++
    match z with
    | ⟨false,false⟩ => [58,59,62,66,67,68,72,73,74,78,82,83,84,88,89,90,94,100,101,110,116,117,120,121]
    | ⟨false,true⟩  => [58,59,62,66,67,68,72,73,74,78,82,83,84,88,89,94,95,96,100,101,104,110,116,120]
    | ⟨true,false⟩  => [58,59,62,63,66,67,68,69,72,73,74,78,82,88,94,100,104,110,111,112,116,117,120,121]
    | ⟨true,true⟩   => [58,59,62,63,66,67,68,69,72,73,74,78,82,88,94,95,96,97,100,101,104,110,116,120]

def tap (z : Mark) (i : ℕ) := (schedule z)[i]?.getD 0

theorem tap_bounds (z : Mark) {i : ℕ} (h : i < 48) : 0 < tap z i ∧ tap z i < 128 := by
  suffices ∀ j : Fin 48, 0 < tap z j.val ∧ tap z j.val < 128 from this ⟨i,h⟩
  rcases z with ⟨_ | _, _ | _⟩ <;> decide

theorem tap_mono (z : Mark) {i j : ℕ} (h : i < j) (hj : j < 48) :
    tap z i < tap z j := by
  have ha : ∀ k : Fin 47, tap z k.val < tap z (k.val+1) := by
    rcases z with ⟨_ | _, _ | _⟩ <;> decide
  induction j with
  | zero => omega
  | succ j ih =>
    have hh := ha ⟨j,by omega⟩
    by_cases he : i = j
    · subst i; exact hh
    · exact lt_trans (ih (by omega) (by omega)) hh

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem print_unit (z : Mark) {i : ℕ} (hi : i < 48) (k : ℕ) (hk : k < 2) :
    read (raw (unit clear)) (128*k + tap z i) = some (signature (unit z) (i+1)) := by
  suffices ∀ j : Fin 48, read (raw (tile clear)) (tap z j.val) =
      some (signature (unit z) (j.val+1)) by
    have hh := this ⟨i,hi⟩
    have h := tap_bounds z hi
    have hl : (raw (tile clear)).length = 128 := rfl
    rw [unit,raw_append]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.mul_zero,zero_add,read_left _ _ (by omega)]
      exact hh
    · rw [mul_one, ← hl, read_right _ _ h.1, hh,Option.map_some,
        show Utmost.M7N3.parity (raw (tile clear)) = false from rfl, Bool.false_xor]
  rcases z with ⟨_ | _, _ | _⟩ <;> decide

end Upstream.M11N2
