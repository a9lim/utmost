import Universality.M12N2
import Upstream.Paired.Trace
import Upstream.M7N3.Tile

/-!
# A pair of independently readable marks on a binary tape

Each mark uses eight tokens. Offsets 32 and 39 read the mark and its
complement. The two positions and all the copying positions lie
strictly between tape ones.
-/

namespace Upstream.M12N2

open List Upstream.Paired

local instance : Utmost.Paired.Style := .twelve
open Upstream.M7N3 (Mark clear Word)

private abbrev S := true
private abbrev T := false

def half : Bool → Word
  | false => [T,T,S,T,S,S,T,S]
  | true  => [S,T,S,S,S,T,T,T]

def tile (z : Mark) := half z.first ++ half z.second
def unit (z : Mark) := tile clear ++ tile z

def ask (p t : Bool) : ℕ := (if p then 64 else 0) + (if t then 39 else 32)

theorem ask_lt (p t : Bool) : ask p t < 128 := by revert p t; decide

set_option maxRecDepth 8192 in
theorem answer (z : Mark) (p t : Bool) :
    read (raw (unit z)) (128 + ask p t) = some (t ^^ z.get p) := by
  rcases z with ⟨_ | _, _ | _⟩ <;> revert p t <;> decide

private def schedule (z : Mark) : List ℕ :=
  [11,20,21,22,23,27,28,29,30,36,37,38,39,43,44,45] ++
    match z with
    | ⟨false,false⟩ => [46,50,51,52,53,59,60,61,62,66,67,68,69,75,76,77]
    | ⟨false,true⟩  => [46,50,51,52,53,59,60,61,66,67,68,75,84,85,91,100]
    | ⟨true,false⟩  => [50,51,52,59,66,67,75,84,91,100,101,102,103,107,108,109]
    | ⟨true,true⟩   => [50,51,52,59,66,67,75,84,85,86,87,91,100,101,107,114]

def tap (z : Mark) (i : ℕ) := (schedule z)[i]?.getD 0

theorem tap_bounds (z : Mark) {i : ℕ} (h : i < 32) : 0 < tap z i ∧ tap z i < 128 := by
  suffices ∀ j : Fin 32, 0 < tap z j.val ∧ tap z j.val < 128 from this ⟨i,h⟩
  rcases z with ⟨_ | _, _ | _⟩ <;> decide

theorem tap_mono (z : Mark) {i j : ℕ} (h : i < j) (hj : j < 32) :
    tap z i < tap z j := by
  have ha : ∀ k : Fin 31, tap z k.val < tap z (k.val+1) := by
    rcases z with ⟨_ | _, _ | _⟩ <;> decide
  induction j with
  | zero => omega
  | succ j ih =>
    have hh := ha ⟨j,by omega⟩
    by_cases he : i = j
    · subst i; exact hh
    · exact lt_trans (ih (by omega) (by omega)) hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem print_unit (z : Mark) {i : ℕ} (hi : i < 32) (k : ℕ) (hk : k < 2) :
    read (raw (unit clear)) (128*k + tap z i) = some (signature (unit z) (i+1)) := by
  suffices ∀ j : Fin 32, read (raw (tile clear)) (tap z j.val) =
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

end Upstream.M12N2
