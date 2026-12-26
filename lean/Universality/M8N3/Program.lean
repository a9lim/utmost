import Utmost.GrillTagSpaced
import Universality.M2N14.Register
import Universality.M3N8.Skip

/-!
# The program of the (8, 3) machine

The pure half of `Universality/M8N3.lean`: no Turing machine here.

The register is the one of `Universality/M2N14/Register.lean` (`enc`,
`enc_step`), laid on the tape mirrored, and its size is `M3N8.size`. This
file has the command string the register holds and the two facts about
words that the simulation uses.

- **The command string** of a program, `cmds`: a run `n` is `n` times
  `false`, each of which appends the pair `1 0` when the current cell is a
  `1`, and then one `true`, which moves on to the next cell. Its length is
  the `weight` of the program. This is the string of the `(3, 8)` machine
  rotated by one: there a run is the `true` and then the `false`s.
- **The grill**: `grill n` is a `0` and then `pairs n`, the `n` pairs `1 0`.
  The machine writes the pairs first and the `0` one run late.
-/

namespace Utmost

namespace M8N3

open List (replicate)
open M2N14 (rot iter_rot_succ length_iter_rot headD_iter_rot)
open M3N8 (size ne_nil_of_weight)

/-! ## The command string -/

/-- The commands of a run `n`: `n` times `false`, an append of the pair `1 0`
    each while the current cell is a `1`, and a `true`, the move to the next
    cell. -/
def blk (n : Nat) : List Bool := replicate n false ++ [true]

/-- The command string of a program. -/
def cmds : List Nat → List Bool
  | [] => []
  | n :: runs => blk n ++ cmds runs

theorem length_blk (n : Nat) : (blk n).length = n + 1 := by
  rw [blk, List.length_append, List.length_replicate, List.length_singleton]

theorem cmds_append (as bs : List Nat) : cmds (as ++ bs) = cmds as ++ cmds bs := by
  induction as with
  | nil => rfl
  | cons x as ih =>
    show blk x ++ cmds (as ++ bs) = blk x ++ cmds as ++ cmds bs
    rw [ih, List.append_assoc]

/-- A block read off the front of the string goes to its back. -/
theorem cmds_rot (n : Nat) (runs : List Nat) : cmds (rot (n :: runs)) = cmds runs ++ blk n := by
  show cmds (runs ++ [n]) = _
  rw [cmds_append]
  show cmds runs ++ (blk n ++ []) = _
  rw [List.append_nil]

theorem length_cmds : ∀ runs : List Nat, (cmds runs).length = GrillTag.weight runs
  | [] => rfl
  | n :: runs => by
    show (blk n ++ cmds runs).length = n + 1 + GrillTag.weight runs
    rw [List.length_append, length_blk, length_cmds runs]

theorem length_cmds_rot (runs : List Nat) : (cmds (rot runs)).length = (cmds runs).length := by
  cases runs with
  | nil => rfl
  | cons n runs =>
    rw [cmds_rot]
    show _ = (blk n ++ cmds runs).length
    rw [List.length_append, List.length_append]
    omega

theorem length_cmds_iter_rot (p : Nat) (runs : List Nat) :
    (cmds (iter rot p runs)).length = (cmds runs).length := by
  induction p with
  | zero => rfl
  | succ p ih => rw [iter_rot_succ, length_cmds_rot, ih]

/-- The program rotated to the pointer starts with the run the pointer is
    at. -/
theorem rot_split (runs : List Nat) (p : Nat) (h : runs ≠ []) :
    ∃ rs, iter rot p runs = GrillTag.runAt runs p :: rs := by
  have hh := headD_iter_rot runs p h
  cases hr : iter rot p runs with
  | nil =>
    have h0 := length_iter_rot p runs
    rw [hr] at h0
    exact absurd (List.eq_nil_of_length_eq_zero h0.symm) h
  | cons x rs =>
    rw [hr] at hh
    exact ⟨rs, by rw [← hh]; rfl⟩

/-- The string in the register at the pointer `p`: the block of the run the
    pointer is at, and the rest, which is a power of two long with it and
    comes first at the next pointer. -/
theorem string_split (runs : List Nat) (hw : GrillTag.weight runs = 2 ^ size runs) (p : Nat) :
    ∃ rs, cmds (iter rot p runs) = blk (GrillTag.runAt runs p) ++ cmds rs ∧
      (blk (GrillTag.runAt runs p) ++ cmds rs).length = 2 ^ size runs ∧
      cmds (iter rot (p + 1) runs) = cmds rs ++ blk (GrillTag.runAt runs p) := by
  obtain ⟨rs, hrs⟩ := rot_split runs p (ne_nil_of_weight runs hw)
  refine ⟨rs, by rw [hrs]; rfl, ?_, by rw [iter_rot_succ, hrs, cmds_rot]⟩
  have h := length_cmds_iter_rot p runs
  rw [hrs, length_cmds runs] at h
  rw [hw] at h
  exact h

/-! ## The grill -/

/-- `n` pairs `1 0`. -/
def pairs : Nat → List Bool
  | 0 => []
  | n + 1 => true :: false :: pairs n

/-- The grill is a `0` and then its pairs. -/
theorem grill_eq : ∀ n : Nat, grill n = false :: pairs n
  | 0 => rfl
  | n + 1 => by
    show false :: true :: grill n = false :: true :: false :: pairs n
    rw [grill_eq n]

/-- A word with one more cell has a first cell. -/
theorem append_singleton_eq_cons (w : List Bool) (b : Bool) : ∃ c u, w ++ [b] = c :: u := by
  cases w with
  | nil => exact ⟨b, [], rfl⟩
  | cons x w => exact ⟨x, w ++ [b], rfl⟩

end M8N3

end Utmost
