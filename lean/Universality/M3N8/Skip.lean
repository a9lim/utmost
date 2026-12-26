import Utmost.GrillTagSpaced
import Universality.M2N14.Register

/-!
# The program and the word of the (3, 8) machine

The pure half of `Universality/M3N8.lean`: no Turing machine here.

The register is the one of `Universality/M2N14/Register.lean` (`enc`,
`enc_step`): a row of bits under prefix XOR whose last bit is the command.
This file has the rest of what the machine's tape is made from.

- **The command string** of a program, `cmds`: a run `n` is a `true`, which
  dequeues, and `n` times `false`, which appends a `true` each while the gate
  is open. Its length is the `weight` of the program, and `size` is the
  exponent when that is a power of two.
- **The word** the machine keeps, `mu`: a Grill Tag word with the `false`
  after each `true` dropped. On spaced words `mu` splits over `++`, and the
  grill `0 (1 0)^m` becomes `0 1^m`.
-/

namespace Utmost

namespace M3N8

open List (replicate)
open M2N14 (rot lgUp lgAux le_two_pow_lgUp iter_rot_succ)

/-! ## The command string -/

/-- The commands of a run `n`: a `true`, the dequeue, and `n` times `false`,
    an append each while the gate is open. -/
def blk (n : Nat) : List Bool := true :: replicate n false

/-- The command string of a program. It starts on the dequeue of the first
    cell. -/
def cmds : List Nat → List Bool
  | [] => []
  | n :: runs => blk n ++ cmds runs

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
    show (true :: (replicate n false ++ cmds runs)).length = n + 1 + GrillTag.weight runs
    rw [List.length_cons, List.length_append, List.length_replicate, length_cmds runs]
    omega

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

/-- The string of a program with a run in it starts with a dequeue. -/
theorem cmds_eq_cons : ∀ runs : List Nat, runs ≠ [] → ∃ s, cmds runs = true :: s
  | [], h => absurd rfl h
  | n :: runs, _ => ⟨replicate n false ++ cmds runs, rfl⟩

/-- After the last block of a string has gone by, the string starts with a
    dequeue again. -/
theorem cmds_append_blk_eq_cons : ∀ (runs : List Nat) (m : Nat),
    ∃ s, cmds runs ++ blk m = true :: s
  | [], m => ⟨replicate m false, rfl⟩
  | n :: runs, m => ⟨replicate n false ++ cmds runs ++ blk m, rfl⟩

/-! ## The size of the register -/

/-- The register for a program has `2 ^ size runs` cells when the weight of
    the program is a power of two. -/
def size (runs : List Nat) : Nat := lgUp (GrillTag.weight runs)

theorem lgAux_le (b : Nat) : ∀ (fuel n m : Nat), n ≤ m → b ≤ 2 ^ m → lgAux b fuel n ≤ m
  | 0, _, _, h, _ => h
  | fuel + 1, n, m, h, hb => by
    rw [lgAux]
    split
    · exact h
    · rename_i hn
      have hne : n ≠ m := fun e => hn (e ▸ hb)
      exact lgAux_le b fuel (n + 1) m (by omega) hb

/-- A weight that is a power of two is `2 ^ size`. -/
theorem weight_eq_two_pow_size (runs : List Nat) (h : ∃ e, GrillTag.weight runs = 2 ^ e) :
    GrillTag.weight runs = 2 ^ size runs := by
  obtain ⟨e, he⟩ := h
  have h1 : lgUp (GrillTag.weight runs) ≤ e :=
    lgAux_le _ _ 0 e (Nat.zero_le _) (by rw [he]; exact Nat.le_refl _)
  have h2 := le_two_pow_lgUp (GrillTag.weight runs)
  have h3 : 2 ^ lgUp (GrillTag.weight runs) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) h1
  unfold size
  omega

/-- A program whose weight is a power of two has a run. -/
theorem ne_nil_of_weight (runs : List Nat) (h : GrillTag.weight runs = 2 ^ size runs) :
    runs ≠ [] := by
  intro e
  subst e
  have hpos : 0 < 2 ^ size [] := Nat.two_pow_pos _
  have h0 : GrillTag.weight [] = 0 := rfl
  omega

/-! ## The word -/

/-- Drop the `false` after each `true`: on a spaced word, a `true` of the
    result stands for the pair `true, false`. -/
def mu : List Bool → List Bool
  | [] => []
  | false :: w => false :: mu w
  | true :: _ :: w => true :: mu w
  | [true] => [true]

theorem spaced_append : ∀ (a b : List Bool), GrillTag.spaced a = true →
    GrillTag.spaced (a ++ b) = GrillTag.spaced b
  | [], _, _ => rfl
  | false :: a, b, h => spaced_append a b h
  | true :: false :: a, b, h => spaced_append a b h
  | [true], _, h => absurd (h : false = true) Bool.false_ne_true
  | true :: true :: _, _, h => absurd (h : false = true) Bool.false_ne_true

theorem mu_append : ∀ (a b : List Bool), GrillTag.spaced a = true → mu (a ++ b) = mu a ++ mu b
  | [], _, _ => rfl
  | false :: a, b, h => by
    show false :: mu (a ++ b) = false :: (mu a ++ mu b)
    rw [mu_append a b h]
  | true :: false :: a, b, h => by
    show true :: mu (a ++ b) = true :: (mu a ++ mu b)
    rw [mu_append a b h]
  | [true], _, h => absurd (h : false = true) Bool.false_ne_true
  | true :: true :: _, _, h => absurd (h : false = true) Bool.false_ne_true

/-- A spaced word that starts with `true` goes on with `false`. -/
theorem spaced_true_cons : ∀ (w : List Bool), GrillTag.spaced (true :: w) = true →
    ∃ w', w = false :: w' ∧ GrillTag.spaced w' = true
  | [], h => absurd (h : false = true) Bool.false_ne_true
  | false :: w', h => ⟨w', rfl, h⟩
  | true :: _, h => absurd (h : false = true) Bool.false_ne_true

theorem grill_eq_cons : ∀ m : Nat, ∃ X, grill m = false :: X
  | 0 => ⟨[], rfl⟩
  | m + 1 => ⟨true :: grill m, rfl⟩

/-- The grill `0 (1 0)^m` is `0 1^m` to the machine. -/
theorem mu_grill : ∀ m : Nat, mu (grill m) = false :: replicate m true
  | 0 => rfl
  | m + 1 => by
    obtain ⟨X, hX⟩ := grill_eq_cons m
    have ih := mu_grill m
    rw [hX] at ih
    have hmu : mu X = replicate m true := (List.cons.inj ih).2
    show mu (false :: true :: grill m) = _
    rw [hX]
    show false :: true :: mu X = _
    rw [hmu]
    rfl

theorem spaced_grill : ∀ m : Nat, GrillTag.spaced (grill m) = true
  | 0 => rfl
  | m + 1 => by
    obtain ⟨X, hX⟩ := grill_eq_cons m
    have ih := spaced_grill m
    rw [hX] at ih
    show GrillTag.spaced (false :: true :: grill m) = true
    rw [hX]
    exact ih

end M3N8

end Utmost
