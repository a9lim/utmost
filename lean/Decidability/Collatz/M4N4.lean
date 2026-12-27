import Decidability.Collatz.Ternary

/-!
# A four-state, four-symbol machine whose halting problem is the `3x+1` problem

`---0RA0RC2RB_2LD1RB1RC2RB_0LD2RC3RB3RC_0RA1LD2LD3LD`

Designed on 2026-12-26 (`decidability/collatz-small.md`, candidate 1).
`halts_iff_collatz` is the claim: started in state `A` on the first digit of
`n - 1` written in ternary without leading zeros (the blank tape for
`n = 1`), the machine halts exactly when the `3x+1` orbit of `n` reaches 1.

Symbols `1 2 3` are the digits 0 1 2 (`sym`). The one form is

- `F ds zl zr`: `[A]` on the first digit of `ds`, a list of digits with no
  leading zero, between written zeros; the value is `val ds + 1`.

## One round

`B` and `C` are the halving transducer of `Ternary.lean` with remainder 0
and 1, reading and writing plain digits (`tSweep`). `A` is the entry on the
leading digit:

- on a 2 it does what `B` does (writes 1, remainder 0);
- on a 1 it erases the cell and goes on in `C`: the half of `1 :: ds` is
  `halve 1 ds`, whose first digit is not zero, so no leading zero is written;
- on a blank the number is empty and the machine halts.

At the blank on the right `B` (even) writes a digit 1 and `C` (odd) writes
nothing; `D` walks back over the digits and steps right into `A` (`back`).
`round` is the sweep and the walk back, with a prefix `P` of output already
on the tape; `lead_one` and `lead_two` put `A`'s step before it. The entry
`(A, digit 0)` is never used.

`Rep v c` says that `c` is `F ds zl zr` with `val ds + 1 = v`, and the
theorem is `Ternary.halts_iff_of_rounds`. `halts_iff_digits` is the claim for
any list of digits with no leading zero.
-/

namespace Decidability.Collatz.M4N4

open Utmost
open List (replicate)
open Decidability.Collatz.M7N2 (T collatz ReachesPos reaches_one_iff step_atR_any_left
  step_atR_any_halt step_atL_any_right)
open Decidability.Collatz.Ternary

/-- Standard-format TM (4, 4): `---0RA0RC2RB_2LD1RB1RC2RB_0LD2RC3RB3RC_0RA1LD2LD3LD` -/
def machine : Utmost.TM 4 4 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 0, 3 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 3 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 2 => .step ⟨3, by omega⟩ .R ⟨1, by omega⟩
  | 2, 3 => .step ⟨3, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 2 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | 3, 3 => .step ⟨3, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-! ## Symbols, states and the table -/

/-- A blank cell. -/
abbrev O : Fin 4 := 0

abbrev qA : Fin 4 := 0
abbrev qB : Fin 4 := 1
abbrev qC : Fin 4 := 2
abbrev qD : Fin 4 := 3

/-- The symbol of a digit. -/
def sym (d : Fin 3) : Fin 4 := ⟨d.val + 1, by omega⟩

/-- The sweeping state with remainder `r`. -/
def st (r : Fin 2) : Fin 4 := if r = 0 then qB else qC

/-- `B` and `C` halve. -/
theorem tSweep : ∀ r d, machine.trans (st r) (sym d) = .step (sym (hd r d)) .R (st (hr r d)) := by
  decide

/-- `D` walks left over digits. -/
theorem tD : ∀ d, machine.trans qD (sym d) = .step (sym d) .L qD := by decide

theorem tA0 : machine.trans qA O = .halt := rfl
theorem tA1 : machine.trans qA (sym 1) = .step O .R qC := rfl
theorem tA2 : machine.trans qA (sym 2) = .step (sym 1) .R qB := rfl
theorem tB0 : machine.trans qB O = .step (sym 1) .L qD := rfl
theorem tC0 : machine.trans qC O = .step O .L qD := rfl
theorem tD0 : machine.trans qD O = .step O .R qA := rfl

theorem headD_zeros (k : Nat) : (replicate k O).headD (blank 4) = O := headD_blanks k

/-! ## The form and one round -/

/-- `[A]` on the first digit of `ds`, between written zeros: the value
    `val ds + 1`. -/
def F (ds : List (Fin 3)) (zl zr : Nat) : Config 4 4 :=
  .running qA (Tape.atR (replicate zl O) (ds.map sym ++ replicate zr O))

/-- The end of a round. The sweeping state is on the blank right of the
    halved digits `H`: `B` appends a digit 1 and `C` does not, `D` walks back
    and steps right into `A`. -/
theorem back (r : Fin 2) (H : List (Fin 3)) (zl zr : Nat) :
    ∃ zr', ReachesPos machine
      (.running (st r) (Tape.atR (H.reverse.map sym ++ replicate zl O) (replicate zr O)))
      (F (next r H) (zl - 1 + 1) zr') := by
  have hD : machine.trans qD ((replicate zl O).headD (blank 4)) = .step O .R qA := by
    rw [headD_zeros]; rfl
  rcases fin2_cases r with rfl | rfl
  · have hB : machine.trans qB ((replicate zr O).headD (blank 4)) = .step (sym 1) .L qD := by
      rw [headD_zeros]; rfl
    refine ⟨zr - 1, ?_⟩
    show ReachesPos machine (.running qB _) _
    refine ReachesPos.of_step (step_atR_any_left machine _ _ hB) ?_
    refine (walkL machine qD sym sym tD H _ _).trans ?_
    refine (Reaches.of_step (step_atL_any_right machine _ _ hD)).trans ?_
    refine Reaches.of_eq ?_
    show _ = F (H ++ [1]) (zl - 1 + 1) (zr - 1)
    unfold F
    rw [tail_replicate, tail_replicate, List.map_append, List.append_assoc]
    rfl
  · have hC : machine.trans qC ((replicate zr O).headD (blank 4)) = .step O .L qD := by
      rw [headD_zeros]; rfl
    refine ⟨zr - 1 + 1, ?_⟩
    show ReachesPos machine (.running qC _) _
    refine ReachesPos.of_step (step_atR_any_left machine _ _ hC) ?_
    refine (walkL machine qD sym sym tD H _ _).trans ?_
    refine (Reaches.of_step (step_atL_any_right machine _ _ hD)).trans ?_
    refine Reaches.of_eq ?_
    show _ = F H (zl - 1 + 1) (zr - 1 + 1)
    unfold F
    rw [tail_replicate, tail_replicate]
    rfl

/-- The sweep and the walk back, with the output digits `P` already written:
    from remainder `r` on the first digit of `ds`. -/
theorem round (r : Fin 2) (P ds : List (Fin 3)) (zl zr : Nat) :
    ∃ zr', ReachesPos machine
      (.running (st r)
        (Tape.atR (P.reverse.map sym ++ replicate zl O) (ds.map sym ++ replicate zr O)))
      (F (next (rem r ds) (P ++ halve r ds)) (zl - 1 + 1) zr') := by
  obtain ⟨zr', h⟩ := back (rem r ds) (P ++ halve r ds) zl zr
  refine ⟨zr', ReachesPos.after ?_ h⟩
  have h1 := sweep machine st sym sym tSweep ds r (P.reverse.map sym ++ replicate zl O)
    (replicate zr O)
  have e : (P ++ halve r ds).reverse.map sym ++ replicate zl O =
      (halve r ds).reverse.map sym ++ (P.reverse.map sym ++ replicate zl O) := by simp
  rw [e]
  exact h1

/-- A leading 1 is erased and the sweep starts with remainder 1. -/
theorem lead_one (ds : List (Fin 3)) (zl zr : Nat) :
    ∃ zl' zr', ReachesPos machine (F (1 :: ds) zl zr)
      (F (next (rem 1 ds) (halve 1 ds)) zl' zr') := by
  obtain ⟨zr', h⟩ := round 1 [] ds (zl + 1) zr
  refine ⟨_, zr', ReachesPos.of_step ?_ h.reaches⟩
  exact step_atR_right machine tA1 (replicate zl O) (ds.map sym ++ replicate zr O)

/-- A leading 2 is halved to a 1 and the sweep starts with remainder 0. -/
theorem lead_two (ds : List (Fin 3)) (zl zr : Nat) :
    ∃ zl' zr', ReachesPos machine (F (2 :: ds) zl zr)
      (F (next (rem 0 ds) (1 :: halve 0 ds)) zl' zr') := by
  obtain ⟨zr', h⟩ := round 0 [1] ds zl zr
  refine ⟨_, zr', ReachesPos.of_step ?_ h.reaches⟩
  exact step_atR_right machine tA2 (replicate zl O) (ds.map sym ++ replicate zr O)

/-- The empty number halts. -/
theorem halts_nil (zl zr : Nat) : Halts machine (F [] zl zr) := by
  have hA : machine.trans qA ((replicate zr O).headD (blank 4)) = .halt := by
    rw [headD_zeros]; rfl
  exact ⟨1, step_atR_any_halt machine (replicate zl O) (replicate zr O) hA⟩

/-! ## The simulation -/

/-- A value and the configurations that hold it. -/
def Rep (v : Nat) (c : Config 4 4) : Prop :=
  ∃ ds zl zr, NoLead ds ∧ v = val ds + 1 ∧ c = F ds zl zr

/-- The machine halts from a configuration that holds `v` exactly when the
    `T`-orbit of `v` reaches 1. -/
theorem halts_iff_of_rep {v : Nat} {c : Config 4 4} (h : Rep v c) :
    Halts machine c ↔ ∃ k, iter T k v = 1 := by
  refine halts_iff_of_rounds machine Rep ?_ ?_ ?_ h
  · rintro c ⟨ds, zl, zr, hnl, hv, rfl⟩
    have h0 : val ds = 0 := by omega
    have hnil := eq_nil_of_val_eq_zero hnl h0
    subst hnil
    exact halts_nil zl zr
  · rintro v c ⟨ds, zl, zr, _, _, rfl⟩ hh
    exact absurd hh Bool.false_ne_true
  · rintro v c ⟨ds, zl, zr, hnl, rfl, rfl⟩ hv
    cases ds with
    | nil => exact absurd rfl hv
    | cons d ds =>
      rcases fin3_cases d with rfl | rfl | rfl
      · exact absurd rfl hnl
      · obtain ⟨zl', zr', h⟩ := lead_one ds zl zr
        exact ⟨_, h, _, zl', zr', (noLead_halve_one ds).next _,
          (val_next (val_one_cons ds)).symm, rfl⟩
      · obtain ⟨zl', zr', h⟩ := lead_two ds zl zr
        have hnl' : NoLead (1 :: halve 0 ds) := by
          show (1 : Fin 3) ≠ 0
          decide
        exact ⟨_, h, _, zl', zr', hnl'.next _, (val_next (val_two_cons ds)).symm, rfl⟩

/-- Started on the first of a list of digits with no leading zero, the
    machine halts exactly when the `3x+1` orbit of their value plus one
    reaches 1. -/
theorem halts_iff_digits (ds : List (Fin 3)) (hnl : NoLead ds) :
    HaltsFrom machine qA (Tape.ofList (ds.map sym)) ↔ ∃ k, iter collatz k (val ds + 1) = 1 := by
  have hr : Rep (val ds + 1) (.running qA (Tape.ofList (ds.map sym))) := by
    refine ⟨ds, 0, 0, hnl, rfl, ?_⟩
    show _ = Config.running qA (Tape.atR [] (ds.map sym ++ []))
    rw [List.append_nil, ← ofList_eq_atR]
  exact (halts_iff_of_rep hr).trans (reaches_one_iff _ (by omega))

/-- The start for `n`: the head on the first digit of `n - 1` in ternary,
    symbols `1 2 3` for the digits 0 1 2, no leading zero; the blank tape for
    `n = 1`. -/
def startTape (n : Nat) : Tape 4 := Tape.ofList ((digits (n - 1)).map sym)

/-- **The halting problem of this machine on ternary inputs is the `3x+1`
    problem.** Started in state `A` on the first digit of `n - 1` in ternary
    (digits `1 2 3`, no leading zero, blank tape for `n = 1`), it halts
    exactly when the `3x+1` orbit of `n` reaches 1. -/
theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
    HaltsFrom machine qA (startTape n) ↔ ∃ k, iter collatz k n = 1 := by
  have key := halts_iff_digits (digits (n - 1)) (noLead_digits _)
  rw [val_digits, show n - 1 + 1 = n by omega] at key
  exact key

/-! ## Runs the kernel evaluates -/

/-- From the start for `n` the machine is running after `k - 1` steps and has
    halted after `k`. -/
def haltsAt (n k : Nat) : Bool :=
  !(run machine (k - 1) (.running qA (startTape n))).isHalted &&
    (run machine k (.running qA (startTape n))).isHalted

/-- The halting step for `n = 1, …, 9`. -/
example : (haltsAt 1 1 && haltsAt 2 4 && haltsAt 3 24 && haltsAt 4 9 && haltsAt 5 20 &&
    haltsAt 6 29 && haltsAt 7 70 && haltsAt 8 15 && haltsAt 9 83) = true := by
  decide +kernel

/-- From 27 the machine halts at step 843. -/
example : haltsAt 27 843 = true := by decide +kernel

end Decidability.Collatz.M4N4
