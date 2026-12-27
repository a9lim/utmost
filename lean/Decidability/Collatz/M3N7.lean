import Decidability.Collatz.Ternary

/-!
# A three-state, seven-symbol machine whose halting problem is the `3x+1` problem

`---1RA2LA1RC5RB3LA4LA_3LA---2RB2RC5RB------_0LA---5RC6RB6RC------`

Designed on 2026-12-26 (`decidability/collatz-small.md`, candidate 4).
`halts_iff_collatz` is the claim: started in state `A` on a wall followed by
`n - 1` written in ternary without leading zeros (the wall alone for
`n = 1`), the machine halts exactly when the `3x+1` orbit of `n` reaches 1.

Symbol `1` is the wall (`W`), `2 3 4` are the digits 0 1 2 (`sym`), and
`5 6` are the digits 1 2 primed; `out` is the coding of an output digit, a
plain 0 or a primed 1 or 2. The one form is

- `F ds L zr`: `[A]` on a wall, then the digits `ds` with no leading zero,
  then written zeros; `L` is whatever is left of that wall, which the head
  never visits. The value is `val ds + 1`.

## One round

`A` steps off the wall onto the leading digit:

- on a 2 it does what `B` does (writes a primed 1, remainder 0);
- on a 1 it writes a wall and goes on in `C`: the half of `1 :: ds` is
  `halve 1 ds`, whose first digit is not zero, and the new wall is the cell
  left of it;
- on a blank the number is empty and the machine halts.

`B` and `C` are the halving transducer of `Ternary.lean` with remainder 0
and 1, reading plain digits and writing `out` (`tSweep`). At the blank on
the right `B` (even) writes a plain digit 1 and `C` (odd) writes nothing,
and both turn back in `A`, which unprimes what it passes (`tAwalk`) and
arrives on the wall: the next form (`back`). `round` is the sweep and the
walk back, with a prefix `P` of output already on the tape; `lead_one` and
`lead_two` put `A`'s two steps before it.

A leading zero would not do: `A` on a plain 0 steps left, so it would go
back and forth between the wall and that digit. The six entries of `B` and
`C` on the wall and the primed digits are never used.

`Rep v c` says that `c` is `F ds L zr` with `val ds + 1 = v`, and the theorem
is `Ternary.halts_iff_of_rounds`. `halts_iff_digits` is the claim for any
list of digits with no leading zero.
-/

namespace Decidability.Collatz.M3N7

open Utmost
open List (replicate)
open Decidability.Collatz.M7N2 (T collatz ReachesPos reaches_one_iff step_atR_any_left
  step_atR_any_halt)
open Decidability.Collatz.Ternary

/-- Standard-format TM (3, 7): `---1RA2LA1RC5RB3LA4LA_3LA---2RB2RC5RB------_0LA---5RC6RB6RC------` -/
def machine : Utmost.TM 3 7 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 0, 3 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 0, 4 => .step ⟨5, by omega⟩ .R ⟨1, by omega⟩
  | 0, 5 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 0, 6 => .step ⟨4, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .halt
  | 1, 2 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 3 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 1, 4 => .step ⟨5, by omega⟩ .R ⟨1, by omega⟩
  | 1, 5 => .halt
  | 1, 6 => .halt
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .halt
  | 2, 2 => .step ⟨5, by omega⟩ .R ⟨2, by omega⟩
  | 2, 3 => .step ⟨6, by omega⟩ .R ⟨1, by omega⟩
  | 2, 4 => .step ⟨6, by omega⟩ .R ⟨2, by omega⟩
  | 2, 5 => .halt
  | 2, 6 => .halt
  | _, _ => .halt

/-! ## Symbols, states and the table -/

/-- A blank cell. -/
abbrev O : Fin 7 := 0
/-- A wall. -/
abbrev W : Fin 7 := 1

abbrev qA : Fin 3 := 0
abbrev qB : Fin 3 := 1
abbrev qC : Fin 3 := 2

/-- The symbol of a digit. -/
def sym (d : Fin 3) : Fin 7 := ⟨d.val + 2, by omega⟩

/-- The symbol of an output digit: a plain 0, a primed 1 or 2. -/
def out (d : Fin 3) : Fin 7 := if d = 0 then 2 else ⟨d.val + 4, by omega⟩

/-- The sweeping state with remainder `r`. -/
def st (r : Fin 2) : Fin 3 := if r = 0 then qB else qC

/-- `B` and `C` halve, priming the nonzero output. -/
theorem tSweep : ∀ r d, machine.trans (st r) (sym d) = .step (out (hd r d)) .R (st (hr r d)) := by
  decide

/-- `A` walks left over output digits and unprimes them. -/
theorem tAwalk : ∀ d, machine.trans qA (out d) = .step (sym d) .L qA := by decide

theorem tA0 : machine.trans qA O = .halt := rfl
theorem tAW : machine.trans qA W = .step W .R qA := rfl
theorem tA1 : machine.trans qA (sym 1) = .step W .R qC := rfl
theorem tA2 : machine.trans qA (sym 2) = .step (out 1) .R qB := rfl
theorem tB0 : machine.trans qB O = .step (sym 1) .L qA := rfl
theorem tC0 : machine.trans qC O = .step O .L qA := rfl

theorem headD_zeros (k : Nat) : (replicate k O).headD (blank 7) = O := headD_blanks k

/-! ## The form and one round -/

/-- `[A]` on a wall, then the digits `ds`, then written zeros: the value
    `val ds + 1`. -/
def F (ds : List (Fin 3)) (L : List (Fin 7)) (zr : Nat) : Config 3 7 :=
  .running qA (Tape.atR L (W :: (ds.map sym ++ replicate zr O)))

/-- The end of a round. The sweeping state is on the blank right of the
    halved digits `H`: `B` appends a digit 1 and `C` does not, and `A` walks
    back to the wall. -/
theorem back (r : Fin 2) (H : List (Fin 3)) (L : List (Fin 7)) (zr : Nat) :
    ∃ zr', ReachesPos machine
      (.running (st r) (Tape.atR (H.reverse.map out ++ W :: L) (replicate zr O)))
      (F (next r H) L zr') := by
  rcases fin2_cases r with rfl | rfl
  · have hB : machine.trans qB ((replicate zr O).headD (blank 7)) = .step (sym 1) .L qA := by
      rw [headD_zeros]; rfl
    refine ⟨zr - 1, ?_⟩
    show ReachesPos machine (.running qB _) _
    refine ReachesPos.of_step (step_atR_any_left machine _ _ hB) ?_
    refine (walkL machine qA out sym tAwalk H _ _).trans ?_
    refine Reaches.of_eq ?_
    show _ = F (H ++ [1]) L (zr - 1)
    unfold F
    rw [tail_replicate, List.map_append, List.append_assoc]
    rfl
  · have hC : machine.trans qC ((replicate zr O).headD (blank 7)) = .step O .L qA := by
      rw [headD_zeros]; rfl
    refine ⟨zr - 1 + 1, ?_⟩
    show ReachesPos machine (.running qC _) _
    refine ReachesPos.of_step (step_atR_any_left machine _ _ hC) ?_
    refine (walkL machine qA out sym tAwalk H _ _).trans ?_
    refine Reaches.of_eq ?_
    show _ = F H L (zr - 1 + 1)
    unfold F
    rw [tail_replicate]
    rfl

/-- The sweep and the walk back, with the output digits `P` already written:
    from remainder `r` on the first digit of `ds`. -/
theorem round (r : Fin 2) (P ds : List (Fin 3)) (L : List (Fin 7)) (zr : Nat) :
    ∃ zr', ReachesPos machine
      (.running (st r) (Tape.atR (P.reverse.map out ++ W :: L) (ds.map sym ++ replicate zr O)))
      (F (next (rem r ds) (P ++ halve r ds)) L zr') := by
  obtain ⟨zr', h⟩ := back (rem r ds) (P ++ halve r ds) L zr
  refine ⟨zr', ReachesPos.after ?_ h⟩
  have h1 := sweep machine st sym out tSweep ds r (P.reverse.map out ++ W :: L) (replicate zr O)
  have e : (P ++ halve r ds).reverse.map out ++ W :: L =
      (halve r ds).reverse.map out ++ (P.reverse.map out ++ W :: L) := by simp
  rw [e]
  exact h1

/-- A leading 1 becomes a wall and the sweep starts with remainder 1. -/
theorem lead_one (ds : List (Fin 3)) (L : List (Fin 7)) (zr : Nat) :
    ∃ L' zr', ReachesPos machine (F (1 :: ds) L zr)
      (F (next (rem 1 ds) (halve 1 ds)) L' zr') := by
  obtain ⟨zr', h⟩ := round 1 [] ds (W :: L) zr
  refine ⟨W :: L, zr', ReachesPos.of_step (step_atR_right machine tAW L _) ?_⟩
  exact (Reaches.atR_right machine tA1 (W :: L) (ds.map sym ++ replicate zr O)).trans h.reaches

/-- A leading 2 is halved to a primed 1 and the sweep starts with remainder 0. -/
theorem lead_two (ds : List (Fin 3)) (L : List (Fin 7)) (zr : Nat) :
    ∃ L' zr', ReachesPos machine (F (2 :: ds) L zr)
      (F (next (rem 0 ds) (1 :: halve 0 ds)) L' zr') := by
  obtain ⟨zr', h⟩ := round 0 [1] ds L zr
  refine ⟨L, zr', ReachesPos.of_step (step_atR_right machine tAW L _) ?_⟩
  exact (Reaches.atR_right machine tA2 (W :: L) (ds.map sym ++ replicate zr O)).trans h.reaches

/-- The empty number halts: off the wall and onto a blank. -/
theorem halts_nil (L : List (Fin 7)) (zr : Nat) : Halts machine (F [] L zr) := by
  have hA : machine.trans qA ((replicate zr O).headD (blank 7)) = .halt := by
    rw [headD_zeros]; rfl
  refine (Reaches.atR_right machine tAW L (replicate zr O)).halts_of ?_
  exact ⟨1, step_atR_any_halt machine (W :: L) (replicate zr O) hA⟩

/-! ## The simulation -/

/-- A value and the configurations that hold it. -/
def Rep (v : Nat) (c : Config 3 7) : Prop :=
  ∃ ds L zr, NoLead ds ∧ v = val ds + 1 ∧ c = F ds L zr

/-- The machine halts from a configuration that holds `v` exactly when the
    `T`-orbit of `v` reaches 1. -/
theorem halts_iff_of_rep {v : Nat} {c : Config 3 7} (h : Rep v c) :
    Halts machine c ↔ ∃ k, iter T k v = 1 := by
  refine halts_iff_of_rounds machine Rep ?_ ?_ ?_ h
  · rintro c ⟨ds, L, zr, hnl, hv, rfl⟩
    have h0 : val ds = 0 := by omega
    have hnil := eq_nil_of_val_eq_zero hnl h0
    subst hnil
    exact halts_nil L zr
  · rintro v c ⟨ds, L, zr, _, _, rfl⟩ hh
    exact absurd hh Bool.false_ne_true
  · rintro v c ⟨ds, L, zr, hnl, rfl, rfl⟩ hv
    cases ds with
    | nil => exact absurd rfl hv
    | cons d ds =>
      rcases fin3_cases d with rfl | rfl | rfl
      · exact absurd rfl hnl
      · obtain ⟨L', zr', h⟩ := lead_one ds L zr
        exact ⟨_, h, _, L', zr', (noLead_halve_one ds).next _,
          (val_next (val_one_cons ds)).symm, rfl⟩
      · obtain ⟨L', zr', h⟩ := lead_two ds L zr
        have hnl' : NoLead (1 :: halve 0 ds) := by
          show (1 : Fin 3) ≠ 0
          decide
        exact ⟨_, h, _, L', zr', hnl'.next _, (val_next (val_two_cons ds)).symm, rfl⟩

/-- Started on a wall followed by digits with no leading zero, the machine
    halts exactly when the `3x+1` orbit of their value plus one reaches 1. -/
theorem halts_iff_digits (ds : List (Fin 3)) (hnl : NoLead ds) :
    HaltsFrom machine qA (Tape.ofList (W :: ds.map sym)) ↔
      ∃ k, iter collatz k (val ds + 1) = 1 := by
  have hr : Rep (val ds + 1) (.running qA (Tape.ofList (W :: ds.map sym))) := by
    refine ⟨ds, [], 0, hnl, rfl, ?_⟩
    show _ = Config.running qA (Tape.atR [] (W :: (ds.map sym ++ [])))
    rw [List.append_nil]
    rfl
  exact (halts_iff_of_rep hr).trans (reaches_one_iff _ (by omega))

/-- The start for `n`: the head on a wall, then `n - 1` in ternary, symbols
    `2 3 4` for the digits 0 1 2, no leading zero; the wall alone for
    `n = 1`. -/
def startTape (n : Nat) : Tape 7 := Tape.ofList (W :: (digits (n - 1)).map sym)

/-- **The halting problem of this machine on ternary inputs is the `3x+1`
    problem.** Started in state `A` on a wall followed by `n - 1` in ternary
    (digits `2 3 4`, no leading zero), it halts exactly when the `3x+1` orbit
    of `n` reaches 1. -/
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
example : (haltsAt 1 2 && haltsAt 2 5 && haltsAt 3 25 && haltsAt 4 10 && haltsAt 5 21 &&
    haltsAt 6 30 && haltsAt 7 71 && haltsAt 8 16 && haltsAt 9 84) = true := by
  decide +kernel

/-- From 27 the machine halts at step 844. -/
example : haltsAt 27 844 = true := by decide +kernel

end Decidability.Collatz.M3N7
