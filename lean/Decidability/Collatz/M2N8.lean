import Decidability.Collatz.Ternary

/-!
# A two-state, eight-symbol machine whose halting problem is the `3x+1` problem

`3LA1RA5RA5RB6RA2LA3LA4LA_0LB---6RB7RA7RB2LB3LA4LA`

Designed on 2026-12-26 (`decidability/collatz-small.md`, candidate 2).
`halts_iff_collatz` is the claim: started in state `A` on a marker followed
by `n - 1` written in ternary (one digit 0 for `n = 1`), the machine halts
exactly when the `3x+1` orbit of `n` reaches 1. `halts_iff_digits` is the
same for any list of digits after the marker, leading zeros or none at all.

Symbol `1` is the marker (`Mk`), `2 3 4` are the digits 0 1 2 (`sym`) and
`5 6 7` the same digits primed (`pr`). The one form is

- `G ds L zr`: `[A]` on the marker, then the digits `ds`, then written
  zeros; `L` is whatever is left of the marker, which the head never visits.
  The value is `val ds + 1`.

## One round

`A` steps off the marker and `A` and `B` are the halving transducer of
`Ternary.lean` with remainder 0 and 1, reading plain digits and writing
primed ones (`tSweep`, `to_end`). At the blank on the right:

- `A` (even) writes a plain digit 1 and walks back unpriming (`round_even`);
- `B` (odd) writes nothing and walks back unpriming, staying `B` while every
  digit so far is 0 and `A` from the first other digit on (`tWalk`, `walkB`).
  On the marker `A` is the next form (`round_odd`), and `B` halts
  (`round_halt`): the halved number is zero, so the value was 2.

So the machine never shows a form for 1 after 2; it halts inside that round.
`Rep v c` therefore says that `c` is `G ds L zr` with `val ds + 1 = v`, or
that `v = 1` and `c` is halted. A form for 1 (all digits zero) goes to a form
for 2 and halts from there (`halts_of_val_zero`). The theorem is
`Ternary.halts_iff_of_rounds`.
-/

namespace Decidability.Collatz.M2N8

open Utmost
open List (replicate)
open Decidability.Collatz.M7N2 (T collatz ReachesPos reaches_one_iff step_atR_any_left)
open Decidability.Collatz.Ternary

/-- Standard-format TM (2, 8): `3LA1RA5RA5RB6RA2LA3LA4LA_0LB---6RB7RA7RB2LB3LA4LA` -/
def machine : Utmost.TM 2 8 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨5, by omega⟩ .R ⟨0, by omega⟩
  | 0, 3 => .step ⟨5, by omega⟩ .R ⟨1, by omega⟩
  | 0, 4 => .step ⟨6, by omega⟩ .R ⟨0, by omega⟩
  | 0, 5 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 0, 6 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 0, 7 => .step ⟨4, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .halt
  | 1, 2 => .step ⟨6, by omega⟩ .R ⟨1, by omega⟩
  | 1, 3 => .step ⟨7, by omega⟩ .R ⟨0, by omega⟩
  | 1, 4 => .step ⟨7, by omega⟩ .R ⟨1, by omega⟩
  | 1, 5 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 1, 6 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 1, 7 => .step ⟨4, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-! ## Symbols, states and the table -/

/-- A blank cell. -/
abbrev O : Fin 8 := 0
/-- The marker. -/
abbrev Mk : Fin 8 := 1

abbrev qA : Fin 2 := 0
abbrev qB : Fin 2 := 1

/-- The symbol of a digit. -/
def sym (d : Fin 3) : Fin 8 := ⟨d.val + 2, by omega⟩

/-- The symbol of a primed digit. -/
def pr (d : Fin 3) : Fin 8 := ⟨d.val + 5, by omega⟩

/-- The sweeping state with remainder `r`. -/
def st (r : Fin 2) : Fin 2 := if r = 0 then qA else qB

/-- The state of the walk back after an odd number: `B` while every digit
    passed is zero. -/
def zst : Bool → Fin 2
  | true => qB
  | false => qA

/-- `A` and `B` halve, priming the output. -/
theorem tSweep : ∀ r d, machine.trans (st r) (sym d) = .step (pr (hd r d)) .R (st (hr r d)) := by
  decide

/-- `A` walks left over primed digits and unprimes them. -/
theorem tAwalk : ∀ d, machine.trans qA (pr d) = .step (sym d) .L qA := by decide

/-- The walk back after an odd number unprimes and remembers whether every
    digit was zero. -/
theorem tWalk : ∀ b d, machine.trans (zst b) (pr d) = .step (sym d) .L (zst (d == 0 && b)) := by
  decide

theorem tAM : machine.trans qA Mk = .step Mk .R qA := rfl
theorem tBM : machine.trans qB Mk = .halt := rfl
theorem tA0 : machine.trans qA O = .step (sym 1) .L qA := rfl
theorem tB0 : machine.trans qB O = .step O .L qB := rfl

theorem headD_zeros (k : Nat) : (replicate k O).headD (blank 8) = O := headD_blanks k

/-! ## The form and one round -/

/-- `[A]` on the marker, then the digits `ds`, then written zeros: the value
    `val ds + 1`. -/
def G (ds : List (Fin 3)) (L : List (Fin 8)) (zr : Nat) : Config 2 8 :=
  .running qA (Tape.atR L (Mk :: (ds.map sym ++ replicate zr O)))

/-- Off the marker and across the digits: the halved digits are primed and
    the state is the remainder. -/
theorem to_end (ds : List (Fin 3)) (L : List (Fin 8)) (zr : Nat) :
    ReachesPos machine (G ds L zr)
      (.running (st (rem 0 ds))
        (Tape.atR ((halve 0 ds).reverse.map pr ++ Mk :: L) (replicate zr O))) := by
  refine ReachesPos.of_step (step_atR_right machine tAM L _) ?_
  exact sweep machine st sym pr tSweep ds 0 (Mk :: L) (replicate zr O)

/-- An even number: `A` appends a digit 1 and walks back to the marker. -/
theorem round_even (ds : List (Fin 3)) (L : List (Fin 8)) (zr : Nat) (h : rem 0 ds = 0) :
    ReachesPos machine (G ds L zr) (G (halve 0 ds ++ [1]) L (zr - 1)) := by
  have hA : machine.trans qA ((replicate zr O).headD (blank 8)) = .step (sym 1) .L qA := by
    rw [headD_zeros]; rfl
  have h1 := to_end ds L zr
  rw [h] at h1
  refine h1.trans ?_
  show Reaches machine (.running qA _) _
  refine (Reaches.of_step (step_atR_any_left machine _ _ hA)).trans ?_
  refine (walkL machine qA pr sym tAwalk (halve 0 ds) _ _).trans ?_
  refine Reaches.of_eq ?_
  show _ = G (halve 0 ds ++ [1]) L (zr - 1)
  unfold G
  rw [tail_replicate, List.map_append, List.append_assoc]
  rfl

/-- The walk back after an odd number. -/
theorem walkB (ds : List (Fin 3)) : ∀ (L R : List (Fin 8)),
    Reaches machine (.running qB (Tape.atL (ds.reverse.map pr ++ L) R))
      (.running (zst (allZero ds)) (Tape.atL L (ds.map sym ++ R))) := by
  induction ds with
  | nil => intro L R; exact Reaches.refl _ _
  | cons d ds ih =>
    intro L R
    have e : (d :: ds).reverse.map pr ++ L = ds.reverse.map pr ++ pr d :: L := by simp
    rw [e]
    refine (ih (pr d :: L) R).trans ?_
    exact Reaches.atL_left machine (tWalk (allZero ds) d) L (ds.map sym ++ R)

/-- An odd number, as far as the marker: `B` leaves the blank and walks back,
    and arrives as `B` exactly when the halved number is zero. -/
theorem odd_walk (ds : List (Fin 3)) (L : List (Fin 8)) (zr : Nat) (h : rem 0 ds = 1) :
    ReachesPos machine (G ds L zr)
      (.running (zst (allZero (halve 0 ds)))
        (Tape.atL (Mk :: L) ((halve 0 ds).map sym ++ replicate (zr - 1 + 1) O))) := by
  have hB : machine.trans qB ((replicate zr O).headD (blank 8)) = .step O .L qB := by
    rw [headD_zeros]; rfl
  have h1 := to_end ds L zr
  rw [h] at h1
  refine h1.trans ?_
  show Reaches machine (.running qB _) _
  refine (Reaches.of_step (step_atR_any_left machine _ _ hB)).trans ?_
  rw [tail_replicate]
  exact walkB (halve 0 ds) (Mk :: L) (O :: replicate (zr - 1) O)

/-- An odd number whose half is not zero: the next form. -/
theorem round_odd (ds : List (Fin 3)) (L : List (Fin 8)) (zr : Nat) (h : rem 0 ds = 1)
    (hz : allZero (halve 0 ds) = false) :
    ReachesPos machine (G ds L zr) (G (halve 0 ds) L (zr - 1 + 1)) := by
  have h1 := odd_walk ds L zr h
  rw [hz] at h1
  exact h1

/-- An odd number whose half is zero: `B` is on the marker and halts. -/
theorem round_halt (ds : List (Fin 3)) (L : List (Fin 8)) (zr : Nat) (h : rem 0 ds = 1)
    (hz : allZero (halve 0 ds) = true) :
    ∃ c, ReachesPos machine (G ds L zr) c ∧ c.isHalted = true := by
  have h1 := odd_walk ds L zr h
  rw [hz] at h1
  exact ⟨_, h1.trans (Reaches.of_step rfl), step_atL_halt machine tBM L _⟩

/-- A form for 2 halts. -/
theorem halts_of_val_one (ds : List (Fin 3)) (L : List (Fin 8)) (zr : Nat) (hv : val ds = 1) :
    ∃ c, ReachesPos machine (G ds L zr) c ∧ c.isHalted = true := by
  have hh := val_halve ds
  have hr : rem 0 ds = 1 := Fin.ext (by show (rem 0 ds).val = 1; omega)
  have hz : val (halve 0 ds) = 0 := by omega
  exact round_halt ds L zr hr (allZero_of_val_eq_zero hz)

/-- A form for 1 goes to a form for 2 and halts. -/
theorem halts_of_val_zero (ds : List (Fin 3)) (L : List (Fin 8)) (zr : Nat) (hv : val ds = 0) :
    Halts machine (G ds L zr) := by
  have hh := val_halve ds
  have hr : rem 0 ds = 0 := Fin.ext (by show (rem 0 ds).val = 0; omega)
  have hz : val (halve 0 ds) = 0 := by omega
  have h1 := round_even ds L zr hr
  have hv2 : val (halve 0 ds ++ [1]) = 1 := by
    rw [val_append, hz]
    rfl
  obtain ⟨c, hc, hhalt⟩ := halts_of_val_one (halve 0 ds ++ [1]) L (zr - 1) hv2
  exact (h1.reaches.trans hc.reaches).halts hhalt

/-! ## The simulation -/

/-- A value and the configurations that hold it: a form, or for the value 1
    a halted configuration. -/
def Rep (v : Nat) (c : Config 2 8) : Prop :=
  (v = 1 ∧ c.isHalted = true) ∨ ∃ ds L zr, v = val ds + 1 ∧ c = G ds L zr

/-- The machine halts from a configuration that holds `v` exactly when the
    `T`-orbit of `v` reaches 1. -/
theorem halts_iff_of_rep {v : Nat} {c : Config 2 8} (h : Rep v c) :
    Halts machine c ↔ ∃ k, iter T k v = 1 := by
  refine halts_iff_of_rounds machine Rep ?_ ?_ ?_ h
  · rintro c (⟨_, hh⟩ | ⟨ds, L, zr, hv, rfl⟩)
    · exact ⟨0, hh⟩
    · exact halts_of_val_zero ds L zr (by omega)
  · rintro v c (⟨hv, _⟩ | ⟨ds, L, zr, _, rfl⟩) hh
    · exact hv
    · exact absurd hh Bool.false_ne_true
  · rintro v c (⟨hv1, _⟩ | ⟨ds, L, zr, rfl, rfl⟩) hv
    · exact absurd hv1 hv
    · have hh := val_halve ds
      rcases fin2_cases (rem 0 ds) with hr | hr
      · rw [hr] at hh
        exact ⟨_, round_even ds L zr hr, Or.inr ⟨_, L, _, (val_next hh).symm, rfl⟩⟩
      · rw [hr] at hh
        have hT := val_next hh
        cases hz : allZero (halve 0 ds) with
        | false => exact ⟨_, round_odd ds L zr hr hz, Or.inr ⟨_, L, _, hT.symm, rfl⟩⟩
        | true =>
          obtain ⟨c, hc, hhalt⟩ := round_halt ds L zr hr hz
          have h0 := val_eq_zero_of_allZero hz
          refine ⟨c, hc, Or.inl ⟨?_, hhalt⟩⟩
          rw [← hT]
          show val (halve 0 ds) + 1 = 1
          rw [h0]

/-- Started on the marker followed by any digits, the machine halts exactly
    when the `3x+1` orbit of their value plus one reaches 1. -/
theorem halts_iff_digits (ds : List (Fin 3)) :
    HaltsFrom machine qA (Tape.ofList (Mk :: ds.map sym)) ↔
      ∃ k, iter collatz k (val ds + 1) = 1 := by
  have hr : Rep (val ds + 1) (.running qA (Tape.ofList (Mk :: ds.map sym))) := by
    refine Or.inr ⟨ds, [], 0, rfl, ?_⟩
    show _ = Config.running qA (Tape.atR [] (Mk :: (ds.map sym ++ [])))
    rw [List.append_nil]
    rfl
  exact (halts_iff_of_rep hr).trans (reaches_one_iff _ (by omega))

/-- The digits of the start for `n`: those of `n - 1` with no leading zero,
    and the one digit 0 for `n = 1`. -/
def startDigits (n : Nat) : List (Fin 3) := if n ≤ 1 then [0] else digits (n - 1)

theorem val_startDigits (n : Nat) (h : 1 ≤ n) : val (startDigits n) + 1 = n := by
  unfold startDigits
  by_cases h1 : n ≤ 1
  · rw [if_pos h1]
    show 0 + 1 = n
    omega
  · rw [if_neg h1, val_digits]
    omega

/-- The start for `n`: the head on the marker, then `n - 1` in ternary,
    symbols `2 3 4` for the digits 0 1 2; one digit 0 for `n = 1`. -/
def startTape (n : Nat) : Tape 8 := Tape.ofList (Mk :: (startDigits n).map sym)

/-- **The halting problem of this machine on ternary inputs is the `3x+1`
    problem.** Started in state `A` on the marker followed by `n - 1` in
    ternary (digits `2 3 4`, at least one digit), it halts exactly when the
    `3x+1` orbit of `n` reaches 1. -/
theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
    HaltsFrom machine qA (startTape n) ↔ ∃ k, iter collatz k n = 1 := by
  have key := halts_iff_digits (startDigits n)
  rw [val_startDigits n h] at key
  exact key

/-! ## Runs the kernel evaluates -/

/-- From the start for `n` the machine is running after `k - 1` steps and has
    halted after `k`. -/
def haltsAt (n k : Nat) : Bool :=
  !(run machine (k - 1) (.running qA (startTape n))).isHalted &&
    (run machine k (.running qA (startTape n))).isHalted

/-- The halting step for `n = 1, …, 9`. -/
example : (haltsAt 1 11 && haltsAt 2 5 && haltsAt 3 35 && haltsAt 4 13 && haltsAt 5 31 &&
    haltsAt 6 51 && haltsAt 7 139 && haltsAt 8 19 && haltsAt 9 175) = true := by
  decide +kernel

/-- From 27 the machine halts at step 3857. -/
example : haltsAt 27 3857 = true := by decide +kernel

end Decidability.Collatz.M2N8
