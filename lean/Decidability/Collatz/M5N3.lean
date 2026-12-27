import Decidability.Collatz.M7N2

/-!
# A five-state, three-symbol machine whose halting problem is the `3x+1` problem

`---0LC0LA_0RE1LB2LC_2RE2LB1LD_1LC1LC2LD_0LA1RE2RE`

Designed on 2026-12-26 (`decidability/collatz-small.md`, "Candidate 3").
`halts_iff_collatz` is the claim: started in state `A` on the last digit of
`n - 1` written in binary, the machine halts exactly when the `3x+1` orbit of
`n ≥ 1` reaches 1.

Symbol `0` is the blank and symbols `1`, `2` are the binary digits 0 and 1
(`Z`, `d0`, `d1` below). The tape holds `m = n - 1`, most significant digit on
the left, with no leading zeros, so that `m = 0` is the tape with no digit.
Write `T v = v / 2` for even `v` and `(3 v + 1) / 2` for odd `v`. On `m` one
step of `T` on `n = m + 1` is

- `m` odd: `m ↦ (m - 1) / 2`, which drops the last digit;
- `m` even: `m ↦ 3 (m / 2) + 1`, which drops the last digit and triples the
  rest with a carry of 1.

## The machine

- `A` on digit 1 erases it and steps left in `A`: the first case, in one step.
- `A` on digit 0 erases it and steps left in `C`.
- `B`, `C`, `D` are the carries 0, 1, 2 on their way left: on digit `d` with
  carry `c` the machine writes `(3 d + c) mod 2` and goes on with carry
  `(3 d + c) / 2` (`carry_table`). On the blank left of the number `C` writes
  digit 1 and turns right in `E`, and `D` writes digit 0 and goes on in `C`.
- `E` walks right over the digits and at the blank steps left in `A`.
- `A` on a blank halts: the number has no digit, `m = 0` and `n = 1`.

## The entry `(B, blank)` is never read

The table has `0RE` there: a carry of 0 at the blank left of the number turns
right and writes nothing. No run from a start of the theorem gets to it. The
top digit of a numeral without leading zeros is 1, the carry out of it is
`(3 + c) / 2 ≥ 1`, and `A` hands the rest of the number to `C`, never to `B`.
So everything below is proved for any table `M` with `Agrees M`, which is the
table of `machine` except perhaps at `(B, blank)`, and
`halts_iff_collatz_of_agrees` is the theorem for all of them.

## The proof

`bits m` is the list of digits of `m`, lowest first, and `Tape.atL` keeps the
cells left of the head nearest first, so the single form of the value `m + 1`
is

    F m zl zr = [A] on the first cell of  bits m ++ Z^zl,  with  Z^zr  to its right.

`carry_sweep` is the tripling: from carry `c` on the lowest digit of `k`, with
`k` and `c` not both 0, the machine reaches `E` just right of the digits of
`3 k + c`. It is one strong induction on `k` that follows the machine and the
arithmetic together. The digits already written, `W`, are carried along
because `E` has to walk back over them, and at the top `C` leaves its digit
behind it.

`F_odd`, `F_even` and `F_zero` are the three cases, `Rep` relates `m + 1` to
`F m zl zr`, and the theorem is `Utmost.halts_iff_of_simulation` for `T`
against the machine, then `M7N2.reaches_one_iff` for `T` against the `3x+1`
map itself.

The head starts on the last digit of the input, not on its first cell, so the
start tape is `Tape.atL (bits (n - 1)) []` and not a `Tape.ofList`:
`startTape`, with `value_bits`, `bits_digits` and `bits_last` saying that
`bits m` is the binary numeral of `m` without leading zeros.
-/

namespace Decidability.Collatz.M5N3

open Utmost
open List (replicate)
open Decidability.Collatz.M7N2 (ReachesPos step_atL_any_right T collatz reaches_one_iff)

/-- Standard-format TM (5, 3): `---0LC0LA_0RE1LB2LC_2RE2LB1LD_1LC1LC2LD_0LA1RE2RE` -/
def machine : Utmost.TM 5 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 0, 2 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨4, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨2, by omega⟩ .R ⟨4, by omega⟩
  | 2, 1 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 2, 2 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 2 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | 4, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 4, 1 => .step ⟨1, by omega⟩ .R ⟨4, by omega⟩
  | 4, 2 => .step ⟨2, by omega⟩ .R ⟨4, by omega⟩
  | _, _ => .halt

/-! ## Symbols, states and the table -/

/-- A blank cell. -/
abbrev Z : Fin 3 := 0
/-- The binary digit 0. -/
abbrev d0 : Fin 3 := 1
/-- The binary digit 1. -/
abbrev d1 : Fin 3 := 2

abbrev qA : Fin 5 := 0
abbrev qB : Fin 5 := 1
abbrev qC : Fin 5 := 2
abbrev qD : Fin 5 := 3
abbrev qE : Fin 5 := 4

/-- The symbol of a binary digit. -/
def dig (b : Nat) : Fin 3 := if b = 0 then d0 else d1

/-- A digit and not a blank. -/
def isDigit (a : Fin 3) : Bool := decide (a ≠ Z)

theorem isDigit_dig (b : Nat) : isDigit (dig b) = true := by
  unfold dig
  split <;> rfl

theorem dig_ne_blank (b : Nat) : dig b ≠ Z := of_decide_eq_true (isDigit_dig b)

/-- The state that takes the carry `c` to the left. -/
def carry : Nat → Fin 5
  | 0 => qB
  | 1 => qC
  | _ => qD

/-- The six entries of `B`, `C`, `D` on a digit: with carry `c` on digit `d`
    the machine writes `(3 d + c) mod 2` and goes on with `(3 d + c) / 2`. -/
theorem carry_table : ∀ d, d < 2 → ∀ c, c < 3 →
    machine.trans (carry c) (dig d) =
      .step (dig ((3 * d + c) % 2)) .L (carry ((3 * d + c) / 2)) := by
  decide

/-- The two entries of `E` on a digit: it steps right and leaves the digit. -/
theorem walk_table : ∀ a : Fin 3, isDigit a = true →
    machine.trans qE a = .step a .R qE := by
  decide

/-- `M` has the table of `machine`, except perhaps at `(B, blank)`. -/
def Agrees (M : TM 5 3) : Prop :=
  ∀ (q : Fin 5) (s : Fin 3), q ≠ qB ∨ s ≠ Z → M.trans q s = machine.trans q s

theorem agrees_machine : Agrees machine := fun _ _ _ => rfl

section Table

variable {M : TM 5 3} (hM : Agrees M)
include hM

theorem tA0 : M.trans qA Z = .halt := hM qA Z (Or.inl (by decide))
theorem tA1 : M.trans qA d0 = .step Z .L qC := hM qA d0 (Or.inl (by decide))
theorem tA2 : M.trans qA d1 = .step Z .L qA := hM qA d1 (Or.inl (by decide))
theorem tC0 : M.trans qC Z = .step d1 .R qE := hM qC Z (Or.inl (by decide))
theorem tD0 : M.trans qD Z = .step d0 .L qC := hM qD Z (Or.inl (by decide))
theorem tE0 : M.trans qE Z = .step Z .L qA := hM qE Z (Or.inl (by decide))

theorem carry_trans (d : Nat) (hd : d < 2) (c : Nat) (hc : c < 3) :
    M.trans (carry c) (dig d) =
      .step (dig ((3 * d + c) % 2)) .L (carry ((3 * d + c) / 2)) :=
  (hM _ _ (Or.inr (dig_ne_blank d))).trans (carry_table d hd c hc)

theorem walk_trans (a : Fin 3) (ha : isDigit a = true) : M.trans qE a = .step a .R qE :=
  (hM qE a (Or.inl (by decide))).trans (walk_table a ha)

theorem loopsE (a : Fin 3) (ha : isDigit a = true) : M.loops .R qE a = true := by
  unfold TM.loops
  rw [walk_trans hM a ha]
  rfl

theorem writeE (a : Fin 3) (ha : isDigit a = true) : M.write qE a = a := by
  unfold TM.write
  rw [walk_trans hM a ha]

end Table

/-! ## Steps from a cell that may lie past the written tape -/

section Generic

variable {m n : Nat} [NeZero n]

/-- A step to the left from the first cell of `L`, written out or not. -/
theorem step_atL_any_left (M : TM m n) {q q' : Fin m} {w : Fin n} (L R : List (Fin n))
    (h : M.trans q (L.headD (blank n)) = .step w .L q') :
    step M (.running q (Tape.atL L R)) = .running q' (Tape.atL L.tail (w :: R)) := by
  cases L with
  | nil =>
    have h' : M.trans q (blank n) = .step w .L q' := h
    simp [step, Tape.atL, h', Tape.move, Tape.moveLeft]
  | cons a L => exact step_atL_left M h L R

/-- A halt on the first cell of `L`, written out or not. -/
theorem step_atL_any_halt (M : TM m n) {q : Fin m} (L R : List (Fin n))
    (h : M.trans q (L.headD (blank n)) = .halt) :
    (step M (.running q (Tape.atL L R))).isHalted = true := by
  cases L with
  | nil =>
    have h' : M.trans q (blank n) = .halt := h
    simp [step, Tape.atL, h', Config.isHalted]
  | cons a L => exact step_atL_halt M h L R

end Generic

/-- A run of `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 3) := replicate k Z

theorem headD_zeros (k : Nat) : (zeros k).headD (blank 3) = Z := by cases k <;> rfl

theorem tail_zeros (k : Nat) : (zeros k).tail = zeros (k - 1) := by cases k <;> rfl

/-! ## Binary numerals -/

/-- `bits` with fuel: at most `f` digits of `m`, lowest first. -/
def bitsFuel : Nat → Nat → List (Fin 3)
  | 0, _ => []
  | f + 1, m => if m = 0 then [] else dig (m % 2) :: bitsFuel f (m / 2)

/-- The digits of `m` in binary, lowest first, as symbols; no digit for 0. -/
def bits (m : Nat) : List (Fin 3) := bitsFuel m m

/-- Fuel that is at least the number is enough. -/
theorem bitsFuel_eq : ∀ (f f' m : Nat), m ≤ f → m ≤ f' → bitsFuel f m = bitsFuel f' m := by
  intro f
  induction f with
  | zero =>
    intro f' m h _
    obtain rfl : m = 0 := by omega
    cases f' <;> rfl
  | succ f ih =>
    intro f' m h h'
    cases f' with
    | zero =>
      obtain rfl : m = 0 := by omega
      rfl
    | succ f' =>
      by_cases hm : m = 0
      · subst hm; rfl
      · show (if m = 0 then [] else dig (m % 2) :: bitsFuel f (m / 2)) =
          (if m = 0 then [] else dig (m % 2) :: bitsFuel f' (m / 2))
        rw [if_neg hm, if_neg hm, ih f' (m / 2) (by omega) (by omega)]

/-- The lowest digit of a positive number, then the digits of its half. -/
theorem bits_pos {m : Nat} (h : 0 < m) : bits m = dig (m % 2) :: bits (m / 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  show (if j + 1 = 0 then [] else dig ((j + 1) % 2) :: bitsFuel j ((j + 1) / 2)) = _
  rw [if_neg (by omega), bitsFuel_eq j ((j + 1) / 2) ((j + 1) / 2) (by omega) (Nat.le_refl _)]
  rfl

/-- The number a list of digit symbols stands for, lowest digit first. -/
def value : List (Fin 3) → Nat
  | [] => 0
  | a :: l => (a.val - 1) + 2 * value l

theorem val_dig (b : Nat) (h : b < 2) : (dig b).val - 1 = b := by
  unfold dig
  split
  · next h0 => rw [h0]; rfl
  · next h0 =>
    obtain rfl : b = 1 := by omega
    rfl

/-- `bits m` is a numeral of `m`. -/
theorem value_bits (m : Nat) : value (bits m) = m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases hm : m = 0
    · subst hm; rfl
    · rw [bits_pos (by omega)]
      show (dig (m % 2)).val - 1 + 2 * value (bits (m / 2)) = m
      rw [ih (m / 2) (by omega), val_dig _ (by omega)]
      omega

/-- `bits m` has digits only, no blank. -/
theorem bits_digits (m : Nat) : (bits m).all isDigit = true := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases hm : m = 0
    · subst hm; rfl
    · rw [bits_pos (by omega)]
      exact all_cons_of (isDigit_dig _) (ih (m / 2) (by omega))

/-- `bits m` has no leading zero: its highest digit is 1. -/
theorem bits_last (m : Nat) (h : 0 < m) : ∃ l, bits m = l ++ [d1] := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases h1 : m = 1
    · subst h1; exact ⟨[], rfl⟩
    · obtain ⟨l, hl⟩ := ih (m / 2) (by omega) (by omega)
      exact ⟨dig (m % 2) :: l, by rw [bits_pos h, hl]; rfl⟩

section Machine

variable {M : TM 5 3} (hM : Agrees M)
include hM

/-! ## The walk right and the carry sweep -/

/-- `E` walks right over digits. -/
theorem walkE (W : List (Fin 3)) (hW : W.all isDigit = true) (L R : List (Fin 3)) :
    Reaches M (.running qE (Tape.atR L (W ++ R)))
      (.running qE (Tape.atR (W.reverse ++ L) R)) := by
  have h := Reaches.sweepR M qE W (all_imp hW (loopsE hM)) L R
  rw [map_eq_self_of_all (all_reverse_of hW) (writeE hM)] at h
  exact h

/-- The tripling. A carry `c` arrives on the lowest digit of `k`, with the
    digits `W` already written to its right (highest first) and blanks left of
    the number. The machine reaches `E` right of all the digits, and the
    number is now `3 k + c` below what `W` holds. The case `k = 0`, `c = 0`,
    a carry of 0 at the blank, is the entry `(B, blank)` and is left out. -/
theorem carry_sweep (k : Nat) : ∀ (c : Nat), c < 3 → 0 < k + c →
    ∀ (zl : Nat) (W R : List (Fin 3)), W.all isDigit = true →
    ∃ zl', Reaches M (.running (carry c) (Tape.atL (bits k ++ zeros zl) (W ++ R)))
      (.running qE (Tape.atR (W.reverse ++ (bits (3 * k + c) ++ zeros zl')) R)) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro c hc hkc zl W R hW
    by_cases hk : k = 0
    · -- the blank left of the number
      subst hk
      have hc2 : c = 1 ∨ c = 2 := by omega
      rcases hc2 with rfl | rfl
      · -- `C` writes digit 1 and turns right
        have hC : M.trans qC ((zeros zl).headD (blank 3)) = .step d1 .R qE := by
          rw [headD_zeros]; exact tC0 hM
        refine ⟨zl - 1, ?_⟩
        show Reaches M (.running qC (Tape.atL (zeros zl) (W ++ R)))
          (.running qE (Tape.atR (W.reverse ++ (d1 :: zeros (zl - 1))) R))
        refine (Reaches.of_step (step_atL_any_right M (zeros zl) _ hC)).trans ?_
        rw [tail_zeros]
        exact walkE hM W hW _ _
      · -- `D` writes digit 0 and goes on in `C`
        have hD : M.trans qD ((zeros zl).headD (blank 3)) = .step d0 .L qC := by
          rw [headD_zeros]; exact tD0 hM
        have hC : M.trans qC ((zeros (zl - 1)).headD (blank 3)) = .step d1 .R qE := by
          rw [headD_zeros]; exact tC0 hM
        refine ⟨zl - 1 - 1, ?_⟩
        show Reaches M (.running qD (Tape.atL (zeros zl) (W ++ R)))
          (.running qE (Tape.atR (W.reverse ++ (d0 :: d1 :: zeros (zl - 1 - 1))) R))
        refine (Reaches.of_step (step_atL_any_left M (zeros zl) _ hD)).trans ?_
        rw [tail_zeros]
        refine (Reaches.of_step (step_atL_any_right M (zeros (zl - 1)) _ hC)).trans ?_
        rw [tail_zeros]
        have h := walkE hM (d0 :: W) (all_cons_of rfl hW) (d1 :: zeros (zl - 1 - 1)) R
        rw [List.reverse_cons, List.append_assoc] at h
        exact h
    · -- a digit: one entry of the table, then the rest of the number
      have hd : k % 2 < 2 := by omega
      have hc' : (3 * (k % 2) + c) / 2 < 3 := by omega
      have hkc' : 0 < k / 2 + (3 * (k % 2) + c) / 2 := by omega
      obtain ⟨zl', h⟩ := ih (k / 2) (by omega) _ hc' hkc' zl
        (dig ((3 * (k % 2) + c) % 2) :: W) R (all_cons_of (isDigit_dig _) hW)
      refine ⟨zl', ?_⟩
      have e1 : (3 * k + c) % 2 = (3 * (k % 2) + c) % 2 := by omega
      have e2 : (3 * k + c) / 2 = 3 * (k / 2) + (3 * (k % 2) + c) / 2 := by omega
      rw [bits_pos (by omega : 0 < k), bits_pos (by omega : 0 < 3 * k + c), e1, e2]
      refine (Reaches.atL_left M (carry_trans hM _ hd _ hc) _ _).trans ?_
      rw [List.reverse_cons, List.append_assoc] at h
      exact h

/-! ## The form and its three cases -/

omit hM in
/-- `[A]` on the last digit of `m`, between written blanks: the value `m + 1`. -/
def F (m zl zr : Nat) : Config 5 3 :=
  .running qA (Tape.atL (bits m ++ zeros zl) (zeros zr))

/-- `m` odd: `A` erases the last digit, and that is `(m - 1) / 2`. -/
theorem F_odd (m zl zr : Nat) (h : m % 2 = 1) :
    ReachesPos M (F m zl zr) (F (m / 2) zl (zr + 1)) := by
  unfold F
  rw [bits_pos (by omega), h]
  exact ReachesPos.of_step (step_atL_left M (tA2 hM) _ _) (Reaches.refl _ _)

/-- `m = 2 k` with `k ≥ 1`: `A` erases the last digit, the carry 1 triples the
    rest, and `E` comes back: `3 k + 1`. -/
theorem F_even (k zl zr : Nat) (hk : 0 < k) :
    ∃ zl', ReachesPos M (F (2 * k) zl zr) (F (3 * k + 1) zl' (zr + 1)) := by
  obtain ⟨zl', h⟩ := carry_sweep hM k 1 (by decide) (by omega) zl [] (Z :: zeros zr) rfl
  refine ⟨zl', ?_⟩
  unfold F
  rw [bits_pos (by omega), show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]
  refine ReachesPos.of_step (step_atL_left M (tA1 hM) _ _) ?_
  refine Reaches.trans h ?_
  exact Reaches.atR_left M (tE0 hM) _ _

/-- `m = 0`: `A` is on a blank and halts. -/
theorem F_zero (zl zr : Nat) : Halts M (F 0 zl zr) :=
  ⟨1, step_atL_any_halt M (zeros zl) (zeros zr) (by rw [headD_zeros]; exact tA0 hM)⟩

/-! ## The simulation -/

omit hM in
/-- A value and the configurations that hold it. -/
inductive Rep : Nat → Config 5 3 → Prop
  | mk (m zl zr : Nat) : Rep (m + 1) (F m zl zr)

omit hM in
theorem Rep.running {v : Nat} {c : Config 5 3} (h : Rep v c) : c.isHalted = false := by
  cases h; rfl

/-- A configuration that holds 1 halts. -/
theorem Rep.halts_one {v : Nat} {c : Config 5 3} (h : Rep v c) (hv : v = 1) :
    Halts M c := by
  cases h with
  | mk m zl zr =>
    obtain rfl : m = 0 := by omega
    exact F_zero hM zl zr

/-- One step of `T` is a positive number of steps of the machine. -/
theorem rep_step (v : Nat) (c : Config 5 3) (h : Rep v c) (hv : v ≠ 1) :
    ∃ c', ReachesPos M c c' ∧ Rep (T v) c' := by
  cases h with
  | mk m zl zr =>
    by_cases ho : m % 2 = 1
    · refine ⟨_, F_odd hM m zl zr ho, ?_⟩
      have hT : T (m + 1) = m / 2 + 1 := by unfold T; rw [if_pos (by omega)]; omega
      rw [hT]
      exact Rep.mk _ _ _
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      obtain ⟨zl', h⟩ := F_even hM k zl zr (by omega)
      refine ⟨_, h, ?_⟩
      have hT : T (2 * k + 1) = 3 * k + 1 + 1 := by unfold T; rw [if_neg (by omega)]; omega
      rw [hT]
      exact Rep.mk _ _ _

/-- The machine halts from a configuration that holds `v` exactly when the
    `T`-orbit of `v` reaches 1. -/
theorem halts_iff_of_rep (v : Nat) (c : Config 5 3) (h : Rep v c) :
    Halts M c ↔ ∃ k, iter T k v = 1 := by
  rw [halts_iff_iter]
  have key := halts_iff_of_simulation T (step M) (fun a => decide (a = 1)) Config.isHalted
    Rep (isHalted_step M) ?_ ?_ ?_ h
  · rw [key]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, of_decide_eq_true hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, decide_eq_true hk⟩
  · intro a b hr ha
    exact (halts_iff_iter M _).mp (hr.halts_one hM (of_decide_eq_true ha))
  · intro a b hr hb
    rw [hr.running] at hb
    exact absurd hb Bool.false_ne_true
  · intro a b hr ha
    have ha1 : a ≠ 1 := of_decide_eq_false ha
    obtain ⟨c', hc', hr'⟩ := rep_step hM a b hr ha1
    obtain ⟨k, hk, hc⟩ := hc'.iter
    exact ⟨k, hk, hc ▸ hr'⟩

end Machine

/-! ## The start and the theorem -/

/-- The start for `n`: `n - 1` in binary on a blank tape, most significant
    digit on the left, and the head on the last digit. For `n = 1` it is the
    blank tape. -/
def startTape (n : Nat) : Tape 3 := Tape.atL (bits (n - 1)) []

theorem startTape_one : startTape 1 = Tape.blank := rfl

/-- Started in `A` on the last digit of `n - 1` in binary, a machine with this
    table off `(B, blank)` halts exactly when the orbit of `n` under `T`
    reaches 1. -/
theorem halts_iff_of_agrees {M : TM 5 3} (hM : Agrees M) (n : Nat) (h : 1 ≤ n) :
    HaltsFrom M qA (startTape n) ↔ ∃ k, iter T k n = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (.running qA (startTape (m + 1)) : Config 5 3) = F m 0 0 := by
    show Config.running qA (Tape.atL (bits m) []) = .running qA (Tape.atL (bits m ++ []) [])
    rw [List.append_nil]
  show Halts M (.running qA (startTape (m + 1))) ↔ _
  rw [e]
  exact halts_iff_of_rep hM _ _ (Rep.mk m 0 0)

/-- The theorem below for every table that agrees with `machine` off the
    entry `(B, blank)`: that entry is free. -/
theorem halts_iff_collatz_of_agrees {M : TM 5 3} (hM : Agrees M) (n : Nat) (h : 1 ≤ n) :
    HaltsFrom M qA (startTape n) ↔ ∃ k, iter collatz k n = 1 :=
  (halts_iff_of_agrees hM n h).trans (reaches_one_iff n h)

/-- **The halting problem of this machine on binary inputs is the `3x+1`
    problem.** Started in state `A` on the last digit of `n - 1` written in
    binary on a blank tape (digits `d0`, `d1`, most significant on the left,
    no leading zeros; the blank tape for `n = 1`), it halts exactly when the
    `3x+1` orbit of `n ≥ 1` reaches 1. The start is `HaltsFrom` on
    `startTape n = Tape.atL (bits (n - 1)) []`, the zipper with the head on
    the lowest digit and the other digits to its left; it is not a
    `Tape.ofList`, which would put the head on the leftmost cell. -/
theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
    HaltsFrom machine qA (startTape n) ↔ ∃ k, iter collatz k n = 1 :=
  halts_iff_collatz_of_agrees agrees_machine n h

/-! ## Runs the kernel evaluates -/

/-- The run from the start for `n` halts at step `s` and not before. -/
def haltsAtStep (n s : Nat) : Bool :=
  !(run machine (s - 1) (.running qA (startTape n))).isHalted &&
    (run machine s (.running qA (startTape n))).isHalted

/-- The start for 27: `26 = 11010` in binary, the head on the last digit. -/
example : startTape 27 = ⟨[d1, d0, d1, d1], d0, []⟩ := by decide +kernel

/-- Steps to the halt, the halting step included, for `n = 1, …, 9` and 27. -/
example : [(1, 1), (2, 2), (3, 18), (4, 3), (5, 11), (6, 19), (7, 56), (8, 4), (9, 66),
    (27, 795)].all (fun p => haltsAtStep p.1 p.2) = true := by
  decide +kernel

end Decidability.Collatz.M5N3
