import Decidability.Collatz.M7N2

/-!
# Ternary halving: what the small `3x+1` machines share

The machines of `M4N4.lean`, `M2N8.lean` and `M3N7.lean` hold `n - 1` in
ternary, most significant digit on the left, and one round of each is one
step of the shortcut map `T` on `n`. With `v = n - 1`:

- `v` even: `T n - 1 = 3 (v / 2) + 1`, halve and append the digit 1;
- `v` odd: `T n - 1 = (v - 1) / 2`, halve and drop the remainder.

In base 3 a sweep from the most significant digit halves a number with the
remainder in the state: on digit `d` with remainder `r` the output digit is
`(3 r + d) / 2` and the new remainder `(3 r + d) % 2`.

## Contents

- `val`: the value of a list of digits (`Fin 3`), most significant first;
  `NoLead`: no leading zero; `digits`: the digits of a number, computable by
  structural recursion on a fuel so that the kernel evaluates it.
- `hd`, `hr`, `halve`, `rem`: the halving transducer, and `valAcc_halve`, the
  identity `2 * valAcc a (halve r ds) + rem r ds = valAcc (2 a + r) ds`. At
  `a = 0, r = 0` it says `halve 0 ds` is `val ds / 2` with remainder
  `rem 0 ds`; at `a = 0, r = 1` it is the same for `1 :: ds`, which is how a
  machine that erases a leading 1 starts its sweep.
- `next r H`: the digits after a round whose halved list is `H` and whose
  remainder is `r`, and `val_next`: its value is `T (v + 1) - 1`.
- `sweep`, `walkL`: a machine whose table is the transducer on some coding of
  the digits performs `halve` in one sweep to the right; a state that walks
  left over one coding leaves another.
- `halts_iff_of_rounds`: `Utmost.halts_iff_of_simulation` for `T`, stated for
  a relation `Rep` between values and configurations.
-/

namespace Decidability.Collatz.Ternary

open Utmost
open List (replicate)
open Decidability.Collatz.M7N2 (T ReachesPos)

/-! ## Digit lists and their value -/

/-- The value of the digits `ds` read after the number `a`. -/
def valAcc (a : Nat) : List (Fin 3) → Nat
  | [] => a
  | d :: ds => valAcc (3 * a + d.val) ds

/-- The value of a list of ternary digits, most significant first. -/
def val (ds : List (Fin 3)) : Nat := valAcc 0 ds

theorem valAcc_append (a : Nat) (ds : List (Fin 3)) (d : Fin 3) :
    valAcc a (ds ++ [d]) = 3 * valAcc a ds + d.val := by
  induction ds generalizing a with
  | nil => rfl
  | cons e ds ih => exact ih _

theorem val_append (ds : List (Fin 3)) (d : Fin 3) : val (ds ++ [d]) = 3 * val ds + d.val :=
  valAcc_append 0 ds d

theorem le_valAcc (a : Nat) (ds : List (Fin 3)) : a ≤ valAcc a ds := by
  induction ds generalizing a with
  | nil => exact Nat.le_refl a
  | cons d ds ih => exact Nat.le_trans (by omega) (ih (3 * a + d.val))

theorem fin2_cases : ∀ r : Fin 2, r = 0 ∨ r = 1 := by decide

theorem fin3_cases : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide

/-- No leading zero. -/
def NoLead : List (Fin 3) → Prop
  | [] => True
  | d :: _ => d ≠ 0

theorem NoLead.append {ds : List (Fin 3)} (h : NoLead ds) {d : Fin 3} (hd : d ≠ 0) :
    NoLead (ds ++ [d]) := by
  cases ds with
  | nil => exact hd
  | cons e ds => exact h

/-- A list without a leading zero whose value is zero is empty. -/
theorem eq_nil_of_val_eq_zero {ds : List (Fin 3)} (h : NoLead ds) (hv : val ds = 0) : ds = [] := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    have h1 : 3 * 0 + d.val ≤ val (d :: ds) := le_valAcc _ ds
    have h2 : d.val = 0 := by omega
    exact absurd (Fin.ext h2) h

/-- Every digit is zero. -/
def allZero (ds : List (Fin 3)) : Bool := ds.all (fun d => d == 0)

theorem val_eq_zero_of_allZero {ds : List (Fin 3)} (h : allZero ds = true) : val ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h' : (d == 0) = true ∧ allZero ds = true := by
      have : ((d == 0) && allZero ds) = true := h
      rwa [Bool.and_eq_true] at this
    have hd : d = 0 := eq_of_beq h'.1
    subst hd
    exact ih h'.2

theorem allZero_of_val_eq_zero {ds : List (Fin 3)} (h : val ds = 0) : allZero ds = true := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h1 : 3 * 0 + d.val ≤ val (d :: ds) := le_valAcc _ ds
    have h2 : d.val = 0 := by omega
    have hd : d = 0 := Fin.ext h2
    subst hd
    show ((0 : Fin 3) == 0 && allZero ds) = true
    rw [ih h]
    rfl

/-! ## The digits of a number -/

/-- The digits of `v`, most significant first, by division with a fuel. -/
def digitsFuel : Nat → Nat → List (Fin 3)
  | 0, _ => []
  | fuel + 1, v =>
    if v = 0 then [] else digitsFuel fuel (v / 3) ++ [⟨v % 3, Nat.mod_lt v (by decide)⟩]

/-- The ternary digits of `v`, most significant first, with no leading zero;
    the empty list for zero. -/
def digits (v : Nat) : List (Fin 3) := digitsFuel v v

theorem val_digitsFuel (fuel v : Nat) (h : v ≤ fuel) : val (digitsFuel fuel v) = v := by
  induction fuel generalizing v with
  | zero =>
    have h0 : v = 0 := by omega
    subst h0
    rfl
  | succ fuel ih =>
    by_cases h0 : v = 0
    · subst h0
      rfl
    · show val (if v = 0 then [] else _) = v
      rw [if_neg h0, val_append, ih (v / 3) (by omega)]
      show 3 * (v / 3) + v % 3 = v
      omega

theorem noLead_digitsFuel (fuel v : Nat) (h : v ≤ fuel) : NoLead (digitsFuel fuel v) := by
  induction fuel generalizing v with
  | zero => trivial
  | succ fuel ih =>
    by_cases h0 : v = 0
    · subst h0
      trivial
    · show NoLead (if v = 0 then [] else _)
      rw [if_neg h0]
      have hrec := ih (v / 3) (by omega)
      have hval := val_digitsFuel fuel (v / 3) (by omega)
      cases hq : digitsFuel fuel (v / 3) with
      | nil =>
        rw [hq] at hval
        have hv3 : 0 = v / 3 := hval
        show (⟨v % 3, _⟩ : Fin 3) ≠ 0
        intro hc
        have hm : v % 3 = 0 := congrArg Fin.val hc
        omega
      | cons e es =>
        rw [hq] at hrec
        exact hrec

theorem val_digits (v : Nat) : val (digits v) = v := val_digitsFuel v v (Nat.le_refl v)

theorem noLead_digits (v : Nat) : NoLead (digits v) := noLead_digitsFuel v v (Nat.le_refl v)

/-! ## Halving -/

/-- The output digit on input digit `d` with remainder `r`. -/
def hd (r : Fin 2) (d : Fin 3) : Fin 3 := ⟨(3 * r.val + d.val) / 2, by omega⟩

/-- The remainder after input digit `d` with remainder `r`. -/
def hr (r : Fin 2) (d : Fin 3) : Fin 2 := ⟨(3 * r.val + d.val) % 2, by omega⟩

theorem hd_hr (r : Fin 2) (d : Fin 3) : 2 * (hd r d).val + (hr r d).val = 3 * r.val + d.val := by
  show 2 * ((3 * r.val + d.val) / 2) + (3 * r.val + d.val) % 2 = _
  omega

/-- The digits of the half, started with remainder `r`. -/
def halve : Fin 2 → List (Fin 3) → List (Fin 3)
  | _, [] => []
  | r, d :: ds => hd r d :: halve (hr r d) ds

/-- The remainder left by the halving, started with remainder `r`. -/
def rem : Fin 2 → List (Fin 3) → Fin 2
  | r, [] => r
  | r, d :: ds => rem (hr r d) ds

/-- Halving, with a number `a` already read and a remainder `r` in hand. -/
theorem valAcc_halve (a : Nat) (r : Fin 2) (ds : List (Fin 3)) :
    2 * valAcc a (halve r ds) + (rem r ds).val = valAcc (2 * a + r.val) ds := by
  induction ds generalizing a r with
  | nil => rfl
  | cons d ds ih =>
    show 2 * valAcc (3 * a + (hd r d).val) (halve (hr r d) ds) + (rem (hr r d) ds).val =
      valAcc (3 * (2 * a + r.val) + d.val) ds
    rw [ih]
    congr 1
    have := hd_hr r d
    omega

/-- `halve 0 ds` is half of `ds`, with remainder `rem 0 ds`. -/
theorem val_halve (ds : List (Fin 3)) : val ds = 2 * val (halve 0 ds) + (rem 0 ds).val :=
  (valAcc_halve 0 0 ds).symm

/-- `halve 1 ds` is half of `1 :: ds`, with remainder `rem 1 ds`. -/
theorem val_one_cons (ds : List (Fin 3)) :
    val (1 :: ds) = 2 * val (halve 1 ds) + (rem 1 ds).val :=
  (valAcc_halve 0 1 ds).symm

/-- Half of `2 :: ds` is `1 :: halve 0 ds`, with remainder `rem 0 ds`. -/
theorem val_two_cons (ds : List (Fin 3)) :
    val (2 :: ds) = 2 * val (1 :: halve 0 ds) + (rem 0 ds).val :=
  (valAcc_halve 1 0 ds).symm

/-- After a leading 1 the first output digit is not zero. -/
theorem noLead_halve_one (ds : List (Fin 3)) : NoLead (halve 1 ds) := by
  cases ds with
  | nil => trivial
  | cons d ds =>
    show hd 1 d ≠ 0
    revert d
    decide

/-! ## The digits after a round -/

/-- The digits after a round: the halved list `H`, with a digit 1 appended
    when the remainder is 0. -/
def next (r : Fin 2) (H : List (Fin 3)) : List (Fin 3) := if r = 0 then H ++ [1] else H

theorem NoLead.next {H : List (Fin 3)} (h : NoLead H) (r : Fin 2) : NoLead (next r H) := by
  rcases fin2_cases r with rfl | rfl
  · exact h.append (by decide)
  · exact h

/-- One round is one step of `T` on the value plus one. -/
theorem val_next {v : Nat} {r : Fin 2} {H : List (Fin 3)} (hv : v = 2 * val H + r.val) :
    val (next r H) + 1 = T (v + 1) := by
  rcases fin2_cases r with rfl | rfl
  · have hv' : v = 2 * val H := hv
    show val (H ++ [1]) + 1 = _
    rw [val_append]
    show 3 * val H + 1 + 1 = _
    unfold T
    rw [if_neg (by omega)]
    omega
  · have hv' : v = 2 * val H + 1 := hv
    show val H + 1 = _
    unfold T
    rw [if_pos (by omega)]
    omega

/-! ## Machines that halve -/

section Machine

variable {m n : Nat} [NeZero n]

theorem headD_blanks (k : Nat) : (replicate k (blank n)).headD (blank n) = blank n := by
  cases k <;> rfl

theorem tail_replicate {α : Type} (k : Nat) (a : α) :
    (replicate k a).tail = replicate (k - 1) a := by
  cases k <;> rfl

theorem ofList_eq_atR (xs : List (Fin n)) : Tape.ofList xs = Tape.atR [] xs := by
  cases xs <;> rfl

/-- A machine whose states `st 0`, `st 1` read a digit coded by `sym`, write
    the halved digit coded by `out` and move right with the new remainder
    halves a whole number in one sweep. -/
theorem sweep (M : TM m n) (st : Fin 2 → Fin m) (sym out : Fin 3 → Fin n)
    (h : ∀ r d, M.trans (st r) (sym d) = .step (out (hd r d)) .R (st (hr r d)))
    (ds : List (Fin 3)) : ∀ (r : Fin 2) (L R : List (Fin n)),
    Reaches M (.running (st r) (Tape.atR L (ds.map sym ++ R)))
      (.running (st (rem r ds)) (Tape.atR ((halve r ds).reverse.map out ++ L) R)) := by
  induction ds with
  | nil => intro r L R; exact Reaches.refl _ _
  | cons d ds ih =>
    intro r L R
    refine (Reaches.atR_right M (h r d) L (ds.map sym ++ R)).trans ?_
    have h2 := ih (hr r d) (out (hd r d) :: L) R
    have e : (halve r (d :: ds)).reverse.map out ++ L =
        (halve (hr r d) ds).reverse.map out ++ out (hd r d) :: L := by
      show (hd r d :: halve (hr r d) ds).reverse.map out ++ L = _
      simp
    rw [e]
    exact h2

/-- A state that walks left, reading the coding `src` and leaving `dst`. -/
theorem walkL (M : TM m n) (q : Fin m) (src dst : Fin 3 → Fin n)
    (h : ∀ d, M.trans q (src d) = .step (dst d) .L q)
    (ds : List (Fin 3)) : ∀ (L R : List (Fin n)),
    Reaches M (.running q (Tape.atL (ds.reverse.map src ++ L) R))
      (.running q (Tape.atL L (ds.map dst ++ R))) := by
  induction ds with
  | nil => intro L R; exact Reaches.refl _ _
  | cons d ds ih =>
    intro L R
    have e : (d :: ds).reverse.map src ++ L = ds.reverse.map src ++ src d :: L := by simp
    rw [e]
    refine (ih (src d :: L) R).trans ?_
    exact Reaches.atL_left M (h d) L (ds.map dst ++ R)

/-- Halting equivalence from rounds: `Rep v c` says that `c` holds the value
    `v`. If a configuration that holds 1 halts, a halted configuration holds
    only 1, and from a configuration that holds `v ≠ 1` the machine reaches
    one that holds `T v` in at least one step, then the machine halts from a
    configuration that holds `v` exactly when the `T`-orbit of `v` reaches 1. -/
theorem halts_iff_of_rounds (M : TM m n) (Rep : Nat → Config m n → Prop)
    (hone : ∀ c, Rep 1 c → Halts M c)
    (hhalted : ∀ v c, Rep v c → c.isHalted = true → v = 1)
    (hstep : ∀ v c, Rep v c → v ≠ 1 → ∃ c', ReachesPos M c c' ∧ Rep (T v) c')
    {v : Nat} {c : Config m n} (h : Rep v c) :
    Halts M c ↔ ∃ k, iter T k v = 1 := by
  rw [halts_iff_iter]
  have key := halts_iff_of_simulation T (step M) (fun a => decide (a = 1)) Config.isHalted
    Rep (isHalted_step M) ?_ ?_ ?_ h
  · rw [key]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, of_decide_eq_true hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, decide_eq_true hk⟩
  · intro a b hr ha
    have ha1 : a = 1 := of_decide_eq_true ha
    subst ha1
    exact (halts_iff_iter M _).mp (hone b hr)
  · intro a b hr hb
    exact ⟨0, decide_eq_true (hhalted a b hr hb)⟩
  · intro a b hr ha
    have ha1 : a ≠ 1 := of_decide_eq_false ha
    obtain ⟨c', hc', hr'⟩ := hstep a b hr ha1
    obtain ⟨k, hk, hc⟩ := hc'.iter
    exact ⟨k, hk, hc ▸ hr'⟩

end Machine

end Decidability.Collatz.Ternary
