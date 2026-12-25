import Utmost.Sweep
import Utmost.BiTagUniversality

/-!
# What Neary and Woods's four machines share

The machines for `(5, 5)`, `(6, 4)`, `(9, 3)` and `(15, 2)` of Neary and
Woods, "Four small universal Turing machines" (2009), simulate bi-tag systems
with one algorithm and one tape layout (their Definition 3.1 and Equation
(4)). This file has the parts of a proof that do not depend on the machine.

## The layout

A system with data symbols `a_0, …, a_{a-1}` and control symbols
`e_0, …, e_{e-1}`, the last one halting, is written on the tape as a row of
`e * a` entries, read here from the right end, the end nearest the word:

    entry r,              r < a:   the production of the data symbol a_r
    entry a + j * a + i,  i < a:   the production P(e_j, a_i)

The word is to the right of the entries. A machine finds the entry for the
front of the word by counting: the code of `a_i` has a length that singles out
entry `i`, and the code of `e_j`, which has no separator after it, adds the
length that moves the count on by `a + j * a` entries. So one number `r`
names the entry in both cases, and the proof of a cycle does not have to
tell them apart. `entry` is that numbering, `table` the row of entries, and
`table_split` cuts the row at the entry a count reaches.

`runs x mk as` is the shape the entries have on three of the four tapes: runs
of one symbol, each closed by a marker.

## From cycles to halting

`halts_iff_of_cycles` is the step from "one cycle of the machine does one
step of the system" to halting equivalence. It asks for a family of machine
configurations `cfg s w`, where `w` is the word and `s` is whatever else
varies along a run (the number of cells of rubbish left between the entries
and the word, for example), and for three facts about a word in
`BiTag.Normal`: a data symbol at the front is moved to the back; a control
symbol with productions is replaced, with the data symbol behind it, by their
production; and on a halting control symbol the machine halts. An invariant
`Inv s w` may tie `s` to the word.
-/

namespace Utmost

namespace NearyWoods

open List (replicate)

/-! ## Runs closed by a marker -/

section Runs

variable {α β : Type}

/-- Runs of `x` of the given lengths, each closed by one `mk`. -/
def runs (x mk : α) (as : List Nat) : List α := as.flatMap fun a => replicate a x ++ [mk]

theorem runs_nil (x mk : α) : runs x mk [] = [] := rfl

theorem runs_cons (x mk : α) (a : Nat) (as : List Nat) :
    runs x mk (a :: as) = replicate a x ++ mk :: runs x mk as := by
  simp [runs]

theorem runs_append (x mk : α) (as bs : List Nat) :
    runs x mk (as ++ bs) = runs x mk as ++ runs x mk bs := by
  simp [runs]

theorem map_runs (f : α → β) (x mk : α) (as : List Nat) :
    (runs x mk as).map f = runs (f x) (f mk) as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [runs_cons, ih]

theorem all_runs {p : α → Bool} {x mk : α} (hx : p x = true) (hmk : p mk = true)
    (as : List Nat) : (runs x mk as).all p = true := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [runs_cons]
    exact all_append_of (all_replicate_of hx a) (all_cons_of hmk ih)

/-- The reverse of a row of runs: the last run comes first, each after its
    marker. -/
theorem reverse_runs_cons (x mk : α) (a : Nat) (as : List Nat) :
    (runs x mk (a :: as)).reverse = (runs x mk as).reverse ++ mk :: replicate a x := by
  simp [runs_cons]

end Runs

/-! ## The row of entries -/

section Table

variable {α : Type}

/-- The entries `f 0, …, f (r - 1)` one after another. -/
def table (f : Nat → List α) : Nat → List α
  | 0 => []
  | r + 1 => table f r ++ f r

/-- A row of entries cut at entry `r`. -/
theorem table_split (f : Nat → List α) {r n : Nat} (h : r < n) :
    ∃ T, table f n = table f r ++ (f r ++ T) := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero r)
  | succ n ih =>
    by_cases hr : r = n
    · subst hr
      exact ⟨[], by rw [table, List.append_nil]⟩
    · obtain ⟨T, hT⟩ := ih (by omega)
      exact ⟨T ++ f n, by rw [table, hT, List.append_assoc, List.append_assoc]⟩

theorem length_table (f : Nat → List α) (c : Nat) (hf : ∀ r, (f r).length = c) (r : Nat) :
    (table f r).length = c * r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [table, List.length_append, ih, hf, Nat.mul_succ]

theorem all_table {p : α → Bool} (f : Nat → List α) (hf : ∀ r, (f r).all p = true) (r : Nat) :
    (table f r).all p = true := by
  induction r with
  | zero => rfl
  | succ r ih => exact all_append_of ih (hf r)

end Table

/-! ## Numbering the productions -/

section Entries

variable {a e : Nat} (B : BiTag (Fin a) (Fin e))

/-- `P(e_j, a_i)` by number: `none` out of range, and for a halting control
    symbol. -/
def prodAt (j i : Nat) : Option (BiTag.Prod (Fin a) (Fin e)) :=
  if hj : j < e then
    if hi : i < a then (B.prod ⟨j, hj⟩).map fun f => f ⟨i, hi⟩ else none
  else none

theorem prodAt_eq {j : Fin e} {f : Fin a → BiTag.Prod (Fin a) (Fin e)} (h : B.prod j = some f)
    (i : Fin a) : prodAt B j.val i.val = some (f i) := by
  simp [prodAt, h]

variable {β : Type}

/-- Entry `r` of an encoded system: the production of the data symbol `a_r`
    for `r < a`, and `P(e_j, a_i)` for `r = a + j * a + i`. -/
def entry (onData : Nat → β) (onCtl : Option (BiTag.Prod (Fin a) (Fin e)) → β) (r : Nat) : β :=
  if r < a then onData r else onCtl (prodAt B ((r - a) / a) ((r - a) % a))

theorem entry_data (onData : Nat → β) (onCtl : Option (BiTag.Prod (Fin a) (Fin e)) → β)
    (i : Fin a) : entry B onData onCtl i.val = onData i.val := by
  simp [entry]

theorem entry_ctl (onData : Nat → β) (onCtl : Option (BiTag.Prod (Fin a) (Fin e)) → β)
    {j : Fin e} {f : Fin a → BiTag.Prod (Fin a) (Fin e)} (h : B.prod j = some f) (i : Fin a) :
    entry B onData onCtl (a + j.val * a + i.val) = onCtl (some (f i)) := by
  have hi := i.isLt
  have h1 : a + j.val * a + i.val - a = i.val + j.val * a := by omega
  have h2 : (i.val + j.val * a) / a = j.val := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  have h3 : (i.val + j.val * a) % a = i.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have h4 : ¬ (a + j.val * a + i.val < a) := by omega
  simp only [entry, h4, if_false, h1, h2, h3, prodAt_eq B h i]

/-- The entry a control symbol with productions points to is inside the row. -/
theorem entry_ctl_lt {j : Nat} (hj : j + 1 < e) {i : Nat} (hi : i < a) :
    a + j * a + i < e * a := by
  have h := Nat.mul_le_mul_right a (show j + 2 ≤ e by omega)
  rw [Nat.add_mul] at h
  omega

/-- The entry of a data symbol is inside the row, if there is a control
    symbol at all. -/
theorem entry_data_lt (he : 0 < e) {i : Nat} (hi : i < a) : i < e * a := by
  have h := Nat.mul_le_mul_right a (show 1 ≤ e by omega)
  omega

end Entries

/-! ## From cycles to halting -/

/-- A machine whose cycles follow the steps of a bi-tag system in normal form
    halts exactly when the system does. -/
theorem halts_iff_of_cycles {m n a e : Nat} [NeZero n] {σ : Type} (U : TM m n)
    (B : BiTag (Fin a) (Fin e)) (cfg : σ → List (BiTag.Sym (Fin a) (Fin e)) → Config m n)
    (Inv : σ → List (BiTag.Sym (Fin a) (Fin e)) → Prop)
    (hrun : ∀ s w, (cfg s w).isHalted = false)
    (hdata : ∀ s i rest, B.Normal (.a i :: rest) → Inv s (.a i :: rest) →
      ∃ s' k, 0 < k ∧ Inv s' (rest ++ [.a i]) ∧
        iter (step U) k (cfg s (.a i :: rest)) = cfg s' (rest ++ [.a i]))
    (hctl : ∀ s j f i rest, B.Normal (.e j :: .a i :: rest) → Inv s (.e j :: .a i :: rest) →
      B.prod j = some f → ∃ s' k, 0 < k ∧ Inv s' (rest ++ (f i).word) ∧
        iter (step U) k (cfg s (.e j :: .a i :: rest)) = cfg s' (rest ++ (f i).word))
    (hhalt : ∀ s j rest, B.Normal (.e j :: rest) → Inv s (.e j :: rest) → B.prod j = none →
      Halts U (cfg s (.e j :: rest)))
    {s : σ} {w : List (BiTag.Sym (Fin a) (Fin e))} (hw : B.Normal w) (hI : Inv s w) :
    Halts U (cfg s w) ↔ B.Halts w := by
  rw [BiTag.halts_iff_iter, halts_iff_iter]
  refine halts_iff_of_simulation B.step (step U) B.isHalted Config.isHalted
    (fun w c => B.Normal w ∧ ∃ s, Inv s w ∧ c = cfg s w) (isHalted_step U) ?_ ?_ ?_
    ⟨hw, s, hI, rfl⟩
  · rintro w c ⟨hn, s, hI, rfl⟩ hh
    rw [← halts_iff_iter]
    match w, hh with
    | .e j :: rest, hh =>
      have hp : B.prod j = none := by simpa [BiTag.isHalted] using hh
      exact hhalt s j rest hn hI hp
  · rintro w c ⟨_, s, _, rfl⟩ hc
    rw [hrun] at hc
    exact absurd hc (by simp)
  · rintro w c ⟨hn, s, hI, rfl⟩ hh
    rcases hn.not_stuck with h | ⟨i, rest, rfl⟩ | ⟨j, f, i, rest, hp, rfl⟩
    · rw [h] at hh
      exact absurd hh (by simp)
    · obtain ⟨s', k, hk, hI', hk'⟩ := hdata s i rest hn hI
      exact ⟨k, hk, hn.step, s', hI', hk'⟩
    · obtain ⟨s', k, hk, hI', hk'⟩ := hctl s j f i rest hn hI hp
      have hs : B.step (.e j :: .a i :: rest) = rest ++ (f i).word := BiTag.step_e B hp i rest
      exact ⟨k, hk, hn.step, s', by rw [hs]; exact hI', by rw [hs]; exact hk'⟩

end NearyWoods

end Utmost
