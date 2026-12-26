import Utmost.TagToGenera.Pass
import Utmost.CockeMinsky

/-!
# From 2-tag systems to Genera Tag: the Cocke–Minsky systems have one leader

A generation of the Genera Tag system rewrites the whole word, the symbols
after a halting symbol included, so the translation needs a tag word never to
have two halting symbols at even indices (`halt_once`). For the tag system of
a Turing machine that is an invariant of single steps.

Call a symbol a *leader* if it is `H`, or `A`, or one of the symbols that the
first symbol of the word turns into during the three passes of a machine
step: `C`, `D₁`, `D₀` for a pair that moves right, `S`, `T₁`, `T₀` for a pair
that moves left. A symbol that is not a leader produces no leader. A leader
produces at most one leader at the even indices of its production and at
most one at the odd indices; `C → D₁ D₀` has one of each, and which is read
depends on the parity of the tape. So the number of leaders at even indices
of the word never goes above one (`countP_evens_step`), and `H` is a leader.
-/

namespace Utmost

namespace TagToGenera

/-! ## Leaders in a tag system -/

section Leader

variable {α : Type}

theorem countP_rep (p : α → Bool) (n : Nat) (blk t : List α) :
    (rep n blk t).countP p = n * blk.countP p + t.countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [rep_succ, List.countP_append, ih, Nat.succ_mul]
    omega

theorem countP_evens_eq_zero {p : α → Bool} {l : List α} (h : ∀ b ∈ l, p b = false) :
    (evens l).countP p = 0 :=
  countP_eq_zero_of fun b hb => h b (mem_of_mem_evens hb)

theorem countP_odds_eq_zero {p : α → Bool} {l : List α} (h : ∀ b ∈ l, p b = false) :
    (odds l).countP p = 0 :=
  countP_eq_zero_of fun b hb => h b (List.mem_of_mem_tail (mem_of_mem_evens hb))

/-- A step keeps "at most one leader at even indices", if a symbol that is
    not a leader produces none and a leader produces at most one at even and
    at most one at odd indices. -/
theorem countP_evens_step (S : TwoTag α) (lead : α → Bool)
    (h₁ : ∀ a p, S.prod a = some p → lead a = false → ∀ b ∈ p, lead b = false)
    (h₂ : ∀ a p, S.prod a = some p → (evens p).countP lead ≤ 1 ∧ (odds p).countP lead ≤ 1)
    (w : List α) (hw : (evens w).countP lead ≤ 1) : (evens (S.step w)).countP lead ≤ 1 := by
  match w, hw with
  | [], hw => exact hw
  | [_], hw => exact hw
  | a :: b :: rest, hw =>
    cases hp : S.prod a with
    | none =>
      simp only [TwoTag.step, hp]
      exact hw
    | some p =>
      simp only [TwoTag.step, hp]
      have hw' : (evens rest).countP lead + (if lead a = true then 1 else 0) ≤ 1 := by
        simpa [List.countP_cons] using hw
      have hsplit : (evens (rest ++ p)).countP lead =
          (evens rest).countP lead + (evens p).countP lead ∨
          (evens (rest ++ p)).countP lead =
          (evens rest).countP lead + (odds p).countP lead := by
        rcases Nat.mod_two_eq_zero_or_one rest.length with h | h
        · exact Or.inl (by rw [evens_append_even rest p h, List.countP_append])
        · exact Or.inr (by rw [evens_append_odd rest p h, List.countP_append])
      cases hl : lead a with
      | true =>
        rw [hl] at hw'
        have := h₂ a p hp
        simp only [if_true] at hw'
        omega
      | false =>
        have he := countP_evens_eq_zero (h₁ a p hp hl)
        have ho := countP_odds_eq_zero (h₁ a p hp hl)
        simp only [hl, Bool.false_eq_true, if_false] at hw'
        omega

theorem countP_evens_run (S : TwoTag α) (lead : α → Bool)
    (h₁ : ∀ a p, S.prod a = some p → lead a = false → ∀ b ∈ p, lead b = false)
    (h₂ : ∀ a p, S.prod a = some p → (evens p).countP lead ≤ 1 ∧ (odds p).countP lead ≤ 1)
    (j : Nat) (w : List α) (hw : (evens w).countP lead ≤ 1) :
    (evens (S.run j w)).countP lead ≤ 1 := by
  induction j generalizing w with
  | zero => exact hw
  | succ j ih => exact ih (S.step w) (countP_evens_step S lead h₁ h₂ w hw)

end Leader

/-! ## The leaders of a Cocke–Minsky system -/

open CockeMinsky

variable {m : Nat}

/-- Whether the action moves right. -/
def movesR : Action m 2 → Bool
  | .step _ .R _ => true
  | _ => false

/-- Whether the action moves left. -/
def movesL : Action m 2 → Bool
  | .step _ .L _ => true
  | _ => false

/-- The leaders: `H`, `A`, and what the first symbol of the word becomes in
    the course of a machine step. -/
def lead (M : TM m 2) : Sym m → Bool
  | .H => true
  | .x => false
  | .mk r q s =>
    match r with
    | .A => true
    | .C | .D1 | .D0 => movesR (M.trans q s)
    | .S | .T1 | .T0 => movesL (M.trans q s)
    | _ => false

theorem lead_H (M : TM m 2) : lead M .H = true := rfl

theorem lead_x (M : TM m 2) : lead M .x = false := rfl

theorem lead_mk (M : TM m 2) (r : Role) (q : Fin m) (s : Fin 2) :
    lead M (.mk r q s) =
      match r with
      | .A => true
      | .C | .D1 | .D0 => movesR (M.trans q s)
      | .S | .T1 | .T0 => movesL (M.trans q s)
      | _ => false := rfl

theorem lead_symA (M : TM m 2) (q : Fin m) (s : Fin 2) : lead M (symA M q s) = true := by
  unfold symA
  cases M.trans q s <;> rfl

/-- A symbol that is not a leader produces no leader. -/
theorem lead_out (M : TM m 2) (a : Sym m) (h : lead M a = false) :
    ∀ b ∈ out M a, lead M b = false := by
  cases a with
  | H => simp [out]
  | x => simp [out, lead_x]
  | mk r q s =>
    cases htr : M.trans q s with
    | halt => simp [out, htr, lead_x]
    | step w d q' =>
      obtain ⟨wv, hwv⟩ := w
      have hw : wv = 0 ∨ wv = 1 := by omega
      cases d <;> rcases hw with rfl | rfl <;> cases r <;>
        simp [lead_mk, htr, movesR, movesL] at h <;>
        simp [out, htr, lead_x, lead_mk, movesR, movesL]

/-- A leader produces at most one leader at even indices and at most one at
    odd indices. -/
theorem lead_out_parity (M : TM m 2) (a : Sym m) :
    (evens (out M a)).countP (lead M) ≤ 1 ∧ (odds (out M a)).countP (lead M) ≤ 1 := by
  cases a with
  | H => simp [out]
  | x => simp [out, lead_x]
  | mk r q s =>
    cases htr : M.trans q s with
    | halt => simp [out, htr, lead_x]
    | step w d q' =>
      obtain ⟨wv, hwv⟩ := w
      have hw : wv = 0 ∨ wv = 1 := by omega
      cases d <;> rcases hw with rfl | rfl <;> cases r <;>
        simp [out, htr, lead_x, lead_mk, movesR, movesL, lead_symA]

theorem system_prod_eq_some (M : TM m 2) {a : Sym m} {p : List (Sym m)}
    (h : (CockeMinsky.system M).prod a = some p) : p = out M a := by
  cases a <;> simp [CockeMinsky.system] at h <;> exact h.symm

/-- The word of a configuration has one leader at even indices, its first
    symbol. -/
theorem lead_encode (M : TM m 2) (q : Fin m) (t : Tape 2) :
    (evens (encode M q t)).countP (lead M) ≤ 1 := by
  simp [encode, CockeMinsky.word, countP_rep, lead_mk, lead_symA]

/-- No word on the run from the word of a configuration has two leaders at
    even indices. -/
theorem lead_run (M : TM m 2) (q : Fin m) (t : Tape 2) (j : Nat) :
    (evens ((CockeMinsky.system M).run j (encode M q t))).countP (lead M) ≤ 1 := by
  refine countP_evens_run _ (lead M) ?_ ?_ j _ (lead_encode M q t)
  · intro a p hp
    rw [system_prod_eq_some M hp]
    exact lead_out M a
  · intro a p hp
    rw [system_prod_eq_some M hp]
    exact lead_out_parity M a

/-- No word on the run of the tag system of a machine, from the start word of
    a configuration, has two halting symbols at even indices. -/
theorem halt_once_tagSystem (M : TM m 2) (q : Fin m) (t : Tape 2) (j : Nat) :
    (evens ((tagSystem M).run j (tagWord M q t))).countP
      (fun a => ((tagSystem M).prod a).isNone) ≤ 1 := by
  have hrun : (tagSystem M).run j (tagWord M q t) =
      ((CockeMinsky.system M).run j (encode M q t)).map Sym.toFin :=
    TwoTag.run_relabel _ _ _ Sym.ofFin_toFin j _
  rw [hrun, evens_map, List.countP_map]
  refine Nat.le_trans (List.countP_mono_left ?_) (lead_run M q t j)
  intro a _ ha
  have hp : ((CockeMinsky.system M).prod (Sym.ofFin (Sym.toFin a))).map (List.map Sym.toFin) =
      none := by
    simpa [tagSystem, TwoTag.relabel] using ha
  rw [Sym.ofFin_toFin, Option.map_eq_none_iff, system_prod_eq_none] at hp
  rw [hp]
  rfl

end TagToGenera

end Utmost
