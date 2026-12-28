import Utmost.Grow

/-!
# Trails: a one-way walk with a typed tape behind it

`decidability/targets/4x2-trail.md`; the prototype is
`decidability/docket4x2/trail.py`.

Take the right side for the *trail*. The cell the head first reaches on its
left is the *front*: the front only moves left, and the cells left of it have
never been visited. A run is a walk over those cells, one at a time; a cell
the walk leaves joins the trail. What a certificate adds is a finite typing
of the trail, so that the walk is a finite automaton over the cells left of
the head.

Two empty trails start a walk. Over the *blank* one the cells beyond are
blank; its half of the certificate is a table of `Utmost/Typed.lean`, with
`ent` the pairs the walk asks for. Over the *wall* the cells beyond are
whatever the tape holds; a visit that reaches them *escapes*, and its half
of the certificate is the `WTable` below.

The decision (`decR`): with the cells right of the head all blank, the walk
over the blank half decides; it halts, a run never ends, or, once the cells
it was given are read, its pairs come round, which they must within as many
cells as there are pairs. Otherwise the walk over the wall half halts, runs
for ever, or escapes: the head reaches the first cell right of where it
started. The machine is then run to that moment, which the bounds of the
wall half find (`hit`), and the decision starts again there with one cell
fewer to its right. `decided` is the theorem: a machine whose certificate
passes `check` is decided by `decide`.

The certificates come from outside: `decidability/docket4x2/trailcert.py`
turns a table that `trail.py` finds into a `Cert`. `TrailSamples.lean`
checks five, the last two with the check of `Utmost/Grow.lean`; the Lake target
`TrailBatch` checks every machine of `decidability/data/4x2-trail-pass.tsv`.

## The wall half

`WTable` gives types, `0` the empty word with the wall beyond, and for each
type and state how a visit answers: `halts`, `never`, `escapes`, or
`returns r t`. A visit cannot go past the wall without escaping, so a visit
that comes back leaves a word of the length it found, and everything is
proved by induction on that length: `wall_visit`. The induction carries a
bound `vb F ℓ` on the steps of a visit, which the decider needs to simulate
the run up to an escape.

## The blank half

A table of `Utmost/Typed.lean` with its first check, `Typed.consB`, and a
second: `Typed.groundB`, or with `grows` the check with growth, potential
and strata of `Utmost/Grow.lean`, `Grow.growB`. Of the second check only its conclusion
is used, `Grow.EndsAll`: every visit to a typed word ends unless the table
says `never`. The walk's own runs on the front cell are not runs inside a
visit, so the second check says nothing of them, but none is needed: each
visit such a run makes is to a typed word and ends by `EndsAll`, and
`blank_front` follows from `Typed.follow`.
-/

namespace Utmost

namespace Trail

open PConf

variable {m n : Nat}

/-! ## The wall half: tables and the run on one cell -/

/-- How a wall trail of some type answers a state that enters it. -/
inductive WAns (m : Nat) where
  | halts
  | never
  /-- The head reaches the first cell beyond the wall. -/
  | escapes
  /-- The head comes back in state `r` and the trail then has type `t`. -/
  | returns (r : Fin m) (t : Nat)
  deriving DecidableEq

/-- A typing of the wall half, as lists indexed by type; type `0` is the
    empty word. -/
structure WTable (m n : Nat) where
  step : List (List (Option Nat))
  ent : List (List Bool)
  ans : List (List (WAns m))

def WTable.stepAt (tb : WTable m n) (t : Nat) (x : Fin n) : Option Nat :=
  (tb.step.getD t []).getD x.val none

def WTable.entAt (tb : WTable m n) (t : Nat) (q : Fin m) : Bool :=
  (tb.ent.getD t []).getD q.val false

def WTable.ansAt (tb : WTable m n) (t : Nat) (q : Fin m) : WAns m :=
  (tb.ans.getD t []).getD q.val .never

/-- The type of a word, computed from its far end inward. -/
def typeOfW (tb : WTable m n) : List (Fin n) → Option Nat
  | [] => some 0
  | x :: w =>
    match typeOfW tb w with
    | none => none
    | some t => tb.stepAt t x

/-- What one instruction on the first cell does, the rest being known by its
    type only. -/
inductive WRes (m n : Nat) where
  | done (a : WAns m)
  | cont (c : Fin n) (s : Fin m) (t : Nat)
  | fail

def wcstep (M : TM m n) (tb : WTable m n) (c : Fin n) (s : Fin m) (t : Nat) : WRes m n :=
  match M.trans s c with
  | .halt => .done .halts
  | .step w d r =>
    match d with
    | .L =>
      match tb.stepAt t w with
      | some t' => .done (.returns r t')
      | none => .fail
    | .R =>
      if tb.entAt t r = true then
        match tb.ansAt t r with
        | .halts => .done .halts
        | .never => .done .never
        | .escapes => .done .escapes
        | .returns s2 t2 => .cont w s2 t2
      else .fail

/-- Up to `k` instructions on the first cell. -/
def wcrun (M : TM m n) (tb : WTable m n) : Nat → Fin n → Fin m → Nat → WRes m n
  | 0, c, s, t => .cont c s t
  | k + 1, c, s, t =>
    match wcstep M tb c s t with
    | .cont c' s' t' => wcrun M tb k c' s' t'
    | .done a => .done a
    | .fail => .fail

theorem wcrun_succ_cont {M : TM m n} {tb : WTable m n} {k : Nat} {c c' : Fin n} {s s' : Fin m}
    {t t' : Nat} (h : wcstep M tb c s t = .cont c' s' t') :
    wcrun M tb (k + 1) c s t = wcrun M tb k c' s' t' := by
  simp only [wcrun, h]

theorem wcrun_succ_done {M : TM m n} {tb : WTable m n} {k : Nat} {c : Fin n} {s : Fin m}
    {t : Nat} {a : WAns m} (h : wcstep M tb c s t = .done a) :
    wcrun M tb (k + 1) c s t = .done a := by
  simp only [wcrun, h]

theorem wcrun_succ_fail {M : TM m n} {tb : WTable m n} {k : Nat} {c : Fin n} {s : Fin m}
    {t : Nat} (h : wcstep M tb c s t = .fail) : wcrun M tb (k + 1) c s t = .fail := by
  simp only [wcrun, h]

theorem wcrun_add (M : TM m n) (tb : WTable m n) :
    ∀ (a b : Nat) (c : Fin n) (s : Fin m) (t : Nat),
    wcrun M tb (a + b) c s t =
      match wcrun M tb a c s t with
      | .cont c' s' t' => wcrun M tb b c' s' t'
      | .done x => .done x
      | .fail => .fail
  | 0, b, c, s, t => by
    rw [Nat.zero_add]
    rfl
  | a + 1, b, c, s, t => by
    rw [Nat.add_right_comm a 1 b]
    cases hv : wcstep M tb c s t with
    | done x => rw [wcrun_succ_done hv, wcrun_succ_done hv]
    | fail => rw [wcrun_succ_fail hv, wcrun_succ_fail hv]
    | cont c1 s1 t1 =>
      rw [wcrun_succ_cont hv, wcrun_succ_cont hv]
      exact wcrun_add M tb a b c1 s1 t1

theorem wcrun_done_mono {M : TM m n} {tb : WTable m n} {a : Nat} {c : Fin n} {s : Fin m}
    {t : Nat} {x : WAns m} (h : wcrun M tb a c s t = .done x) {b : Nat} (hab : a ≤ b) :
    wcrun M tb b c s t = .done x := by
  have e : b = a + (b - a) := by omega
  rw [e, wcrun_add, h]

theorem wcrun_fail_mono {M : TM m n} {tb : WTable m n} {a : Nat} {c : Fin n} {s : Fin m}
    {t : Nat} (h : wcrun M tb a c s t = .fail) {b : Nat} (hab : a ≤ b) :
    wcrun M tb b c s t = .fail := by
  have e : b = a + (b - a) := by omega
  rw [e, wcrun_add, h]

theorem wcrun_cycle {M : TM m n} {tb : WTable m n} {j : Nat} {c : Fin n} {s : Fin m} {t : Nat}
    (h : wcrun M tb j c s t = .cont c s t) : ∀ i, wcrun M tb (i * j) c s t = .cont c s t
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | i + 1 => by
    rw [Nat.succ_mul, wcrun_add, wcrun_cycle h i]
    exact h

/-- The answer of the run on the first cell, as `Typed.comp`: the one it ends
    with within `F` instructions, or `never` if it then comes round within `F`
    more. -/
def wcomp (M : TM m n) (tb : WTable m n) (F : Nat) (c : Fin n) (s : Fin m) (t : Nat) :
    Option (WAns m) :=
  match wcrun M tb F c s t with
  | .done a => some a
  | .fail => none
  | .cont c1 s1 t1 =>
    if ((List.range F).any fun j =>
        match wcrun M tb (j + 1) c1 s1 t1 with
        | .cont c2 s2 t2 => decide (c2 = c1) && decide (s2 = s1) && decide (t2 = t1)
        | .done _ => false
        | .fail => false) = true then some .never
    else none

theorem wcomp_sound {M : TM m n} {tb : WTable m n} {F : Nat} {c : Fin n} {s : Fin m}
    {t : Nat} {a : WAns m} (h : wcomp M tb F c s t = some a) (k : Nat) :
    wcrun M tb k c s t ≠ .fail ∧ ∀ a', wcrun M tb k c s t = .done a' → a' = a := by
  cases hF : wcrun M tb F c s t with
  | done a0 =>
    have ha : a0 = a := by
      simp only [wcomp, hF] at h
      exact Option.some.inj h
    have hK := wcrun_done_mono hF (Nat.le_add_left F k)
    refine ⟨fun hf => ?_, fun a' hd => ?_⟩
    · rw [wcrun_fail_mono hf (Nat.le_add_right k F)] at hK
      exact nomatch hK
    · rw [wcrun_done_mono hd (Nat.le_add_right k F)] at hK
      injection hK with e
      rw [e, ha]
  | fail =>
    simp only [wcomp, hF] at h
    exact nomatch h
  | cont c1 s1 t1 =>
    have hany : ((List.range F).any fun j =>
        match wcrun M tb (j + 1) c1 s1 t1 with
        | .cont c2 s2 t2 => decide (c2 = c1) && decide (s2 = s1) && decide (t2 = t1)
        | .done _ => false
        | .fail => false) = true := by
      simp only [wcomp, hF] at h
      exact Decidable.byContradiction fun hn => by
        rw [if_neg hn] at h
        exact nomatch h
    obtain ⟨j, _, hj⟩ := List.any_eq_true.1 hany
    have hcyc : wcrun M tb (j + 1) c1 s1 t1 = .cont c1 s1 t1 := by
      cases hc : wcrun M tb (j + 1) c1 s1 t1 with
      | done x => rw [hc] at hj; exact Bool.noConfusion hj
      | fail => rw [hc] at hj; exact Bool.noConfusion hj
      | cont c2 s2 t2 =>
        rw [hc] at hj
        have hj' : (decide (c2 = c1) && decide (s2 = s1) && decide (t2 = t1)) = true := hj
        rw [Bool.and_eq_true, Bool.and_eq_true] at hj'
        rw [of_decide_eq_true hj'.1.1, of_decide_eq_true hj'.1.2, of_decide_eq_true hj'.2]
    have hK : wcrun M tb (F + k * (j + 1)) c s t = .cont c1 s1 t1 := by
      rw [wcrun_add, hF]
      exact wcrun_cycle hcyc k
    have hle : k ≤ F + k * (j + 1) := by
      have := Nat.le_mul_of_pos_right k (show 0 < j + 1 by omega)
      omega
    refine ⟨fun hf => ?_, fun a' hd => ?_⟩
    · rw [wcrun_fail_mono hf hle] at hK
      exact nomatch hK
    · rw [wcrun_done_mono hd hle] at hK
      exact nomatch hK

/-- `wcomp` answers other than `never` only from a run that is over within
    `F` instructions. -/
theorem wcomp_cont {M : TM m n} {tb : WTable m n} {F : Nat} {c : Fin n} {s : Fin m}
    {t : Nat} {a : WAns m} (h : wcomp M tb F c s t = some a) {c1 : Fin n} {s1 : Fin m}
    {t1 : Nat} (hF : wcrun M tb F c s t = .cont c1 s1 t1) : a = .never := by
  simp only [wcomp, hF] at h
  split at h
  · exact (Option.some.inj h).symm
  · exact nomatch h

/-! ## Runs on positions -/

/-- For the first `j` steps from `c` the head stays in `[lo, hi]` and no
    step halts. -/
def Inside (M : TM m n) (c : PConf m n) (lo hi : Int) (j : Nat) : Prop :=
  ∀ i, i < j → lo ≤ (iter M i c).p ∧ (iter M i c).p ≤ hi ∧ ¬ halting M (iter M i c)

theorem Inside.mono {M : TM m n} {c : PConf m n} {lo hi lo' hi' : Int} {j : Nat}
    (h : Inside M c lo hi j) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : Inside M c lo' hi' j :=
  fun i hi_ => by
    obtain ⟨h1, h2, h3⟩ := h i hi_
    exact ⟨by omega, by omega, h3⟩

theorem Inside.le {M : TM m n} {c : PConf m n} {lo hi : Int} {j j' : Nat}
    (h : Inside M c lo hi j) (hj : j' ≤ j) : Inside M c lo hi j' :=
  fun i hi_ => h i (by omega)

theorem Inside.append {M : TM m n} {c : PConf m n} {lo hi : Int} {a b : Nat}
    (h1 : Inside M c lo hi a) (h2 : Inside M (iter M a c) lo hi b) :
    Inside M c lo hi (b + a) := by
  intro i hi_
  by_cases hia : i < a
  · exact h1 i hia
  · have e : i = (i - a) + a := by omega
    rw [e, iter_add]
    exact h2 (i - a) (by omega)

/-- A cell the head does not stand on keeps its symbol. -/
theorem frame {M : TM m n} {c : PConf m n} :
    ∀ (j : Nat) {x : Int}, (∀ i, i < j → (iter M i c).p ≠ x) → (iter M j c).f x = c.f x
  | 0, _, _ => rfl
  | j + 1, x, h => by
    show (next M (iter M j c)).f x = c.f x
    rw [next_f_of_ne M _ (fun e => h j (Nat.lt_succ_self j) e.symm)]
    exact frame j fun i hi => h i (by omega)

theorem iter_one (M : TM m n) (c : PConf m n) : iter M 1 c = next M c := rfl

theorem inside_one {M : TM m n} {c : PConf m n} {lo hi : Int} (h : ¬ halting M c)
    (hlo : lo ≤ c.p) (hhi : c.p ≤ hi) : Inside M c lo hi 1 := fun i hi_ => by
  have e : i = 0 := by omega
  subst e
  exact ⟨hlo, hhi, h⟩

/-! ## Visits to a wall trail -/

variable [NeZero n]

/-- The cells `[P, P + ℓ)` of `f` hold a word of type `t`. -/
def WHolds (tb : WTable m n) (t : Nat) (f : Int → Fin n) (P : Int) (ℓ : Nat) : Prop :=
  ∃ w : List (Fin n), w.length = ℓ ∧ typeOfW tb w = some t ∧
    ∀ i : Nat, i < ℓ → f (P + i) = w.getD i (blank n)

/-- How the run from `c`, a visit entering at `P` a word on `[P, P + ℓ)`,
    ends as `a` says, within `V` steps. -/
def VisitOK (M : TM m n) (tb : WTable m n) (V : Nat) (c : PConf m n) (P : Int) (ℓ : Nat) :
    WAns m → Prop
  | .halts => ∃ j, j ≤ V ∧ Inside M c P (P + ℓ - 1) j ∧ halting M (iter M j c)
  | .never => ∀ j, P ≤ (iter M j c).p ∧ (iter M j c).p ≤ P + ℓ - 1 ∧ ¬ halting M (iter M j c)
  | .escapes => ∃ j, j ≤ V ∧ Inside M c P (P + ℓ - 1) j ∧ (iter M j c).p = P + ℓ
  | .returns r t' => ∃ j, j ≤ V ∧ Inside M c P (P + ℓ - 1) j ∧ (iter M j c).p = P - 1 ∧
      (iter M j c).q = r ∧ WHolds tb t' (iter M j c).f P ℓ

theorem VisitOK.mono {M : TM m n} {tb : WTable m n} {V V' : Nat} {c : PConf m n} {P : Int}
    {ℓ : Nat} {a : WAns m} (h : VisitOK M tb V c P ℓ a) (hV : V ≤ V') :
    VisitOK M tb V' c P ℓ a := by
  cases a with
  | halts => obtain ⟨j, hj, h1, h2⟩ := h; exact ⟨j, by omega, h1, h2⟩
  | never => exact h
  | escapes => obtain ⟨j, hj, h1, h2⟩ := h; exact ⟨j, by omega, h1, h2⟩
  | returns r t' => obtain ⟨j, hj, h1, h2⟩ := h; exact ⟨j, by omega, h1, h2⟩

/-- A visit taken up after `s` steps inside its stretch. -/
theorem VisitOK.shift {M : TM m n} {tb : WTable m n} {V s : Nat} {c : PConf m n} {P : Int}
    {ℓ : Nat} {a : WAns m} (hs : Inside M c P (P + ℓ - 1) s)
    (h : VisitOK M tb V (iter M s c) P ℓ a) : VisitOK M tb (V + s) c P ℓ a := by
  cases a with
  | halts =>
    obtain ⟨j, hj, h1, h2⟩ := h
    refine ⟨j + s, by omega, hs.append h1, ?_⟩
    rw [iter_add]
    exact h2
  | never =>
    intro j
    by_cases hj : j < s
    · exact hs j hj
    · have e : j = (j - s) + s := by omega
      rw [e, iter_add]
      exact h (j - s)
  | escapes =>
    obtain ⟨j, hj, h1, h2⟩ := h
    refine ⟨j + s, by omega, hs.append h1, ?_⟩
    rw [iter_add]
    exact h2
  | returns r t' =>
    obtain ⟨j, hj, h1, h2, h3, h4⟩ := h
    refine ⟨j + s, by omega, hs.append h1, ?_, ?_, ?_⟩ <;> rw [iter_add]
    · exact h2
    · exact h3
    · exact h4

/-- The bound on the steps of a visit to a word of length `ℓ`. -/
def vb (F : Nat) : Nat → Nat
  | 0 => 0
  | ℓ + 1 => F * (vb F ℓ + 1)

theorem vb_mono {F : Nat} (hF : 1 ≤ F) : ∀ {a b : Nat}, a ≤ b → vb F a ≤ vb F b := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · rw [h]
      exact Nat.le_refl _
    · have h1 := ih (by omega)
      show vb F a ≤ F * (vb F b + 1)
      have : vb F b + 1 ≤ F * (vb F b + 1) := Nat.le_mul_of_pos_left _ hF
      omega

/-- Check 1 of the wall half. -/
structure WConsistent (M : TM m n) (tb : WTable m n) (F : Nat) : Prop where
  zero : ∀ q, tb.entAt 0 q = true → tb.ansAt 0 q = .escapes
  comp : ∀ (t0 : Nat) (x : Fin n) (t : Nat) (q : Fin m), tb.stepAt t0 x = some t →
    tb.entAt t q = true → wcomp M tb F x q t0 = some (tb.ansAt t q)

/-- The lemma of the wall half, for words of length `ℓ`. -/
def WallVisit (M : TM m n) (tb : WTable m n) (F ℓ : Nat) : Prop :=
  ∀ (c : PConf m n) (t : Nat), tb.entAt t c.q = true → WHolds tb t c.f c.p ℓ →
    VisitOK M tb (vb F ℓ) c c.p ℓ (tb.ansAt t c.q)

/-- The rest of the word, as a word one cell further on. -/
theorem wholds_next {M : TM m n} {tb : WTable m n} {c : PConf m n} {t0 : Nat} {ℓ : Nat}
    (h : WHolds tb t0 c.f (c.p + 1) ℓ) : WHolds tb t0 (next M c).f (c.p + 1) ℓ := by
  obtain ⟨v, hl, ht, hc⟩ := h
  refine ⟨v, hl, ht, fun i hi => ?_⟩
  rw [next_f_of_ne M c (by omega)]
  exact hc i hi

/-- The run on the first cell, with visits to the rest of length `ℓ`. -/
theorem cell_run {M : TM m n} {tb : WTable m n} {F ℓ : Nat} (hW : WallVisit M tb F ℓ) :
    ∀ (k : Nat) (c : PConf m n) (t0 : Nat), WHolds tb t0 c.f (c.p + 1) ℓ →
      match wcrun M tb k (c.f c.p) c.q t0 with
      | .cont x s t => ∃ j, k ≤ j ∧ j ≤ k * (vb F ℓ + 1) ∧ Inside M c c.p (c.p + ℓ) j ∧
          (iter M j c).p = c.p ∧ (iter M j c).q = s ∧ (iter M j c).f c.p = x ∧
          WHolds tb t (iter M j c).f (c.p + 1) ℓ
      | .done a => VisitOK M tb (k * (vb F ℓ + 1)) c c.p (ℓ + 1) a
      | .fail => True := by
  intro k
  induction k with
  | zero =>
    intro c t0 hv
    exact ⟨0, Nat.le_refl 0, by omega, fun i hi => absurd hi (Nat.not_lt_zero i), rfl, rfl,
      rfl, hv⟩
  | succ k ih =>
    intro c t0 hv
    have hB : vb F ℓ + 1 ≤ (k + 1) * (vb F ℓ + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    have hB' : (k + 1) * (vb F ℓ + 1) = k * (vb F ℓ + 1) + (vb F ℓ + 1) := Nat.succ_mul _ _
    cases hM : M.trans c.q (c.f c.p) with
    | halt =>
      have hs : wcstep M tb (c.f c.p) c.q t0 = .done .halts := by simp only [wcstep, hM]
      rw [wcrun_succ_done hs]
      exact ⟨0, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i), hM⟩
    | step w d r =>
      have hnh : ¬ halting M c := fun h => by
        have : M.trans c.q (c.f c.p) = .halt := h
        rw [hM] at this
        exact nomatch this
      cases d with
      | L =>
        cases hst : tb.stepAt t0 w with
        | none =>
          have hs : wcstep M tb (c.f c.p) c.q t0 = .fail := by simp only [wcstep, hM, hst]
          rw [wcrun_succ_fail hs]
          trivial
        | some t' =>
          have hs : wcstep M tb (c.f c.p) c.q t0 = .done (.returns r t') := by
            simp only [wcstep, hM, hst]
          rw [wcrun_succ_done hs]
          obtain ⟨v, hl, ht, hc⟩ := hv
          refine ⟨1, by omega, inside_one hnh (by omega) (by omega), ?_, ?_, ?_⟩
          · rw [iter_one, next_p_of_step hM]
            rfl
          · rw [iter_one, next_q_of_step hM]
          · refine ⟨w :: v, by simp [hl], ?_, fun i hi => ?_⟩
            · show (match typeOfW tb v with
                | none => none
                | some t => tb.stepAt t w) = some t'
              rw [ht]
              exact hst
            · rw [iter_one]
              cases i with
              | zero =>
                rw [show c.p + ((0 : Nat) : Int) = c.p by omega]
                exact next_f_self_of_step hM
              | succ i =>
                rw [next_f_of_ne M c (by omega)]
                have := hc i (by omega)
                rw [show c.p + 1 + (i : Int) = c.p + ((i + 1 : Nat) : Int) by omega] at this
                exact this
      | R =>
        by_cases he : tb.entAt t0 r = true
        · have hq1 : (next M c).q = r := next_q_of_step hM
          have hp1 : (next M c).p = c.p + 1 := next_p_of_step hM
          have hf1 : (next M c).f c.p = w := next_f_self_of_step hM
          have hv1 : WHolds tb t0 (next M c).f (next M c).p ℓ := by
            rw [hp1]
            exact wholds_next hv
          have hsub := hW (next M c) t0 (by rw [hq1]; exact he) hv1
          rw [hq1, hp1] at hsub
          -- the first step, then the visit to the rest
          have hfirst : Inside M c c.p (c.p + ℓ) 1 := inside_one hnh (by omega) (by omega)
          have lift : ∀ j', Inside M (next M c) (c.p + 1) (c.p + 1 + ℓ - 1) j' →
              Inside M c c.p (c.p + ℓ) (j' + 1) := fun j' h =>
            hfirst.append (by rw [iter_one]; exact h.mono (by omega) (by omega))
          cases ha : tb.ansAt t0 r with
          | halts =>
            have hs : wcstep M tb (c.f c.p) c.q t0 = .done .halts := by
              simp only [wcstep, hM, he, ha, if_true]
            rw [wcrun_succ_done hs]
            rw [ha] at hsub
            obtain ⟨j', hj', h1, h2⟩ := hsub
            refine ⟨j' + 1, by omega, (lift j' h1).mono (by omega) (by omega), ?_⟩
            rw [iter_succ']
            exact h2
          | never =>
            have hs : wcstep M tb (c.f c.p) c.q t0 = .done .never := by
              simp only [wcstep, hM, he, ha, if_true]
            rw [wcrun_succ_done hs]
            rw [ha] at hsub
            intro j
            cases j with
            | zero => exact ⟨by show c.p ≤ c.p; omega, by show c.p ≤ _; omega, hnh⟩
            | succ j =>
              rw [iter_succ']
              obtain ⟨h1, h2, h3⟩ := hsub j
              exact ⟨by omega, by omega, h3⟩
          | escapes =>
            have hs : wcstep M tb (c.f c.p) c.q t0 = .done .escapes := by
              simp only [wcstep, hM, he, ha, if_true]
            rw [wcrun_succ_done hs]
            rw [ha] at hsub
            obtain ⟨j', hj', h1, h2⟩ := hsub
            refine ⟨j' + 1, by omega, (lift j' h1).mono (by omega) (by omega), ?_⟩
            rw [iter_succ', h2]
            omega
          | returns s2 t2 =>
            have hs : wcstep M tb (c.f c.p) c.q t0 = .cont w s2 t2 := by
              simp only [wcstep, hM, he, ha, if_true]
            rw [wcrun_succ_cont hs]
            rw [ha] at hsub
            obtain ⟨j', hj', h1, h2, h3, h4⟩ := hsub
            have hin := lift j' h1
            have e2 : iter M (j' + 1) c = iter M j' (next M c) := iter_succ' M j' c
            have hp2 : (iter M (j' + 1) c).p = c.p := by rw [e2, h2]; omega
            have hq2 : (iter M (j' + 1) c).q = s2 := by rw [e2, h3]
            have hf2 : (iter M (j' + 1) c).f c.p = w := by
              rw [e2, frame j' fun i hi => by have := (h1 i hi).1; omega]
              exact hf1
            have hv2 : WHolds tb t2 (iter M (j' + 1) c).f ((iter M (j' + 1) c).p + 1) ℓ := by
              rw [hp2, e2]
              have : c.p + 1 = c.p + 1 := rfl
              exact h4
            have hrec := ih (iter M (j' + 1) c) t2 hv2
            rw [hp2, hq2, hf2] at hrec
            cases hk : wcrun M tb k w s2 t2 with
            | cont x s t =>
              rw [hk] at hrec
              obtain ⟨j2, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩ := hrec
              refine ⟨j2 + (j' + 1), by omega, by omega, hin.append hk3,
                ?_, ?_, ?_, ?_⟩ <;> rw [iter_add]
              · exact hk4
              · exact hk5
              · exact hk6
              · exact hk7
            | done a =>
              rw [hk] at hrec
              have := VisitOK.shift (hin.mono (by omega) (by omega)) hrec
              exact this.mono (by omega)
            | fail => trivial
        · have he' : tb.entAt t0 r = false := Bool.eq_false_iff.2 he
          have hs : wcstep M tb (c.f c.p) c.q t0 = .fail := by
            simp only [wcstep, hM, he']
            rfl
          rw [wcrun_succ_fail hs]
          trivial

/-- The run on the first cell, as `wcomp` answers it. -/
theorem comp_ok {M : TM m n} {tb : WTable m n} {F ℓ : Nat} (hW : WallVisit M tb F ℓ)
    (c : PConf m n) (t0 : Nat) (hv : WHolds tb t0 c.f (c.p + 1) ℓ) {a : WAns m}
    (ha : wcomp M tb F (c.f c.p) c.q t0 = some a) :
    VisitOK M tb (vb F (ℓ + 1)) c c.p (ℓ + 1) a := by
  cases hF : wcrun M tb F (c.f c.p) c.q t0 with
  | done a0 =>
    have e : a0 = a := by
      simp only [wcomp, hF] at ha
      exact Option.some.inj ha
    have h := cell_run hW F c t0 hv
    rw [hF, e] at h
    exact h
  | fail =>
    simp only [wcomp, hF] at ha
    exact nomatch ha
  | cont c1 s1 t1 =>
    have e := wcomp_cont ha hF
    subst e
    intro j
    have hs := wcomp_sound ha (j + 1)
    have h := cell_run hW (j + 1) c t0 hv
    cases hk : wcrun M tb (j + 1) (c.f c.p) c.q t0 with
    | cont x s t =>
      rw [hk] at h
      obtain ⟨J, hJ, _, hin, _⟩ := h
      obtain ⟨h1, h2, h3⟩ := hin j (by omega)
      exact ⟨h1, by omega, h3⟩
    | done a' =>
      rw [hk] at h
      have e' := hs.2 a' hk
      subst e'
      exact h j
    | fail => exact absurd hk hs.1

/-- The lemma of the wall half: a visit to a typed wall trail ends as the
    table says, within `vb F ℓ` steps. -/
theorem wall_visit {M : TM m n} {tb : WTable m n} {F : Nat} (hC : WConsistent M tb F) :
    ∀ ℓ, WallVisit M tb F ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro c t he hh
    obtain ⟨w, hl, ht, _⟩ := hh
    have hw : w = [] := List.eq_nil_of_length_eq_zero hl
    subst hw
    have e : t = 0 := (Option.some.inj ht).symm
    subst e
    rw [hC.zero c.q he]
    exact ⟨0, Nat.le_refl _, fun i hi => absurd hi (Nat.not_lt_zero i), by
      show c.p = c.p + ((0 : Nat) : Int)
      omega⟩
  | succ ℓ ih =>
    intro c t he hh
    obtain ⟨w, hl, ht, hc⟩ := hh
    cases w with
    | nil => exact absurd hl (Nat.succ_ne_zero ℓ).symm
    | cons x v =>
      cases hv : typeOfW tb v with
      | none =>
        have : (match typeOfW tb v with
          | none => none
          | some t => tb.stepAt t x) = some t := ht
        rw [hv] at this
        exact nomatch this
      | some t0 =>
        have hst : tb.stepAt t0 x = some t := by
          have : (match typeOfW tb v with
            | none => none
            | some t => tb.stepAt t x) = some t := ht
          rw [hv] at this
          exact this
        have hx : c.f c.p = x := by
          have := hc 0 (by omega)
          rw [show c.p + ((0 : Nat) : Int) = c.p by omega] at this
          exact this
        have hrest : WHolds tb t0 c.f (c.p + 1) ℓ := by
          refine ⟨v, Nat.succ.inj hl, hv, fun i hi => ?_⟩
          have := hc (i + 1) (by omega)
          rw [show c.p + ((i + 1 : Nat) : Int) = c.p + 1 + (i : Int) by omega] at this
          exact this
        have hcomp := hC.comp t0 x t c.q hst he
        rw [← hx] at hcomp
        exact comp_ok ih c t0 hrest hcomp

/-! ## The run on the front cell over a blank trail

The blank half is a table of `Utmost/Typed.lean`. A run on the front cell,
with a blank trail of type `t` behind it, is a visit to the word the front
cell begins: Lemma 1 says how it ends if it ends. It ends unless `comp`
says `never`: the run on the cell is then over within `F` instructions,
every visit it makes to the trail is to a typed word, and `Typed.lemma2`
says each of those ends. No condition like `Grounded.cond` is needed here,
since no induction is under way: `lemma2` holds of a word of any length. -/

omit [NeZero n] in
/-- A run on the cell that the table says is over, and not by a visit that
    never ends: `Typed.walk` holds of it with no condition on the visits. -/
theorem walk_of_crun {M : TM m n} {tb : Typed.Table m n} {a : Typed.Ans m} (ha : a ≠ .never) :
    ∀ (k : Nat) (g : Bool) (c : Fin n) (s : Fin m) (t : Nat), Typed.crun M tb k c s t = .done a →
      Typed.walk M tb (fun _ _ _ => true) k g c s t = true
  | 0, _, _, _, _, h => nomatch h
  | k + 1, g, c, s, t, h => by
    cases hM : M.trans s c with
    | halt => simp only [Typed.walk, hM]
    | step w d r =>
      cases d with
      | L => simp only [Typed.walk, hM]
      | R =>
        rw [Typed.walk_R hM]
        have hs := Typed.cstep_R (tb := tb) (t := t) hM
        by_cases he : tb.entAt t r = true
        · rw [if_pos he] at hs
          rw [he, Bool.true_and, Bool.true_and]
          cases hans : tb.ansAt t r with
          | halts => rfl
          | never =>
            rw [hans] at hs
            rw [Typed.crun_succ_done hs] at h
            injection h with e
            exact absurd e.symm ha
          | returns s2 t2 =>
            rw [hans] at hs
            rw [Typed.crun_succ_cont hs] at h
            exact walk_of_crun ha k _ w s2 t2 h
        · rw [if_neg he] at hs
          rw [Typed.crun_succ_fail hs] at h
          exact nomatch h

omit [NeZero n] in
/-- `comp` answers other than `never` only from a run that is over within
    `F` instructions. -/
theorem comp_done {M : TM m n} {tb : Typed.Table m n} {F : Nat} {c : Fin n} {s : Fin m}
    {t : Nat} {a : Typed.Ans m} (h : Typed.comp M tb F c s t = some a) (ha : a ≠ .never) :
    Typed.crun M tb F c s t = .done a := by
  cases hF : Typed.crun M tb F c s t with
  | done a0 =>
    simp only [Typed.comp, hF] at h
    rw [Option.some.inj h]
  | fail =>
    simp only [Typed.comp, hF] at h
    exact nomatch h
  | cont c1 s1 t1 =>
    simp only [Typed.comp, hF] at h
    split at h
    · exact absurd (Option.some.inj h).symm ha
    · exact nomatch h

theorem blank_ends {M : TM m n} {tb : Typed.Table m n} {F : Nat}
    (hC : Typed.Consistent M tb F) (hE : Grow.EndsAll M tb) {x : Fin n} {q : Fin m}
    {t : Nat} {u : List (Fin n)} (hu : Typed.typeOf tb u = some t)
    (hw : Typed.walk M tb (fun _ _ _ => true) F false x q t = true) :
    Typed.Ends M q ⟨[], x, u⟩ :=
  Typed.follow (Typed.lemma1 hC) _ (fun _ _ => True)
    (fun _ u t' r _ hv hent' _ hans' => hE u t' r hv hent' hans')
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) F false x q t u hw hu trivial

/-- The run on the front cell over a blank trail ends as `Typed.comp` says. -/
theorem blank_front {M : TM m n} {tb : Typed.Table m n} {F : Nat}
    (hC : Typed.Consistent M tb F) (hE : Grow.EndsAll M tb) (c : PConf m n) (t : Nat)
    (u : List (Fin n)) (hu : Typed.typeOf tb u = some t)
    (hf : ∀ i : Nat, c.f (c.p + 1 + i) = u.getD i (blank n)) {a : Typed.Ans m}
    (hcomp : Typed.comp M tb F (c.f c.p) c.q t = some a) :
    match a with
    | .halts => ∃ j, halting M (iter M j c)
    | .never => ∀ j, ¬ halting M (iter M j c)
    | .returns r t' => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
        (iter M (j + 1) c).q = r ∧ (iter M (j + 1) c).p = c.p - 1 ∧
        (∃ w, Typed.typeOf tb w = some t' ∧
          ∀ i : Nat, (iter M (j + 1) c).f (c.p + i) = w.getD i (blank n)) ∧
        ∀ x, x < c.p → (iter M (j + 1) c).f x = c.f x := by
  have hrep : Margin.Rep c.p c c.q ⟨[], c.f c.p, u⟩ := by
    refine Typed.rep_start c (c.f c.p :: u) fun i => ?_
    cases i with
    | zero =>
      show c.f (c.p + ((0 : Nat) : Int)) = c.f c.p
      rw [show c.p + ((0 : Nat) : Int) = c.p by omega]
    | succ i =>
      rw [show c.p + ((i + 1 : Nat) : Int) = c.p + 1 + (i : Int) by omega]
      exact hf i
  have hTr : ∀ N, Typed.Tr M tb N := fun N => Typed.tr_of_l N fun N' _ => Typed.lemma1 hC N'
  have hS := Typed.comp_sound hcomp
  -- Lemma 1 for the run on the front cell
  have hhalt : ∀ N, Margin.vrun M N c.q ⟨[], c.f c.p, u⟩ = .halt → a = .halts := by
    intro N hN
    obtain ⟨k, hk⟩ := (hTr N (c.f c.p) c.q u t hu).1 hN
    rcases hk with hk | hk
    · exact absurd hk (hS k).1
    · exact ((hS k).2 _ hk).symm
  have hback : ∀ N r w', Margin.vrun M N c.q ⟨[], c.f c.p, u⟩ = .back r w' →
      ∃ t', Typed.typeOf tb w' = some t' ∧ a = .returns r t' := by
    intro N r w' hN
    obtain ⟨k, hk⟩ := (hTr N (c.f c.p) c.q u t hu).2 r w' hN
    rcases hk with hk | ⟨t', ht', hk⟩
    · exact absurd hk (hS k).1
    · exact ⟨t', ht', ((hS k).2 _ hk).symm⟩
  cases a with
  | halts =>
    have hne : (Typed.Ans.halts : Typed.Ans m) ≠ .never := fun h => nomatch h
    obtain ⟨N, hN⟩ := blank_ends hC hE hu
      (walk_of_crun hne F false _ _ _ (comp_done hcomp hne))
    rcases hN with hN | ⟨r, w', hN⟩
    · obtain ⟨j, _, hj⟩ := Margin.run_halt N c c.q _ hrep hN
      exact ⟨j, hj⟩
    · obtain ⟨t', _, e⟩ := hback N r w' hN
      exact nomatch e
  | never =>
    intro j hj
    cases hv : Margin.vrun M (j + 1) c.q ⟨[], c.f c.p, u⟩ with
    | halt => exact nomatch hhalt _ hv
    | back r w' =>
      obtain ⟨t', _, e⟩ := hback _ r w' hv
      exact nomatch e
    | more q' t' => exact (Margin.run_more (j + 1) c c.q _ hrep q' t' hv).1 j (Nat.lt_succ_self j) hj
  | returns r t' =>
    have hne : (Typed.Ans.returns r t' : Typed.Ans m) ≠ .never := fun h => nomatch h
    obtain ⟨N, hN⟩ := blank_ends hC hE hu
      (walk_of_crun hne F false _ _ _ (comp_done hcomp hne))
    rcases hN with hN | ⟨r0, w', hN⟩
    · exact nomatch hhalt N hN
    · obtain ⟨t2, ht2, e⟩ := hback N r0 w' hN
      injection e with e1 e2
      subst e1
      subst e2
      obtain ⟨j, _, h3, h4, h5, h6, h7⟩ := Margin.run_back N c c.q _ hrep r w' hN
      exact ⟨j, h3, h4, h5, ⟨w', ht2, h6⟩, h7⟩

/-! ## The walk

Whichever half, the walk goes one front cell at a time. `FA` is what a run on
the front cell does; `walk` follows the walk over a list of cells, blanks
beyond, for a given number of front cells, adding up the bounds of the runs
for the escape; a walk that uses up its front cells has come round, since
it is given more of them than it has pairs once its list is read. -/

/-- What a run on the front cell does. -/
inductive FA (m : Nat) where
  | halts
  | never
  | escapes
  | returns (r : Fin m) (t : Nat)

/-- How a walk ends. -/
inductive WR where
  | halts
  | never
  | escapes (B : Nat)
  | cycles

/-- The pair of state `q` and trail type `t` is in the list `top`, by the
    code `t * m + q`. -/
def inS (top : List Bool) (q : Fin m) (t : Nat) : Bool :=
  top.getD (t * m + q.val) false

/-- The walk, front cell after front cell; `P` is the position of the front
    and `a` the bound so far. -/
def walk (nx : Fin m → Nat → Fin n → FA m) (bnd : Int → Nat) :
    Nat → List (Fin n) → Fin m → Nat → Int → Nat → WR
  | 0, _, _, _, _, _ => .cycles
  | k + 1, xs, q, t, P, a =>
    match nx q t (xs.headD (blank n)) with
    | .halts => .halts
    | .never => .never
    | .escapes => .escapes (a + bnd P)
    | .returns r t' => walk nx bnd k xs.tail r t' (P - 1) (a + bnd P)

/-- A half of a certificate, as the walk uses it: its step on pairs, its
    pairs, and what it knows of the trail behind the front at `P`, which is
    sound. `Bounded` says whether its runs come with bounds, as the wall's do;
    the wall is at cell `1`. -/
structure Half (M : TM m n) where
  nx : Fin m → Nat → Fin n → FA m
  top : List Bool
  bnd : Int → Nat
  Bounded : Prop
  Holds : Nat → (Int → Fin n) → Int → Prop
  closed : ∀ q t x r t', inS top q t = true → nx q t x = .returns r t' → inS top r t' = true
  sound : ∀ (c : PConf m n) (t : Nat), inS top c.q t = true → Holds t c.f c.p →
    match nx c.q t (c.f c.p) with
    | .halts => ∃ j, halting M (iter M j c)
    | .never => ∀ j, ¬ halting M (iter M j c)
    | .escapes => Bounded → ∃ j, j ≤ bnd c.p ∧
        (∀ i, i < j → (iter M i c).p ≤ 0 ∧ ¬ halting M (iter M i c)) ∧ (iter M j c).p = 1
    | .returns r t' => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
        (iter M (j + 1) c).q = r ∧ (iter M (j + 1) c).p = c.p - 1 ∧
        Holds t' (iter M (j + 1) c).f (c.p - 1) ∧
        (∀ x, x < c.p → (iter M (j + 1) c).f x = c.f x) ∧
        (Bounded → j + 1 ≤ bnd c.p ∧ ∀ i, i ≤ j → (iter M i c).p ≤ 0)

/-- Where the walk is: the state and the trail, and the cells from the front
    leftward are `xs` and then blanks. -/
structure Inv {M : TM m n} (H : Half M) (c : PConf m n) (t : Nat) (xs : List (Fin n)) :
    Prop where
  mem : inS H.top c.q t = true
  holds : H.Holds t c.f c.p
  cells : ∀ k : Nat, c.f (c.p - k) = xs.getD k (blank n)

theorem Inv.front {M : TM m n} {H : Half M} {c : PConf m n} {t : Nat} {xs : List (Fin n)}
    (h : Inv H c t xs) : c.f c.p = xs.headD (blank n) := by
  have := h.cells 0
  rw [show c.p - ((0 : Nat) : Int) = c.p by omega] at this
  rw [this, Margin.headD_eq_getD]

/-- One front cell of the walk. -/
theorem Inv.next {M : TM m n} {H : Half M} {c : PConf m n} {t : Nat} {xs : List (Fin n)}
    (h : Inv H c t xs) {r : Fin m} {t' : Nat}
    (hn : H.nx c.q t (xs.headD (blank n)) = .returns r t') :
    ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧ (iter M (j + 1) c).q = r ∧
      (iter M (j + 1) c).p = c.p - 1 ∧ Inv H (iter M (j + 1) c) t' xs.tail ∧
      (H.Bounded → j + 1 ≤ H.bnd c.p ∧ ∀ i, i ≤ j → (iter M i c).p ≤ 0) := by
  have hs := H.sound c t h.mem h.holds
  rw [h.front, hn] at hs
  obtain ⟨j, h1, h2, h3, h4, h5, h6⟩ := hs
  refine ⟨j, h1, h2, h3, ⟨?_, ?_, ?_⟩, h6⟩
  · rw [h2]
    exact H.closed _ _ _ _ _ h.mem hn
  · rw [h3]
    exact h4
  · intro k
    rw [h3, h5 _ (by omega), show c.p - 1 - (k : Int) = c.p - ((k + 1 : Nat) : Int) by omega,
      h.cells (k + 1), Margin.getD_tail]

theorem walk_halts {M : TM m n} (H : Half M) :
    ∀ (k : Nat) (xs : List (Fin n)) (c : PConf m n) (t : Nat) (P : Int) (a : Nat),
      Inv H c t xs → walk H.nx H.bnd k xs c.q t P a = .halts → ∃ j, halting M (iter M j c)
  | 0, _, _, _, _, _, _, hw => nomatch hw
  | k + 1, xs, c, t, P, a, hI, hw => by
    have hs := H.sound c t hI.mem hI.holds
    rw [hI.front] at hs
    simp only [walk] at hw
    cases hn : H.nx c.q t (xs.headD (blank n)) with
    | halts => rw [hn] at hs; exact hs
    | never => rw [hn] at hw; exact nomatch hw
    | escapes => rw [hn] at hw; exact nomatch hw
    | returns r t' =>
      rw [hn] at hw
      obtain ⟨j, _, h2, _, h4, _⟩ := hI.next hn
      rw [← h2] at hw
      obtain ⟨j', hj'⟩ := walk_halts H k xs.tail _ t' (P - 1) _ h4 hw
      refine ⟨j' + (j + 1), ?_⟩
      rw [iter_add]
      exact hj'

theorem walk_never {M : TM m n} (H : Half M) :
    ∀ (k : Nat) (xs : List (Fin n)) (c : PConf m n) (t : Nat) (P : Int) (a : Nat),
      Inv H c t xs → walk H.nx H.bnd k xs c.q t P a = .never → ∀ j, ¬ halting M (iter M j c)
  | 0, _, _, _, _, _, _, hw => nomatch hw
  | k + 1, xs, c, t, P, a, hI, hw => by
    have hs := H.sound c t hI.mem hI.holds
    rw [hI.front] at hs
    simp only [walk] at hw
    cases hn : H.nx c.q t (xs.headD (blank n)) with
    | halts => rw [hn] at hw; exact nomatch hw
    | never => rw [hn] at hs; exact hs
    | escapes => rw [hn] at hw; exact nomatch hw
    | returns r t' =>
      rw [hn] at hw
      obtain ⟨j, h1, h2, _, h4, _⟩ := hI.next hn
      rw [← h2] at hw
      have hrest := walk_never H k xs.tail _ t' (P - 1) _ h4 hw
      intro i
      by_cases hi : i ≤ j
      · exact h1 i hi
      · have e : i = (i - (j + 1)) + (j + 1) := by omega
        rw [e, iter_add]
        exact hrest _

/-- A walk that escapes: the head first reaches the cell `1` within the
    bound it adds up, never above `0` and not halting before. -/
theorem walk_escapes {M : TM m n} (H : Half M) (hB : H.Bounded) :
    ∀ (k : Nat) (xs : List (Fin n)) (c : PConf m n) (t : Nat) (a B : Nat),
      Inv H c t xs → walk H.nx H.bnd k xs c.q t c.p a = .escapes B →
      ∃ j, a + j ≤ B ∧ (∀ i, i < j → (iter M i c).p ≤ 0 ∧ ¬ halting M (iter M i c)) ∧
        (iter M j c).p = 1
  | 0, _, _, _, _, _, _, hw => nomatch hw
  | k + 1, xs, c, t, a, B, hI, hw => by
    have hs := H.sound c t hI.mem hI.holds
    rw [hI.front] at hs
    simp only [walk] at hw
    cases hn : H.nx c.q t (xs.headD (blank n)) with
    | halts => rw [hn] at hw; exact nomatch hw
    | never => rw [hn] at hw; exact nomatch hw
    | escapes =>
      rw [hn] at hw hs
      injection hw with e
      obtain ⟨j, hj, h1, h2⟩ := hs hB
      exact ⟨j, by omega, h1, h2⟩
    | returns r t' =>
      rw [hn] at hw
      obtain ⟨j, h1, h2, h3, h4, h6⟩ := hI.next hn
      obtain ⟨hb, hp⟩ := h6 hB
      rw [← h2, ← h3] at hw
      obtain ⟨j', hj', hi', hp'⟩ := walk_escapes H hB k xs.tail _ t' _ B h4 hw
      refine ⟨j' + (j + 1), by omega, fun i hi => ?_, by rw [iter_add]; exact hp'⟩
      by_cases hij : i ≤ j
      · exact ⟨hp i hij, h1 i hij⟩
      · have e : i = (i - (j + 1)) + (j + 1) := by omega
        rw [e, iter_add]
        exact hi' _ (by omega)

/-! ## A walk that comes round -/

/-- The walk's step over a blank cell, on pairs; a pair that does not return
    stays. -/
def gstep (nx : Fin m → Nat → Fin n → FA m) (p : Fin m × Nat) : Fin m × Nat :=
  match nx p.1 p.2 (blank n) with
  | .returns r t' => (r, t')
  | _ => p

def gseq (nx : Fin m → Nat → Fin n → FA m) (p : Fin m × Nat) : Nat → Fin m × Nat
  | 0 => p
  | k + 1 => gstep nx (gseq nx p k)

theorem gseq_succ' (nx : Fin m → Nat → Fin n → FA m) :
    ∀ (k : Nat) (p : Fin m × Nat), gseq nx p (k + 1) = gseq nx (gstep nx p) k
  | 0, _ => rfl
  | k + 1, p => by
    show gstep nx (gseq nx p (k + 1)) = gstep nx (gseq nx (gstep nx p) k)
    rw [gseq_succ' nx k p]

theorem gseq_add (nx : Fin m → Nat → Fin n → FA m) (p : Fin m × Nat) :
    ∀ (i j : Nat), gseq nx p (i + j) = gseq nx (gseq nx p j) i
  | 0, j => by rw [Nat.zero_add]; rfl
  | i + 1, j => by
    rw [Nat.succ_add]
    show gstep nx (gseq nx p (i + j)) = gstep nx (gseq nx (gseq nx p j) i)
    rw [gseq_add nx p i j]

def IsRet (nx : Fin m → Nat → Fin n → FA m) (p : Fin m × Nat) : Prop :=
  ∃ r t', nx p.1 p.2 (blank n) = .returns r t'

theorem walk_cycles_ret {nx : Fin m → Nat → Fin n → FA m} {bnd : Int → Nat} :
    ∀ (k : Nat) (q : Fin m) (t : Nat) (P : Int) (a : Nat), walk nx bnd k [] q t P a = .cycles →
      ∀ i, i < k → IsRet nx (gseq nx (q, t) i)
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, q, t, P, a, hw, i, hi => by
    simp only [walk] at hw
    cases hn : nx q t ((([] : List (Fin n))).headD (blank n)) with
    | halts => rw [hn] at hw; exact nomatch hw
    | never => rw [hn] at hw; exact nomatch hw
    | escapes => rw [hn] at hw; exact nomatch hw
    | returns r t' =>
      rw [hn] at hw
      cases i with
      | zero => exact ⟨r, t', hn⟩
      | succ i =>
        have hg : gstep nx (q, t) = (r, t') := by
          show (match nx q t (blank n) with
            | .returns r t' => (r, t')
            | _ => (q, t)) = (r, t')
          rw [show nx q t (blank n) = .returns r t' from hn]
        rw [gseq_succ', hg]
        exact walk_cycles_ret k r t' (P - 1) _ hw i (by omega)

theorem gseq_mem {M : TM m n} (H : Half M) (p : Fin m × Nat) (hp : inS H.top p.1 p.2 = true) :
    ∀ k, inS H.top (gseq H.nx p k).1 (gseq H.nx p k).2 = true
  | 0 => hp
  | k + 1 => by
    have ih := gseq_mem H p hp k
    show inS H.top (gstep H.nx (gseq H.nx p k)).1 (gstep H.nx (gseq H.nx p k)).2 = true
    unfold gstep
    cases hn : H.nx (gseq H.nx p k).1 (gseq H.nx p k).2 (blank n) with
    | returns r t' => exact H.closed _ _ _ r t' ih hn
    | halts => exact ih
    | never => exact ih
    | escapes => exact ih

/-- A walk over blanks that returns at its first `top.length` cells returns
    at every cell: two of its first pairs are the same. -/
theorem ret_forever {M : TM m n} (H : Half M) (p : Fin m × Nat)
    (hp : inS H.top p.1 p.2 = true)
    (hr : ∀ i, i < H.top.length → IsRet H.nx (gseq H.nx p i)) : ∀ k, IsRet H.nx (gseq H.nx p k) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  let code : Nat → Nat := fun i => (gseq H.nx p i).2 * m + (gseq H.nx p i).1.val
  have hlt : ∀ i, i ≤ H.top.length → code i < H.top.length := fun i _ =>
    Typed.lt_of_getD_true _ _ (gseq_mem H p hp i)
  obtain ⟨a, b, hab, hb, he⟩ := exists_repeat_nat H.top.length code hlt
  have hsame : gseq H.nx p a = gseq H.nx p b := by
    obtain ⟨e1, e2⟩ := Typed.mul_add_inj (gseq H.nx p a).1.isLt (gseq H.nx p b).1.isLt he
    exact Prod.ext (Fin.ext e2) e1
  have hback : ∀ k, ∃ k', k' < b ∧ gseq H.nx p k = gseq H.nx p k' := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      by_cases hk : k < b
      · exact ⟨k, hk, rfl⟩
      · have e1 : gseq H.nx p k = gseq H.nx p ((k - b) + a) := by
          rw [show k = (k - b) + b by omega, gseq_add, gseq_add, ← hsame,
            show k - b + b - b = k - b by omega]
        obtain ⟨k', hk', e2⟩ := ih ((k - b) + a) (by omega)
        exact ⟨k', hk', e1.trans e2⟩
  intro k
  obtain ⟨k', hk', e⟩ := hback k
  rw [e]
  exact hr k' (by omega)

/-- A walk over blanks that returns at every cell runs for ever. -/
theorem never_of_ret {M : TM m n} (H : Half M) (p : Fin m × Nat)
    (hr : ∀ k, IsRet H.nx (gseq H.nx p k)) :
    ∀ (k : Nat) (c : PConf m n), c.q = p.1 → Inv H c p.2 [] →
      ∃ τ, k ≤ τ ∧ (∀ i, i < τ → ¬ halting M (iter M i c)) ∧
        (iter M τ c).q = (gseq H.nx p k).1 ∧ Inv H (iter M τ c) (gseq H.nx p k).2 [] := by
  intro k
  induction k with
  | zero => intro c hq hI; exact ⟨0, Nat.le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i), hq, hI⟩
  | succ k ih =>
    intro c hq hI
    obtain ⟨τ, hτ, h1, h2, h3⟩ := ih c hq hI
    obtain ⟨r, t', hn⟩ := hr k
    have hn' : H.nx (iter M τ c).q (gseq H.nx p k).2 (([] : List (Fin n)).headD (blank n)) =
        .returns r t' := by rw [h2]; exact hn
    obtain ⟨j, g1, g2, _, g4, _⟩ := h3.next hn'
    have hg : gseq H.nx p (k + 1) = (r, t') := by
      show gstep H.nx (gseq H.nx p k) = (r, t')
      unfold gstep
      rw [hn]
    refine ⟨(j + 1) + τ, by omega, fun i hi => ?_, ?_, ?_⟩
    · by_cases hiτ : i < τ
      · exact h1 i hiτ
      · have e : i = (i - τ) + τ := by omega
        rw [e, iter_add]
        exact g1 _ (by omega)
    · rw [iter_add, g2, hg]
    · rw [iter_add, hg]
      exact g4

theorem walk_cycles {M : TM m n} (H : Half M) :
    ∀ (xs : List (Fin n)) (c : PConf m n) (t : Nat) (P : Int) (a : Nat), Inv H c t xs →
      walk H.nx H.bnd (xs.length + H.top.length) xs c.q t P a = .cycles →
      ∀ j, ¬ halting M (iter M j c)
  | [], c, t, P, a, hI, hw => by
    rw [List.length_nil, Nat.zero_add] at hw
    have hr := ret_forever H (c.q, t) hI.mem (walk_cycles_ret _ c.q t P a hw)
    intro j hj
    obtain ⟨τ, hτ, h1, _⟩ := never_of_ret H (c.q, t) hr (j + 1) c rfl hI
    exact h1 j (by omega) hj
  | x :: xs, c, t, P, a, hI, hw => by
    rw [List.length_cons, show xs.length + 1 + H.top.length = (xs.length + H.top.length) + 1 by
      omega] at hw
    simp only [walk] at hw
    cases hn : H.nx c.q t ((x :: xs).headD (blank n)) with
    | halts => rw [hn] at hw; exact nomatch hw
    | never => rw [hn] at hw; exact nomatch hw
    | escapes => rw [hn] at hw; exact nomatch hw
    | returns r t' =>
      rw [hn] at hw
      obtain ⟨j, h1, h2, _, h4, _⟩ := hI.next hn
      rw [← h2] at hw
      have hrest := walk_cycles H xs _ t' (P - 1) _ h4 hw
      intro i
      by_cases hi : i ≤ j
      · exact h1 i hi
      · have e : i = (i - (j + 1)) + (j + 1) := by omega
        rw [e, iter_add]
        exact hrest _

theorem walk_ne_escapes {nx : Fin m → Nat → Fin n → FA m} {bnd : Int → Nat}
    (h : ∀ q t x, nx q t x ≠ .escapes) :
    ∀ (k : Nat) (xs : List (Fin n)) (q : Fin m) (t : Nat) (P : Int) (a B : Nat),
      walk nx bnd k xs q t P a ≠ .escapes B
  | 0, _, _, _, _, _, _, hw => nomatch hw
  | k + 1, xs, q, t, P, a, B, hw => by
    simp only [walk] at hw
    cases hn : nx q t (xs.headD (blank n)) with
    | halts => rw [hn] at hw; exact nomatch hw
    | never => rw [hn] at hw; exact nomatch hw
    | escapes => exact h _ _ _ hn
    | returns r t' =>
      rw [hn] at hw
      exact walk_ne_escapes h k xs.tail r t' (P - 1) _ B hw

/-! ## The two halves -/

theorem lt_of_inS {top : List Bool} {q : Fin m} {t : Nat} (h : inS top q t = true) :
    t < top.length := by
  have h1 := Typed.lt_of_getD_true top _ h
  have h2 : t ≤ t * m := Nat.le_mul_of_pos_right t (Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt)
  omega

/-- `f q t` for the pairs of the list from index `i` on, the pair of index
    `t * m + q` being `(q, t)`. One pass over the list: indexing it afresh for
    every pair, as `inS` does, made this check most of the kernel's work on
    the larger certificates (seconds and gigabytes each). -/
def allTGo (f : Fin m → Nat → Bool) : Nat → List Bool → Bool
  | _, [] => true
  | i, b :: bs =>
    (!b || (if h : 0 < m then f ⟨i % m, Nat.mod_lt i h⟩ (i / m) else true)) && allTGo f (i + 1) bs

theorem allTGo_spec {f : Fin m → Nat → Bool} :
    ∀ (i : Nat) (l : List Bool), allTGo f i l = true → ∀ (j : Nat), l.getD j false = true →
      ∀ (q : Fin m) (t : Nat), q.val = (i + j) % m → t = (i + j) / m → f q t = true
  | _, [], _, j, hj, _, _, _, _ => by
    rw [List.getD_nil] at hj
    exact Bool.noConfusion hj
  | i, b :: bs, h, j, hj, q, t, hq, ht => by
    have h' : ((!b || (if h : 0 < m then f ⟨i % m, Nat.mod_lt i h⟩ (i / m) else true)) &&
        allTGo f (i + 1) bs) = true := h
    rw [Bool.and_eq_true] at h'
    cases j with
    | zero =>
      have hb : b = true := hj
      rw [hb] at h'
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
      have h1 := h'.1
      rw [Bool.not_true, Bool.false_or, dif_pos hm] at h1
      have e : q = ⟨i % m, Nat.mod_lt i hm⟩ := Fin.ext (by rw [hq]; rfl)
      rw [e, ht]
      exact h1
    | succ j =>
      rw [List.getD_cons_succ] at hj
      exact allTGo_spec (i + 1) bs h'.2 j hj q t (by rw [hq]; congr 1; omega)
        (by rw [ht]; congr 1; omega)

/-- `f q t` for every pair of `top`. -/
def allT (top : List Bool) (f : Fin m → Nat → Bool) : Bool := allTGo f 0 top

theorem allT_spec {top : List Bool} {f : Fin m → Nat → Bool} (h : allT top f = true) {q : Fin m}
    {t : Nat} (hm : inS top q t = true) : f q t = true := by
  have hpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  refine allTGo_spec 0 top h (t * m + q.val) hm q t ?_ ?_
  · rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
  · rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt q.isLt,
      Nat.zero_add]

/-- The step of the wall half. -/
def wnx (M : TM m n) (tb : WTable m n) (F : Nat) (q : Fin m) (t : Nat) (x : Fin n) : FA m :=
  match wcomp M tb F x q t with
  | some .halts => .halts
  | some .never => .never
  | some .escapes => .escapes
  | some (.returns r t') => .returns r t'
  | none => .never

def wbnd (F : Nat) (P : Int) : Nat := vb F ((-P).toNat + 1)

/-- The pairs of the wall half: every start, and for each pair and front cell
    a run that `wcomp` answers, landing on a pair of the list. -/
def wclosB (M : TM m n) (tb : WTable m n) (F : Nat) (top : List Bool) : Bool :=
  (List.finRange m).all (fun q => inS top q 0) &&
    allT top fun q t => (List.finRange n).all fun x =>
      match wcomp M tb F x q t with
      | none => false
      | some (.returns r t') => inS top r t'
      | some _ => true

omit [NeZero n] in
theorem wclos_spec {M : TM m n} {tb : WTable m n} {F : Nat} {top : List Bool}
    (h : wclosB M tb F top = true) {q : Fin m} {t : Nat} (hm : inS top q t = true) (x : Fin n) :
    ∃ a, wcomp M tb F x q t = some a ∧ ∀ r t', a = .returns r t' → inS top r t' = true := by
  unfold wclosB at h
  rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 (allT_spec h.2 hm) x (List.mem_finRange x)
  cases hc : wcomp M tb F x q t with
  | none => rw [hc] at h1; exact Bool.noConfusion h1
  | some a =>
    refine ⟨a, rfl, fun r t' e => ?_⟩
    rw [hc, e] at h1
    exact h1

omit [NeZero n] in
theorem wclos_start {M : TM m n} {tb : WTable m n} {F : Nat} {top : List Bool}
    (h : wclosB M tb F top = true) (q : Fin m) : inS top q 0 = true := by
  unfold wclosB at h
  rw [Bool.and_eq_true] at h
  exact List.all_eq_true.1 h.1 q (List.mem_finRange q)

/-- The wall half: the trail behind a front at `P ≤ 0` fills `[P + 1, 1)`. -/
def wallHalf {M : TM m n} {tb : WTable m n} {F : Nat} {top : List Bool} (hC : WConsistent M tb F)
    (hCl : wclosB M tb F top = true) : Half M where
  nx := wnx M tb F
  top := top
  bnd := wbnd F
  Bounded := True
  Holds t f P := P ≤ 0 ∧ WHolds tb t f (P + 1) (-P).toNat
  closed q t x r t' hm hn := by
    obtain ⟨a, ha, hr⟩ := wclos_spec hCl hm x
    unfold wnx at hn
    rw [ha] at hn
    cases a with
    | returns r0 t0 =>
      injection hn with e1 e2
      subst e1
      subst e2
      exact hr r0 t0 rfl
    | halts => exact nomatch hn
    | never => exact nomatch hn
    | escapes => exact nomatch hn
  sound c t hm hH := by
    obtain ⟨hP, hW⟩ := hH
    obtain ⟨a, ha, _⟩ := wclos_spec hCl hm (c.f c.p)
    have hl : c.p + ((-c.p).toNat : Int) = 0 := by omega
    have hV := comp_ok (wall_visit hC _) c t hW ha
    show match wnx M tb F c.q t (c.f c.p) with
      | .halts => ∃ j, halting M (iter M j c)
      | .never => ∀ j, ¬ halting M (iter M j c)
      | .escapes => True → ∃ j, j ≤ wbnd F c.p ∧
          (∀ i, i < j → (iter M i c).p ≤ 0 ∧ ¬ halting M (iter M i c)) ∧ (iter M j c).p = 1
      | .returns r t' => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
          (iter M (j + 1) c).q = r ∧ (iter M (j + 1) c).p = c.p - 1 ∧
          (c.p - 1 ≤ 0 ∧ WHolds tb t' (iter M (j + 1) c).f (c.p - 1 + 1) (-(c.p - 1)).toNat) ∧
          (∀ x, x < c.p → (iter M (j + 1) c).f x = c.f x) ∧
          (True → j + 1 ≤ wbnd F c.p ∧ ∀ i, i ≤ j → (iter M i c).p ≤ 0)
    unfold wnx
    rw [ha]
    cases a with
    | halts =>
      obtain ⟨j, _, _, h2⟩ := hV
      exact ⟨j, h2⟩
    | never =>
      intro j
      exact (hV j).2.2
    | escapes =>
      intro _
      obtain ⟨j, hj, h1, h2⟩ := hV
      refine ⟨j, hj, fun i hi => ?_, by rw [h2]; omega⟩
      obtain ⟨_, g2, g3⟩ := h1 i hi
      exact ⟨by omega, g3⟩
    | returns r t' =>
      obtain ⟨j, hj, h1, h2, h3, h4⟩ := hV
      cases j with
      | zero =>
        have : (iter M 0 c).p = c.p := rfl
        exfalso; omega
      | succ j =>
        refine ⟨j, fun i hi => (h1 i (by omega)).2.2, h3, h2, ⟨by omega, ?_⟩, ?_, fun _ => ⟨hj, ?_⟩⟩
        · rw [show c.p - 1 + 1 = c.p by omega, show (-(c.p - 1)).toNat = (-c.p).toNat + 1 by omega]
          exact h4
        · intro x hx
          exact frame (j + 1) fun i hi e => by
            have := (h1 i hi).1
            omega
        · intro i hi
          have := (h1 i (by omega)).2.1
          omega

/-- The step of the blank half. -/
def bnx (M : TM m n) (tb : Typed.Table m n) (F : Nat) (q : Fin m) (t : Nat) (x : Fin n) : FA m :=
  match Typed.comp M tb F x q t with
  | some .halts => .halts
  | some .never => .never
  | some (.returns r t') => .returns r t'
  | none => .never

omit [NeZero n] in
theorem bnx_ne_escapes (M : TM m n) (tb : Typed.Table m n) (F : Nat) (q : Fin m) (t : Nat)
    (x : Fin n) : bnx M tb F q t x ≠ .escapes := by
  unfold bnx
  cases Typed.comp M tb F x q t with
  | none => exact fun h => nomatch h
  | some a => cases a <;> exact fun h => nomatch h

/-- The pairs of the blank half: every start, and for each pair and front
    cell a run that `Typed.comp` answers, landing on a pair of the list. -/
def bclosB (M : TM m n) (tb : Typed.Table m n) (F : Nat) (top : List Bool) : Bool :=
  (List.finRange m).all (fun q => inS top q 0) &&
    allT top fun q t => (List.finRange n).all fun x =>
      match Typed.comp M tb F x q t with
      | none => false
      | some (.returns r t') => inS top r t'
      | some _ => true

omit [NeZero n] in
theorem bclos_spec {M : TM m n} {tb : Typed.Table m n} {F : Nat} {top : List Bool}
    (h : bclosB M tb F top = true) {q : Fin m} {t : Nat} (hm : inS top q t = true) (x : Fin n) :
    ∃ a, Typed.comp M tb F x q t = some a ∧ ∀ r t', a = .returns r t' → inS top r t' = true := by
  unfold bclosB at h
  rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 (allT_spec h.2 hm) x (List.mem_finRange x)
  cases hc : Typed.comp M tb F x q t with
  | none => rw [hc] at h1; exact Bool.noConfusion h1
  | some a =>
    refine ⟨a, rfl, fun r t' e => ?_⟩
    rw [hc, e] at h1
    exact h1

omit [NeZero n] in
theorem bclos_start {M : TM m n} {tb : Typed.Table m n} {F : Nat} {top : List Bool}
    (h : bclosB M tb F top = true) (q : Fin m) : inS top q 0 = true := by
  unfold bclosB at h
  rw [Bool.and_eq_true] at h
  exact List.all_eq_true.1 h.1 q (List.mem_finRange q)

/-- The blank half: the trail behind a front at `P` is a typed word from
    `P + 1` on, blanks beyond. -/
def blankHalf {M : TM m n} {tb : Typed.Table m n} {F : Nat} {top : List Bool}
    (hC : Typed.Consistent M tb F) (hE : Grow.EndsAll M tb)
    (hCl : bclosB M tb F top = true) : Half M where
  nx := bnx M tb F
  top := top
  bnd _ := 0
  Bounded := False
  Holds t f P := ∃ u, Typed.typeOf tb u = some t ∧ ∀ i : Nat, f (P + 1 + i) = u.getD i (blank n)
  closed q t x r t' hm hn := by
    obtain ⟨a, ha, hr⟩ := bclos_spec hCl hm x
    unfold bnx at hn
    rw [ha] at hn
    cases a with
    | returns r0 t0 =>
      injection hn with e1 e2
      subst e1
      subst e2
      exact hr r0 t0 rfl
    | halts => exact nomatch hn
    | never => exact nomatch hn
  sound c t hm hH := by
    obtain ⟨u, hu, hf⟩ := hH
    obtain ⟨a, ha, _⟩ := bclos_spec hCl hm (c.f c.p)
    have hF := blank_front hC hE c t u hu hf ha
    show match bnx M tb F c.q t (c.f c.p) with
      | .halts => ∃ j, halting M (iter M j c)
      | .never => ∀ j, ¬ halting M (iter M j c)
      | .escapes => False → _
      | .returns r t' => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
          (iter M (j + 1) c).q = r ∧ (iter M (j + 1) c).p = c.p - 1 ∧
          (∃ u, Typed.typeOf tb u = some t' ∧
            ∀ i : Nat, (iter M (j + 1) c).f (c.p - 1 + 1 + i) = u.getD i (blank n)) ∧
          (∀ x, x < c.p → (iter M (j + 1) c).f x = c.f x) ∧ (False → _)
    unfold bnx
    rw [ha]
    cases a with
    | halts => exact hF
    | never => exact hF
    | returns r t' =>
      obtain ⟨j, h1, h2, h3, ⟨w, hw', h4⟩, h5⟩ := hF
      refine ⟨j, h1, h2, h3, ⟨w, hw', fun i => ?_⟩, h5, fun h => h.elim⟩
      rw [show c.p - 1 + 1 = c.p by omega]
      exact h4 i

/-! ## The decision

With the cells right of the head all blank, the walk over the blank half
decides. Otherwise the walk over the wall half halts, runs for ever, or
escapes: the head reaches the first cell right of where it started. Then the
machine is run to that moment, which the bounds of the wall half find, and
the decision starts again there, with one cell fewer on the right. -/

/-- The first of the next `k + 1` configurations with the head on cell `1`. -/
def hit (M : TM m n) : Nat → PConf m n → Option (PConf m n)
  | 0, c => if c.p = 1 then some c else none
  | k + 1, c => if c.p = 1 then some c else hit M k (next M c)

omit [NeZero n] in
theorem hit_spec {M : TM m n} :
    ∀ (k : Nat) (c c' : PConf m n), hit M k c = some c' →
      ∃ j, j ≤ k ∧ c' = iter M j c ∧ (iter M j c).p = 1 ∧ ∀ i, i < j → (iter M i c).p ≠ 1
  | 0, c, c', h => by
    unfold hit at h
    by_cases hp : c.p = 1
    · rw [if_pos hp] at h
      exact ⟨0, Nat.le_refl 0, (Option.some.inj h).symm, hp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [if_neg hp] at h
      exact nomatch h
  | k + 1, c, c', h => by
    unfold hit at h
    by_cases hp : c.p = 1
    · rw [if_pos hp] at h
      exact ⟨0, Nat.zero_le _, (Option.some.inj h).symm, hp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [if_neg hp] at h
      obtain ⟨j, hj, e, h1, h2⟩ := hit_spec k (next M c) c' h
      refine ⟨j + 1, by omega, by rw [iter_succ']; exact e, by rw [iter_succ']; exact h1, ?_⟩
      intro i hi
      cases i with
      | zero => exact hp
      | succ i =>
        rw [iter_succ']
        exact h2 i (by omega)

omit [NeZero n] in
theorem hit_some {M : TM m n} :
    ∀ (k : Nat) (c : PConf m n) (j : Nat), j ≤ k → (iter M j c).p = 1 → ∃ c', hit M k c = some c'
  | 0, c, j, hj, hp => by
    have e : j = 0 := by omega
    subst e
    have hp' : c.p = 1 := hp
    unfold hit
    rw [if_pos hp']
    exact ⟨c, rfl⟩
  | k + 1, c, j, hj, hp => by
    unfold hit
    by_cases hc : c.p = 1
    · rw [if_pos hc]
      exact ⟨c, rfl⟩
    · rw [if_neg hc]
      cases j with
      | zero => exact absurd hp hc
      | succ j =>
        rw [iter_succ'] at hp
        exact hit_some k (next M c) j (by omega) hp

omit [NeZero n] in
/-- A step moves the head by at most one cell. -/
theorem iter_p_ge (M : TM m n) (c : PConf m n) : ∀ i : Nat, c.p - i ≤ (iter M i c).p
  | 0 => by show c.p - ((0 : Nat) : Int) ≤ c.p; omega
  | i + 1 => by
    have ih := iter_p_ge M c i
    show c.p - ((i + 1 : Nat) : Int) ≤ (next M (iter M i c)).p
    rcases next_p M (iter M i c) with h | h | h <;> omega

/-- The tape of a configuration with the head on cell `1`: `L` cells left of
    it, and `right` beyond. -/
def mkTape (c : PConf m n) (L : Nat) (right : List (Fin n)) : Tape n :=
  ⟨(List.range L).map fun k : Nat => c.f (-(k : Int)), c.f 1, right⟩

omit [NeZero n] in
theorem getD_map_range (g : Nat → Fin n) (d : Fin n) :
    ∀ (L k : Nat), ((List.range L).map g).getD k d = if k < L then g k else d := by
  intro L k
  by_cases h : k < L
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

theorem cell_zero_neg (tp : Tape n) (k : Nat) :
    tp.cell 0 (0 - (k : Int)) = (tp.head :: tp.left).getD k (blank n) := by
  unfold Tape.cell
  cases k with
  | zero => rw [if_pos (by omega)]; rfl
  | succ k =>
    rw [if_neg (by omega), if_pos (by omega), List.getD_cons_succ,
      show (0 - (0 - ((k + 1 : Nat) : Int)) - 1).toNat = k by omega]

theorem cell_zero_pos (tp : Tape n) (i : Nat) :
    tp.cell 0 (0 + 1 + (i : Int)) = tp.right.getD i (blank n) := by
  unfold Tape.cell
  rw [if_neg (by omega), if_neg (by omega), show (0 + 1 + (i : Int) - 0 - 1).toNat = i by omega]

/-- The machine halts from a tape when it halts from it at any position. -/
theorem halts_iff (M : TM m n) (q : Fin m) (tp : Tape n) (p : Int) :
    HaltsFrom M q tp ↔ ∃ j, halting M (iter M j (PConf.ofTape q p tp)) := by
  constructor
  · rintro ⟨k, hk⟩
    exact PConf.halting_of_run M k q tp p hk
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, PConf.run_of_halting M j q tp p hj⟩

/-- The decision over a blank trail. -/
def blankDec (nx : Fin m → Nat → Fin n → FA m) (bnd : Int → Nat) (top : List Bool) (q : Fin m)
    (tp : Tape n) : Bool :=
  match walk nx bnd ((tp.head :: tp.left).length + top.length) (tp.head :: tp.left) q 0 0 0 with
  | .halts => true
  | _ => false

/-- The decision, with one call for each cell of `tp.right` at most. -/
def decR (M : TM m n) (bnx wnx : Fin m → Nat → Fin n → FA m) (bb wb : Int → Nat)
    (btop wtop : List Bool) : Nat → Fin m → Tape n → Bool
  | 0, q, tp =>
    if tp.right.all (fun y => decide (y = blank n)) then blankDec bnx bb btop q tp else false
  | f + 1, q, tp =>
    if tp.right.all (fun y => decide (y = blank n)) then blankDec bnx bb btop q tp
    else
      match walk wnx wb ((tp.head :: tp.left).length + wtop.length) (tp.head :: tp.left) q 0 0 0
      with
      | .halts => true
      | .escapes B =>
        match hit M B (PConf.ofTape q 0 tp) with
        | some c' => decR M bnx wnx bb wb btop wtop f c'.q (mkTape c' (tp.left.length + B + 1)
            tp.right.tail)
        | none => false
      | _ => false

theorem start_inv {M : TM m n} (H : Half M) (q : Fin m) (tp : Tape n)
    (hm : inS H.top q 0 = true) (hh : H.Holds 0 (tp.cell 0) 0) :
    Inv H (PConf.ofTape q 0 tp) 0 (tp.head :: tp.left) :=
  ⟨hm, hh, fun k => cell_zero_neg tp k⟩

/-- The decision over a blank trail is right. -/
theorem blankDec_spec {M : TM m n} (H : Half M) (hesc : ∀ q t x, H.nx q t x ≠ .escapes)
    (hstart : ∀ q : Fin m, inS H.top q 0 = true)
    (hblank : ∀ f : Int → Fin n, (∀ i : Nat, f (0 + 1 + i) = blank n) → H.Holds 0 f 0)
    (q : Fin m) (tp : Tape n) (hr : tp.right.all (fun y => decide (y = blank n)) = true) :
    blankDec H.nx H.bnd H.top q tp = true ↔ HaltsFrom M q tp := by
  have hI := start_inv H q tp (hstart q) (hblank _ fun i => by
    rw [cell_zero_pos]
    exact Margin.getD_of_all_blank _ i hr)
  rw [halts_iff M q tp 0]
  unfold blankDec
  cases hw : walk H.nx H.bnd ((tp.head :: tp.left).length + H.top.length) (tp.head :: tp.left) q
    0 0 0 with
  | halts => exact ⟨fun _ => walk_halts H _ _ _ 0 0 0 hI hw, fun _ => rfl⟩
  | never =>
    refine ⟨(fun h => nomatch h), fun ⟨j, hj⟩ => absurd hj ?_⟩
    exact walk_never H _ _ _ 0 0 0 hI hw j
  | cycles =>
    refine ⟨(fun h => nomatch h), fun ⟨j, hj⟩ => absurd hj ?_⟩
    exact walk_cycles H _ _ 0 0 0 hI hw j
  | escapes B => exact absurd hw (walk_ne_escapes hesc _ _ _ _ _ _ B)

/-- The configuration the decision starts again from is the tape it builds. -/
theorem mkTape_eq {M : TM m n} {q : Fin m} {tp : Tape n} {B j : Nat} {c' : PConf m n}
    (hj : j ≤ B) (he : c' = iter M j (PConf.ofTape q 0 tp)) (hp : c'.p = 1)
    (hb : ∀ i, i < j → (iter M i (PConf.ofTape q 0 tp)).p ≤ 0) :
    PConf.ofTape c'.q 1 (mkTape c' (tp.left.length + B + 1) tp.right.tail) = c' := by
  refine PConf.ext' rfl hp.symm fun x => ?_
  show (mkTape c' (tp.left.length + B + 1) tp.right.tail).cell 1 x = c'.f x
  have hframe : ∀ y, (∀ i, i < j → (iter M i (PConf.ofTape q 0 tp)).p ≠ y) →
      c'.f y = tp.cell 0 y := fun y h => by
    rw [he, frame j h]
    rfl
  unfold Tape.cell
  by_cases h1 : x = 1
  · rw [if_pos h1, h1]
    rfl
  · rw [if_neg h1]
    by_cases h2 : x < 1
    · rw [if_pos h2]
      show ((List.range (tp.left.length + B + 1)).map fun k : Nat => c'.f (-(k : Int))).getD
        (1 - x - 1).toNat (blank n) = c'.f x
      rw [getD_map_range]
      by_cases h3 : (1 - x - 1).toNat < tp.left.length + B + 1
      · rw [if_pos h3, show -(((1 - x - 1).toNat : Nat) : Int) = x by omega]
      · rw [if_neg h3, hframe x fun i hi e => by
          have := iter_p_ge M (PConf.ofTape q 0 tp) i
          have : (PConf.ofTape q 0 tp).p = 0 := rfl
          omega]
        exact (Tape.cell_left tp 0 x (by omega)).symm
    · rw [if_neg h2, hframe x fun i hi e => by
        have := hb i hi
        omega]
      show tp.right.tail.getD (x - 1 - 1).toNat (blank n) = tp.cell 0 x
      unfold Tape.cell
      rw [if_neg (by omega), if_neg (by omega), Margin.getD_tail,
        show (x - 1 - 1).toNat + 1 = (x - 0 - 1).toNat by omega]

/-- The decision is right while it has a call for each cell of `tp.right`. -/
theorem decR_spec {M : TM m n} (HB HW : Half M) (hW : HW.Bounded)
    (hesc : ∀ q t x, HB.nx q t x ≠ .escapes)
    (hBs : ∀ q : Fin m, inS HB.top q 0 = true) (hWs : ∀ q : Fin m, inS HW.top q 0 = true)
    (hBh : ∀ f : Int → Fin n, (∀ i : Nat, f (0 + 1 + i) = blank n) → HB.Holds 0 f 0)
    (hWh : ∀ f : Int → Fin n, HW.Holds 0 f 0) :
    ∀ (k : Nat) (q : Fin m) (tp : Tape n), tp.right.length < k →
      (decR M HB.nx HW.nx HB.bnd HW.bnd HB.top HW.top k q tp = true ↔ HaltsFrom M q tp) := by
  intro k
  induction k with
  | zero => intro q tp h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro q tp hlen
    unfold decR
    by_cases hr : tp.right.all (fun y => decide (y = blank n)) = true
    · rw [if_pos hr]
      exact blankDec_spec HB hesc hBs hBh q tp hr
    · rw [if_neg hr]
      have hI := start_inv HW q tp (hWs q) (hWh _)
      rw [halts_iff M q tp 0]
      cases hw : walk HW.nx HW.bnd ((tp.head :: tp.left).length + HW.top.length)
        (tp.head :: tp.left) q 0 0 0 with
      | halts => exact ⟨fun _ => walk_halts HW _ _ _ 0 0 0 hI hw, fun _ => rfl⟩
      | never =>
        refine ⟨(fun h => nomatch h), fun ⟨j, hj⟩ => absurd hj ?_⟩
        exact walk_never HW _ _ _ 0 0 0 hI hw j
      | cycles =>
        refine ⟨(fun h => nomatch h), fun ⟨j, hj⟩ => absurd hj ?_⟩
        exact walk_cycles HW _ _ 0 0 0 hI hw j
      | escapes B =>
        obtain ⟨j, hjB, hin, hpj⟩ := walk_escapes HW hW _ _ _ 0 0 B hI hw
        obtain ⟨c', hc'⟩ := hit_some B (PConf.ofTape q 0 tp) j (by omega) hpj
        obtain ⟨j', hj', e, hp', hfirst⟩ := hit_spec B _ c' hc'
        have hjj : j' ≤ j := Nat.le_of_not_lt fun h => hfirst j h hpj
        simp only [hc']
        have hne : tp.right ≠ [] := fun h => by rw [h] at hr; exact hr rfl
        have hlen' : tp.right.tail.length < f := by
          rw [List.length_tail]
          have : tp.right.length ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
          omega
        rw [ih c'.q _ hlen', halts_iff M c'.q _ 1, mkTape_eq hj' e (by rw [e]; exact hp')
          fun i hi => (hin i (by omega)).1]
        constructor
        · rintro ⟨h, hh⟩
          refine ⟨h + j', ?_⟩
          rw [iter_add, ← e]
          exact hh
        · rintro ⟨h, hh⟩
          have hge : j' ≤ h := Nat.le_of_not_lt fun hl => (hin h (by omega)).2 hh
          refine ⟨h - j', ?_⟩
          rw [e, ← iter_add, show h - j' + j' = h by omega]
          exact hh

/-! ## Certificates -/

/-- `f t0 x t q` for every type `t0`, first cell `x` with `step t0 x = t`,
    and state `q` that may enter `t`. -/
def wforAll (tb : WTable m n) (f : Nat → Fin n → Nat → Fin m → Bool) : Bool :=
  (List.range tb.step.length).all fun t0 => (List.finRange n).all fun x =>
    match tb.stepAt t0 x with
    | none => true
    | some t => (List.finRange m).all fun q => !tb.entAt t q || f t0 x t q

omit [NeZero n] in
theorem wstepAt_lt {tb : WTable m n} {t0 : Nat} {x : Fin n} {t : Nat}
    (h : tb.stepAt t0 x = some t) : t0 < tb.step.length := by
  refine Nat.lt_of_not_le fun hle => ?_
  have e : tb.stepAt t0 x = none := by
    show (tb.step.getD t0 []).getD x.val none = none
    rw [getD_of_length_le _ _ _ hle, List.getD_nil]
  rw [e] at h
  exact nomatch h

omit [NeZero n] in
theorem wforAll_spec {tb : WTable m n} {f : Nat → Fin n → Nat → Fin m → Bool}
    (h : wforAll tb f = true) {t0 : Nat} {x : Fin n} {t : Nat} {q : Fin m}
    (hs : tb.stepAt t0 x = some t) (he : tb.entAt t q = true) : f t0 x t q = true := by
  have h1 := List.all_eq_true.1 h t0 (List.mem_range.2 (wstepAt_lt hs))
  have h2 := List.all_eq_true.1 h1 x (List.mem_finRange x)
  simp only [hs] at h2
  have h3 := List.all_eq_true.1 h2 q (List.mem_finRange q)
  rw [he] at h3
  exact h3

/-- Check 1 of the wall half as a boolean. -/
def wconsB (M : TM m n) (tb : WTable m n) (F : Nat) : Bool :=
  ((List.finRange m).all fun q => !tb.entAt 0 q || decide (tb.ansAt 0 q = .escapes)) &&
    wforAll tb fun t0 x t q => decide (wcomp M tb F x q t0 = some (tb.ansAt t q))

omit [NeZero n] in
theorem wconsistent_of_wconsB {M : TM m n} {tb : WTable m n} {F : Nat}
    (h : wconsB M tb F = true) : WConsistent M tb F := by
  unfold wconsB at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun q he => ?_, fun t0 x t q hs he => of_decide_eq_true (wforAll_spec h.2 hs he)⟩
  have h1 := List.all_eq_true.1 h.1 q (List.mem_finRange q)
  rw [he] at h1
  exact of_decide_eq_true h1

/-- A trail certificate: the two halves, each with its pairs, and the bound
    of check 2's anchor. The trail is on the right of the front, or with
    `left`, on its left, which is the right of the mirror image. Check 2 of
    the blank half is Typed's, or with `grows` the check of
    `Utmost/Grow.lean` with the columns `grow`, `rank` (the potential) and
    `stratum`, the cap `cap` on growth bounds and the scale `scale`. -/
structure Cert (m n : Nat) where
  left : Bool
  btb : Typed.Table m n
  btop : List Bool
  K : Nat
  wtb : WTable m n
  wtop : List Bool
  grows : Bool := false
  grow : List (List Nat) := []
  rank : List (List Nat) := []
  stratum : List (List Nat) := []
  cap : Nat := 1
  scale : Nat := 1

/-- The fuel of the runs on one cell: one more than the triples of cell,
    state and type. -/
def Cert.bF (c : Cert m n) : Nat := Typed.fuelOf c.btb

def Cert.wF (c : Cert m n) : Nat := m * n * c.wtb.step.length + 1

/-- Check 2 of the blank half. -/
def Cert.groundB (M : TM m n) (c : Cert m n) : Bool :=
  match c.grows with
  | false => Typed.groundB M c.btb c.bF c.K
  | true => Grow.growB M c.btb (Grow.growAt c.grow) (Grow.rankAt c.rank) (Grow.rankAt c.stratum)
    c.cap c.scale c.bF c.K

theorem Cert.endsAll {M : TM m n} {c : Cert m n} (hC : Typed.Consistent M c.btb c.bF)
    (h : c.groundB M = true) : Grow.EndsAll M c.btb := by
  unfold Cert.groundB at h
  cases hg : c.grows with
  | false =>
    rw [hg] at h
    exact Grow.endsAll_of_grounded hC (Typed.grounded_of_groundB h)
  | true =>
    rw [hg] at h
    exact Grow.lemma2g hC (Grow.grows_of_growB h)

/-- The checks of a certificate with the trail on the right. -/
def checkR (M : TM m n) (c : Cert m n) : Bool :=
  Typed.consB M c.btb c.bF && c.groundB M && bclosB M c.btb c.bF c.btop &&
    wconsB M c.wtb c.wF && wclosB M c.wtb c.wF c.wtop

def decideR (M : TM m n) (c : Cert m n) (q : Fin m) (tp : Tape n) : Bool :=
  decR M (bnx M c.btb c.bF) (wnx M c.wtb c.wF) (fun _ => 0) (wbnd c.wF) c.btop c.wtop
    (tp.right.length + 1) q tp

theorem decidedR {M : TM m n} {c : Cert m n} (h : checkR M c = true) :
    MachineDecidedBy M (decideR M c) := by
  unfold checkR at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  let HB := blankHalf (Typed.consistent_of_consB h1)
    (Cert.endsAll (Typed.consistent_of_consB h1) h2) h3
  let HW := wallHalf (wconsistent_of_wconsB h4) h5
  intro q tp
  refine decR_spec HB HW trivial (bnx_ne_escapes M c.btb c.bF) (bclos_start h3) (wclos_start h5)
    (fun f hf => ⟨[], rfl, fun i => by rw [hf i]; rfl⟩)
    (fun f => ⟨Int.le_refl 0, [], rfl, rfl, fun i hi => absurd hi (by simp)⟩) _ q tp
    (Nat.lt_succ_self _)

/-- The checks of a certificate. -/
def check (M : TM m n) (c : Cert m n) : Bool :=
  if c.left then checkR M.reflect c else checkR M c

def decide (M : TM m n) (c : Cert m n) (q : Fin m) (tp : Tape n) : Bool :=
  if c.left then decideR M.reflect c q tp.reflect else decideR M c q tp

/-- A machine with a trail certificate that passes its checks is decided. -/
theorem decided {M : TM m n} {c : Cert m n} (h : check M c = true) :
    MachineDecidedBy M (decide M c) := by
  intro q tp
  unfold check at h
  unfold decide
  by_cases hl : c.left = true
  · rw [if_pos hl] at h ⊢
    exact (decidedR h q tp.reflect).trans (haltsFrom_reflect M q tp)
  · rw [if_neg hl] at h ⊢
    exact decidedR h q tp

end Trail

end Utmost
