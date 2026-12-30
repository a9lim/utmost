import Utmost.StepPotential
import Utmost.Rank
import Utmost.Exempt

/-!
# Heavy-end returns: a step potential and excursions that come back settle the run

A step potential heavy at the left end (`StepPotential.Cert`, `Valid C M`) caps the steps a run
takes at cells `≤ P`, as long as the run stays at cells `≥ z`: at most
`bound C (P - z)` of them (`StepPotential.low_le`), whatever the tape. So a run that does not
halt, never goes below `z`, and keeps coming back to `≤ P` cannot exist: from some time on it
would have to stay right of `P` for ever. Turned around, a run settles as soon as

- it stays at cells `≥ z` (*confinement on the heavy side*), and
- every *excursion* right of `P` comes back: whenever the head is right of `P`, it is at a cell
  `≤ P` again later (*returns on the light side*),

each up to the moment the run is done. Neither the frontier nor a rank enters: `P` and `z` are
any two cells, and the run is any run. This is how the hand proof of #9
(`Decidability/M4N2/Few/F9.lean`) is put together, with the counter right of cell `0` as the
light side, and it is what `hE` of the exempt-rank route (`machineDecidedBy_of_rank_exempt`)
reduces to on the holes whose step potential is heavy opposite their frontier
(`decidability/targets/4x2-steppot.md` §7).

- `stops_of_count`: the counting argument alone, for any decidable "done by time `i`" and any
  set of times whose count is bounded. Constructive: no excluded middle on the run's future.
- `stops_left`, `stops_right`: positions (`PConf`) and a certificate heavy at the left, or one for
  `M.reflect` (heavy at the right).
- `reaches_left`, `reaches_right`: the zipper run, with "done" the decider's
  `Rank.settled A` (halted, or a running configuration in the closed set `A`), which is the form
  `hE` asks for. `reaches_left_of_cond` / `reaches_right_of_condR` take the certificate from the
  low-cell condition (`StepPotential.condCert`).

The theorems use `propext` and `Quot.sound` at most.
-/

namespace Utmost

namespace HeavyReturn

open PConf
open StepPotential

variable {m n : Nat}

/-! ## Counting times -/

/-- How many of the times `< t` satisfy `G`. -/
def count (G : Nat → Prop) [DecidablePred G] : Nat → Nat
  | 0 => 0
  | t + 1 => count G t + if G t then 1 else 0

theorem count_succ_of {G : Nat → Prop} [DecidablePred G] {t : Nat} (h : G t) :
    count G (t + 1) = count G t + 1 := by
  show count G t + (if G t then 1 else 0) = count G t + 1
  rw [if_pos h]

theorem count_le_succ (G : Nat → Prop) [DecidablePred G] (t : Nat) :
    count G t ≤ count G (t + 1) :=
  Nat.le_add_right _ _

theorem count_mono (G : Nat → Prop) [DecidablePred G] {a : Nat} :
    ∀ {b : Nat}, a ≤ b → count G a ≤ count G b
  | 0, h => by
    have e : a = 0 := Nat.le_zero.mp h
    subst e; exact Nat.le_refl _
  | b + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Nat.le_trans (count_mono G (Nat.le_of_lt_succ h)) (count_le_succ G b)
    · subst h; exact Nat.le_refl _

theorem count_le_of_imp {G G' : Nat → Prop} [DecidablePred G] [DecidablePred G']
    (h : ∀ i, G i → G' i) : ∀ t, count G t ≤ count G' t
  | 0 => Nat.le_refl _
  | t + 1 => by
    show count G t + (if G t then 1 else 0) ≤ count G' t + (if G' t then 1 else 0)
    have ih := count_le_of_imp h t
    by_cases hG : G t
    · rw [if_pos hG, if_pos (h t hG)]
      exact Nat.succ_le_succ ih
    · rw [if_neg hG]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- **The counting argument.** `D i` says the run is done by time `i`; `G i` that time `i`
    is one of the counted ones. If, while the run is not done, at most `B` times are counted,
    and from every uncounted time before the run is done a counted time or the end comes later,
    then the run is done. -/
theorem stops_of_count (D G : Nat → Prop) [DecidablePred D] [DecidablePred G] (B : Nat)
    (hcount : ∀ t, (∀ j, j ≤ t → ¬ D j) → (∃ i, D i) ∨ count G t ≤ B)
    (hret : ∀ i, (∀ j, j ≤ i → ¬ D j) → ¬ G i → ∃ k, i < k ∧ (D k ∨ G k)) :
    ∃ i, D i := by
  have upto : ∀ t, ¬ D t → (∀ j, j < t → ¬ D j) → ∀ j, j ≤ t → ¬ D j :=
    fun t hDt hnd j hj => by
      rcases Nat.lt_or_eq_of_le hj with h | h
      · exact hnd j h
      · subst h; exact hDt
  -- for every `k`: done, or `k` counted times before some time the run is not yet done by
  have key : ∀ k, (∃ i, D i) ∨ ∃ t, k ≤ count G t ∧ ∀ j, j < t → ¬ D j := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨0, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih with hD | ⟨t, hk, hnd⟩
      · exact Or.inl hD
      · by_cases hDt : D t
        · exact Or.inl ⟨t, hDt⟩
        · have hnd' := upto t hDt hnd
          by_cases hGt : G t
          · refine Or.inr ⟨t + 1, ?_, fun j hj => hnd' j (Nat.le_of_lt_succ hj)⟩
            rw [count_succ_of hGt]
            exact Nat.succ_le_succ hk
          · obtain ⟨k', hlt, hk'⟩ := hret t hnd' hGt
            rcases hk' with hD | hG
            · exact Or.inl ⟨k', hD⟩
            · by_cases hex : ∃ j, j < k' + 1 ∧ D j
              · obtain ⟨j, _, hj⟩ := hex
                exact Or.inl ⟨j, hj⟩
              · refine Or.inr ⟨k' + 1, ?_, fun j hj hDj => hex ⟨j, hj, hDj⟩⟩
                rw [count_succ_of hG]
                exact Nat.succ_le_succ (Nat.le_trans hk (count_mono G (Nat.le_of_lt hlt)))
  rcases key (B + 1) with hD | ⟨t, hk, hnd⟩
  · exact hD
  · by_cases hDt : D t
    · exact ⟨t, hDt⟩
    · rcases hcount t (upto t hDt hnd) with hD | hle
      · exact hD
      · exact (Nat.not_succ_le_self B (Nat.le_trans hk hle)).elim

/-! ## Positions -/

theorem low_eq_count (M : TM m n) (c : PConf m n) (z : Int) (L : Nat) :
    ∀ t, low M c z L t = count (fun i => (PConf.iter M i c).p ≤ z + L) t
  | 0 => rfl
  | t + 1 => by
    show low M c z L t + _ = count _ t + _
    rw [low_eq_count M c z L t]

theorem high_eq_count (M : TM m n) (c : PConf m n) (z : Int) (L : Nat) :
    ∀ t, high M c z L t = count (fun i => z - L ≤ (PConf.iter M i c).p) t
  | 0 => rfl
  | t + 1 => by
    show high M c z L t + _ = count _ t + _
    rw [high_eq_count M c z L t]

/-- **Heavy at the left.** With a certificate for `M`: a run from `c` that, until it is done,
    stays at cells `≥ z` and comes back to a cell `≤ P` after every time it is right of `P`, is
    done at some time. A halt counts as done. -/
theorem stops_left {C : Cert m n} {M : TM m n} (hC : Valid C M) {c : PConf m n} {z P : Int}
    (D : Nat → Prop) [DecidablePred D]
    (hhalt : ∀ i, PConf.halting M (PConf.iter M i c) → ∃ j, D j)
    (hge : ∀ i, (∀ j, j ≤ i → ¬ D j) → z ≤ (PConf.iter M i c).p)
    (hret : ∀ i, (∀ j, j ≤ i → ¬ D j) → P < (PConf.iter M i c).p →
      ∃ k, i < k ∧ (D k ∨ (PConf.iter M k c).p ≤ P)) :
    ∃ i, D i := by
  refine stops_of_count D (fun i => (PConf.iter M i c).p ≤ P) (bound C (P - z).toNat)
    (fun t hnd => ?_) (fun i hnd hG => hret i hnd (Int.lt_of_not_ge hG))
  by_cases hh : ∃ i, i < t ∧ PConf.halting M (PConf.iter M i c)
  · obtain ⟨i, _, hi⟩ := hh
    exact Or.inl (hhalt i hi)
  · refine Or.inr (Nat.le_trans ?_ (low_le hC (fun i hi hhi => hh ⟨i, hi, hhi⟩)
      (fun i hi => hge i fun j hj => hnd j (Nat.le_trans hj hi)) (P - z).toNat))
    rw [low_eq_count]
    exact count_le_of_imp (fun i (h : (PConf.iter M i c).p ≤ P) => by
      show (PConf.iter M i c).p ≤ z + ((P - z).toNat : Int)
      have := Int.self_le_toNat (P - z)
      omega) t

/-- **Heavy at the right.** With a certificate for `M.reflect`: a run from `c` that, until it is
    done, stays at cells `≤ z` and comes back to a cell `≥ P` after every time it is left of
    `P`, is done at some time. -/
theorem stops_right {C : Cert m n} {M : TM m n} (hC : Valid C M.reflect) {c : PConf m n}
    {z P : Int} (D : Nat → Prop) [DecidablePred D]
    (hhalt : ∀ i, PConf.halting M (PConf.iter M i c) → ∃ j, D j)
    (hle : ∀ i, (∀ j, j ≤ i → ¬ D j) → (PConf.iter M i c).p ≤ z)
    (hret : ∀ i, (∀ j, j ≤ i → ¬ D j) → (PConf.iter M i c).p < P →
      ∃ k, i < k ∧ (D k ∨ P ≤ (PConf.iter M k c).p)) :
    ∃ i, D i := by
  refine stops_of_count D (fun i => P ≤ (PConf.iter M i c).p) (bound C (z - P).toNat)
    (fun t hnd => ?_) (fun i hnd hG => hret i hnd (Int.lt_of_not_ge hG))
  by_cases hh : ∃ i, i < t ∧ PConf.halting M (PConf.iter M i c)
  · obtain ⟨i, _, hi⟩ := hh
    exact Or.inl (hhalt i hi)
  · refine Or.inr (Nat.le_trans ?_ (high_le hC (fun i hi hhi => hh ⟨i, hi, hhi⟩)
      (fun i hi => hle i fun j hj => hnd j (Nat.le_trans hj hi)) (z - P).toNat))
    rw [high_eq_count]
    exact count_le_of_imp (fun i (h : P ≤ (PConf.iter M i c).p) => by
      show z - ((z - P).toNat : Int) ≤ (PConf.iter M i c).p
      have := Int.self_le_toNat (z - P)
      omega) t

/-! ## The zipper run and the decider's stopping set -/

section Zipper

variable [NeZero n]

theorem eq_false_of_not {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

/-- A halting instruction at time `i` of the run with positions is a settled configuration of
    the zipper run at time `i + 1`. -/
theorem settled_of_halting (A : Mitm) (M : TM m n) {q : Fin m} {t : Tape n} {p : Int} {i : Nat}
    (h : PConf.halting M (PConf.iter M i (PConf.ofTape q p t))) :
    Rank.settled A (run M (i + 1) (.running q t)) = true := by
  have hh := PConf.run_of_halting M i q t p h
  cases hr : run M (i + 1) (.running q t) with
  | halted t' => rfl
  | running q' t' => rw [hr] at hh; exact absurd hh Bool.false_ne_true

/-- **`hE` from a left-heavy certificate.** The zipper configuration `(q, t)`, placed with its
    head on cell `p`, reaches the decider's stopping set if, until then, the head stays at cells
    `≥ z` and returns to `≤ P` after every time it is right of `P`. -/
theorem reaches_left {A : Mitm} {C : Cert m n} {M : TM m n} (hC : Valid C M)
    {q : Fin m} {t : Tape n} {p z P : Int}
    (hge : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      z ≤ (PConf.iter M i (PConf.ofTape q p t)).p)
    (hret : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      P < (PConf.iter M i (PConf.ofTape q p t)).p →
      ∃ k, i < k ∧ (Rank.settled A (run M k (.running q t)) = true ∨
        (PConf.iter M k (PConf.ofTape q p t)).p ≤ P)) :
    Rank.Reaches M (Rank.settled A) (.running q t) :=
  stops_left hC (c := PConf.ofTape q p t)
    (fun j => Rank.settled A (run M j (.running q t)) = true)
    (fun i h => ⟨i + 1, settled_of_halting A M h⟩)
    (fun i hnd => hge i fun j hj => eq_false_of_not (hnd j hj))
    (fun i hnd hi => hret i (fun j hj => eq_false_of_not (hnd j hj)) hi)

/-- **`hE` from a right-heavy certificate** (one for `M.reflect`): the mirror of
    `reaches_left`. -/
theorem reaches_right {A : Mitm} {C : Cert m n} {M : TM m n} (hC : Valid C M.reflect)
    {q : Fin m} {t : Tape n} {p z P : Int}
    (hle : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      (PConf.iter M i (PConf.ofTape q p t)).p ≤ z)
    (hret : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      (PConf.iter M i (PConf.ofTape q p t)).p < P →
      ∃ k, i < k ∧ (Rank.settled A (run M k (.running q t)) = true ∨
        P ≤ (PConf.iter M k (PConf.ofTape q p t)).p)) :
    Rank.Reaches M (Rank.settled A) (.running q t) :=
  stops_right hC (c := PConf.ofTape q p t)
    (fun j => Rank.settled A (run M j (.running q t)) = true)
    (fun i h => ⟨i + 1, settled_of_halting A M h⟩)
    (fun i hnd => hle i fun j hj => eq_false_of_not (hnd j hj))
    (fun i hnd hi => hret i (fun j hj => eq_false_of_not (hnd j hj)) hi)

/-- `reaches_left` with the certificate of the low-cell condition. -/
theorem reaches_left_of_cond {A : Mitm} {M : TM m n} (hM : LowCell.Cond M)
    {q : Fin m} {t : Tape n} {p z P : Int}
    (hge : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      z ≤ (PConf.iter M i (PConf.ofTape q p t)).p)
    (hret : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      P < (PConf.iter M i (PConf.ofTape q p t)).p →
      ∃ k, i < k ∧ (Rank.settled A (run M k (.running q t)) = true ∨
        (PConf.iter M k (PConf.ofTape q p t)).p ≤ P)) :
    Rank.Reaches M (Rank.settled A) (.running q t) :=
  reaches_left (valid_of_cond hM) hge hret

/-- `reaches_right` with the certificate of the mirrored low-cell condition. -/
theorem reaches_right_of_condR {A : Mitm} {M : TM m n} (hM : LowCell.CondR M)
    {q : Fin m} {t : Tape n} {p z P : Int}
    (hle : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      (PConf.iter M i (PConf.ofTape q p t)).p ≤ z)
    (hret : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      (PConf.iter M i (PConf.ofTape q p t)).p < P →
      ∃ k, i < k ∧ (Rank.settled A (run M k (.running q t)) = true ∨
        P ≤ (PConf.iter M k (PConf.ofTape q p t)).p)) :
    Rank.Reaches M (Rank.settled A) (.running q t) :=
  reaches_right (valid_of_cond hM) hle hret

/-! ## Off the heavy end: walkers

The first time a run goes left of its tape's left end, it has just moved left onto a blank with
nothing but blanks beyond, in a state some move to the left enters. That holds for every table.
When each such *walker* settles (under `LowCell.Cond` it can only walk left on blanks or halt,
and evtc's closed sets usually hold it as `X:[0].*`), the confinement `hge` of `reaches_left`
comes for free with `z` the tape's left end, and what is left to prove is the return. -/

/-- The cells left of a zipper's left end are blank. -/
theorem ofTape_left_blank (q : Fin m) (p : Int) (t : Tape n) {x : Int}
    (hx : x < p - t.left.length) : (PConf.ofTape q p t).f x = blank n :=
  Tape.cell_left t p x hx

/-- A zipper whose cells up to its head's are blank is the bare head on a blank, up to
    blanks. -/
theorem same_of_blank_left {t : Tape n} {p : Int} (h : ∀ x, x ≤ p → t.cell p x = blank n) :
    t.Same ⟨[], blank n, t.right⟩ := by
  refine ⟨?_, fun i => ?_, SameCells.refl _⟩
  · show t.head = blank n
    rw [← Tape.cell_self t p]; exact h p (Int.le_refl p)
  · show t.left.getD i (blank n) = ([] : List (Fin n)).getD i (blank n)
    have hx := h (p - 1 - (i : Int)) (by omega)
    unfold Tape.cell at hx
    rw [if_neg (by omega), if_pos (by omega),
      show (p - (p - 1 - (i : Int)) - 1).toNat = i by omega] at hx
    exact hx

/-- **`hE` from a left-heavy certificate, with the walkers settling.** If every configuration
    "a state entered by a left move, on a blank, nothing to its left" reaches the stopping set,
    then `(q, t)` with its head on cell `p` does as soon as every excursion right of `P` comes
    back, until the run is done or leaves its tape's left end `p - t.left.length`. -/
theorem reaches_left_walk {A : Mitm} {C : Cert m n} {M : TM m n} (hC : Valid C M)
    (hwf : A.wellFormed n = true)
    (hwalk : ∀ (q' : Fin m) (r : List (Fin n)), Entered M q' →
      Rank.Reaches M (Rank.settled A) (.running q' ⟨[], blank n, r⟩))
    {q : Fin m} {t : Tape n} {p P : Int}
    (hret : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      (∀ j, j ≤ i → p - t.left.length ≤ (PConf.iter M j (PConf.ofTape q p t)).p) →
      P < (PConf.iter M i (PConf.ofTape q p t)).p →
      ∃ k, i < k ∧ (Rank.settled A (run M k (.running q t)) = true ∨
        (PConf.iter M k (PConf.ofTape q p t)).p ≤ P)) :
    Rank.Reaches M (Rank.settled A) (.running q t) := by
  let c := PConf.ofTape q p t
  let b : Int := p - t.left.length
  let D : Nat → Prop := fun j =>
    Rank.settled A (run M j (.running q t)) = true ∨ (PConf.iter M j c).p < b
  have hnD : ∀ {j}, ¬ D j →
      Rank.settled A (run M j (.running q t)) = false ∧ b ≤ (PConf.iter M j c).p :=
    fun hj => ⟨eq_false_of_not fun h => hj (Or.inl h), Int.not_lt.mp fun h => hj (Or.inr h)⟩
  have hex : ∃ j, D j := by
    refine stops_left hC (c := c) (z := b) (P := P) D
      (fun i h => ⟨i + 1, Or.inl (settled_of_halting A M h)⟩)
      (fun i hnd => (hnD (hnd i (Nat.le_refl i))).2)
      (fun i hnd hi => ?_)
    obtain ⟨k, hk, hk'⟩ := hret i (fun j hj => (hnD (hnd j hj)).1)
      (fun j hj => (hnD (hnd j hj)).2) hi
    exact ⟨k, hk, hk'.imp Or.inl id⟩
  obtain ⟨j, hDj, hfirst⟩ := exists_first hex
  by_cases hs : Rank.settled A (run M j (.running q t)) = true
  · exact ⟨j, hs⟩
  have hlo : (PConf.iter M j c).p < b := hDj.resolve_left hs
  -- no halting instruction before `j`
  have hrun : ∀ i, i < j → ¬ PConf.halting M (PConf.iter M i c) := by
    intro i hi hh
    have h1 := settled_of_halting A M (q := q) (t := t) (p := p) hh
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · exact hfirst (i + 1) h (Or.inl h1)
    · subst h; exact hs h1
  -- `j` is a step left from `b` onto `b - 1`
  cases j with
  | zero => exact absurd hlo (Int.not_lt.mpr (by show b ≤ p; omega))
  | succ j =>
    have hb := (hnD (hfirst j (Nat.lt_succ_self j))).2
    have hnh := hrun j (Nat.lt_succ_self j)
    cases htr : M.trans (PConf.iter M j c).q ((PConf.iter M j c).f (PConf.iter M j c).p) with
    | halt => exact absurd htr hnh
    | step w d q₁ =>
      have hnext : PConf.iter M (j + 1) c = PConf.next M (PConf.iter M j c) := rfl
      rw [hnext, next_of_step htr] at hlo
      have hd : d = .L := by
        cases d
        · rfl
        · exact absurd hlo (Int.not_lt.mpr (by show b ≤ (PConf.iter M j c).p + 1; omega))
      subst hd
      have hp : (PConf.iter M j c).p + Dir.L.delta = b - 1 := by
        show (PConf.iter M j c).p + -1 = b - 1
        have : (PConf.iter M j c).p + -1 < b := hlo
        omega
      -- the cells left of `b` are untouched and blank
      have hblank : ∀ x, x < b → (PConf.iter M (j + 1) c).f x = blank n := by
        intro x hx
        have e := LowCell.frame_from M c 0 (j + 1) (x := x) fun i _ hi h => by
          have := (hnD (hfirst i (by omega))).2
          omega
        rw [Nat.zero_add] at e
        rw [e]
        exact ofTape_left_blank q p t hx
      obtain ⟨q', p', t', hr, hi⟩ := LowCell.iter_ofTape M (j + 1) q p t hrun
      have hq' : q' = q₁ := by
        have e2 : (PConf.iter M (j + 1) c).q = q₁ := by rw [hnext, next_of_step htr]
        exact (congrArg PConf.q hi).symm.trans e2
      have hp' : p' = b - 1 := by
        have e2 : (PConf.iter M (j + 1) c).p = b - 1 := by rw [hnext, next_of_step htr]; exact hp
        exact (congrArg PConf.p hi).symm.trans e2
      have hcell : ∀ x, x ≤ p' → t'.cell p' x = blank n := by
        intro x hx
        have := hblank x (by omega)
        rw [hi] at this
        exact this
      have hent : Entered M q₁ := ⟨_, _, _, htr⟩
      have hR := hwalk q₁ t'.right hent
      have hsame : Config.Same (.running q' t' : Config m n) (.running q₁ ⟨[], blank n, t'.right⟩) :=
        ⟨hq', same_of_blank_left hcell⟩
      have hR' := (Rank.reaches_settled_congr hwf M hsame).2 hR
      rw [← hr] at hR'
      exact Rank.reaches_of_reaches ⟨j + 1, rfl⟩ hR'

/-- Some move to the right enters `q`. -/
def EnteredR (M : TM m n) (q : Fin m) : Prop :=
  ∃ p s w, M.trans p s = .step w .R q

instance (M : TM m n) (q : Fin m) : Decidable (EnteredR M q) := by
  unfold EnteredR; infer_instance

/-- The cells right of a zipper's right end are blank. -/
theorem ofTape_right_blank (q : Fin m) (p : Int) (t : Tape n) {x : Int}
    (hx : p + t.right.length < x) : (PConf.ofTape q p t).f x = blank n :=
  Tape.cell_right t p x hx

/-- A zipper whose cells from its head's on are blank is the bare head on a blank, up to
    blanks. -/
theorem same_of_blank_right {t : Tape n} {p : Int} (h : ∀ x, p ≤ x → t.cell p x = blank n) :
    t.Same ⟨t.left, blank n, []⟩ := by
  refine ⟨?_, SameCells.refl _, fun i => ?_⟩
  · show t.head = blank n
    rw [← Tape.cell_self t p]; exact h p (Int.le_refl p)
  · show t.right.getD i (blank n) = ([] : List (Fin n)).getD i (blank n)
    have hx := h (p + 1 + (i : Int)) (by omega)
    unfold Tape.cell at hx
    rw [if_neg (by omega), if_neg (by omega),
      show (p + 1 + (i : Int) - p - 1).toNat = i by omega] at hx
    exact hx

/-- **The mirror of `reaches_left_walk`**, from a certificate for `M.reflect`: walkers off the
    right end (a state entered by a right move, on a blank, nothing to its right) settle, and
    every excursion left of `P` comes back, until the run is done or leaves its tape's right end
    `p + t.right.length`. -/
theorem reaches_right_walk {A : Mitm} {C : Cert m n} {M : TM m n} (hC : Valid C M.reflect)
    (hwf : A.wellFormed n = true)
    (hwalk : ∀ (q' : Fin m) (l : List (Fin n)), EnteredR M q' →
      Rank.Reaches M (Rank.settled A) (.running q' ⟨l, blank n, []⟩))
    {q : Fin m} {t : Tape n} {p P : Int}
    (hret : ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      (∀ j, j ≤ i → (PConf.iter M j (PConf.ofTape q p t)).p ≤ p + t.right.length) →
      (PConf.iter M i (PConf.ofTape q p t)).p < P →
      ∃ k, i < k ∧ (Rank.settled A (run M k (.running q t)) = true ∨
        P ≤ (PConf.iter M k (PConf.ofTape q p t)).p)) :
    Rank.Reaches M (Rank.settled A) (.running q t) := by
  let c := PConf.ofTape q p t
  let b : Int := p + t.right.length
  let D : Nat → Prop := fun j =>
    Rank.settled A (run M j (.running q t)) = true ∨ b < (PConf.iter M j c).p
  have hnD : ∀ {j}, ¬ D j →
      Rank.settled A (run M j (.running q t)) = false ∧ (PConf.iter M j c).p ≤ b :=
    fun hj => ⟨eq_false_of_not fun h => hj (Or.inl h), Int.not_lt.mp fun h => hj (Or.inr h)⟩
  have hex : ∃ j, D j := by
    refine stops_right hC (c := c) (z := b) (P := P) D
      (fun i h => ⟨i + 1, Or.inl (settled_of_halting A M h)⟩)
      (fun i hnd => (hnD (hnd i (Nat.le_refl i))).2)
      (fun i hnd hi => ?_)
    obtain ⟨k, hk, hk'⟩ := hret i (fun j hj => (hnD (hnd j hj)).1)
      (fun j hj => (hnD (hnd j hj)).2) hi
    exact ⟨k, hk, hk'.imp Or.inl id⟩
  obtain ⟨j, hDj, hfirst⟩ := exists_first hex
  by_cases hs : Rank.settled A (run M j (.running q t)) = true
  · exact ⟨j, hs⟩
  have hhi : b < (PConf.iter M j c).p := hDj.resolve_left hs
  have hrun : ∀ i, i < j → ¬ PConf.halting M (PConf.iter M i c) := by
    intro i hi hh
    have h1 := settled_of_halting A M (q := q) (t := t) (p := p) hh
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · exact hfirst (i + 1) h (Or.inl h1)
    · subst h; exact hs h1
  cases j with
  | zero => exact absurd hhi (Int.not_lt.mpr (by show p ≤ b; omega))
  | succ j =>
    have hb := (hnD (hfirst j (Nat.lt_succ_self j))).2
    have hnh := hrun j (Nat.lt_succ_self j)
    cases htr : M.trans (PConf.iter M j c).q ((PConf.iter M j c).f (PConf.iter M j c).p) with
    | halt => exact absurd htr hnh
    | step w d q₁ =>
      have hnext : PConf.iter M (j + 1) c = PConf.next M (PConf.iter M j c) := rfl
      rw [hnext, next_of_step htr] at hhi
      have hd : d = .R := by
        cases d
        · exact absurd hhi (Int.not_lt.mpr (by show (PConf.iter M j c).p + -1 ≤ b; omega))
        · rfl
      subst hd
      have hp : (PConf.iter M j c).p + Dir.R.delta = b + 1 := by
        show (PConf.iter M j c).p + 1 = b + 1
        have : b < (PConf.iter M j c).p + 1 := hhi
        omega
      have hblank : ∀ x, b < x → (PConf.iter M (j + 1) c).f x = blank n := by
        intro x hx
        have e := LowCell.frame_from M c 0 (j + 1) (x := x) fun i _ hi h => by
          have := (hnD (hfirst i (by omega))).2
          omega
        rw [Nat.zero_add] at e
        rw [e]
        exact ofTape_right_blank q p t hx
      obtain ⟨q', p', t', hr, hi⟩ := LowCell.iter_ofTape M (j + 1) q p t hrun
      have hq' : q' = q₁ := by
        have e2 : (PConf.iter M (j + 1) c).q = q₁ := by rw [hnext, next_of_step htr]
        exact (congrArg PConf.q hi).symm.trans e2
      have hp' : p' = b + 1 := by
        have e2 : (PConf.iter M (j + 1) c).p = b + 1 := by rw [hnext, next_of_step htr]; exact hp
        exact (congrArg PConf.p hi).symm.trans e2
      have hcell : ∀ x, p' ≤ x → t'.cell p' x = blank n := by
        intro x hx
        have := hblank x (by omega)
        rw [hi] at this
        exact this
      have hent : EnteredR M q₁ := ⟨_, _, _, htr⟩
      have hR := hwalk q₁ t'.left hent
      have hsame : Config.Same (.running q' t' : Config m n) (.running q₁ ⟨t'.left, blank n, []⟩) :=
        ⟨hq', same_of_blank_right hcell⟩
      have hR' := (Rank.reaches_settled_congr hwf M hsame).2 hR
      rw [← hr] at hR'
      exact Rank.reaches_of_reaches ⟨j + 1, rfl⟩ hR'

end Zipper

end HeavyReturn

end Utmost
