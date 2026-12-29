import Utmost.LowCell

/-!
# Step potentials: a number on the tape that falls at every step

A *step potential* reads the tape as a number in base `b`, heaviest at a fixed end, and adds a
number for the state at the head:

    Psi = Σ_i phi(f i) · b^(-i) + kappa(q) · b^(-p).

A step `(q, s) → (w, d, q')` at cell `p` changes the cell `p` and the head and nothing else, so
it changes `Psi` by exactly `b^(-p) · (phi w - phi s + kappa q' · b^(-d) - kappa q)`, whatever
the rest of the tape holds. When that bracket is negative for every transition of the table,
`Psi` falls at every step of every run by a fixed fraction of the head's weight. While the head
stays at cells `≥ z` the potential is bounded below, so the steps taken at cells `≤ z + L` are
few: at most `bound C L = (2 · phiMax + 2 · kMax) · b^(L + 1)` of them (`low_le`), whatever the
tape and however long the run. A run that never halts and never goes below `z` therefore drifts
right, and a run confined to a window of span `L` leaves it or halts within `bound C L` steps
(`exits`). The mirror image, for runs confined to cells `≤ z` with weights growing to the right,
is `high_le`, from a certificate for `M.reflect`.

**The certificate** (`Cert`, `Valid`) is the base, the weights `phi` of the symbols, the
numbers `kappa` of the states and bounds for both. Its check is one integer inequality per
transition (`StepOK`, the bracket scaled by `b^(N - p)` for a window `[z, z + N]`, so that it
is an integer), decidable, so `decide` checks it for a given table. Positions are integers
throughout and the bound is a computable function of `L`: nothing here quantifies over a run's
infinite future, and the theorems use `propext` and `Quot.sound` at most.

**The proof** scales the potential to the window `[z, z + N]`, with `N` past every cell the
segment reaches: `val C z N c = Σ_{j ≤ N} phi (f (z + j)) · b^(N - j) + kappa q · b^(N - p + z)`,
an integer (`tapeVal`, `val`). A step at `z + j` lowers it by at least `b^(N - j - 1)`
(`step_le`), and the value stays between `-kMax · b^N` and `(2 · phiMax + kMax) · b^N`. So the
steps at cells `≤ z + L` together cost at least `b^(N - L - 1)` each and at most
`(2 · phiMax + 2 · kMax) · b^N` in all.

**The low-cell condition gives one** (`condCert`, `valid_of_cond`). Under `LowCell.Cond`, a
state entered by a move to the left moves right only by erasing a non-blank. Base `4`, weight
`20` on every non-blank, `kappa = -8` on the states a move to the left enters and `28` on the
rest makes every bracket negative, for every table with `Cond`: a move left costs at least `16`,
a move right from an entered state `20` (it erases a non-blank), any other move right `4`. So
under `Cond` a run that stays at cells `≥ z` spends at most `96 · 4^(L + 1)` steps at cells
`≤ z + L` (`low_le_of_cond`), and under `CondR` the mirror (`high_le_of_condR`).

Certificates for other tables come from an LP: four unknowns `kappa`, one inequality per
transition (`decidability/docket4x2/steppot/survey.py`, which surveys the open holes of
`(4, 2)`; `decidability/targets/4x2-steppot.md`). The worked examples at the end are #12
`0LB---_1LC0RD_1LB0LA_1LC1RB` and #24 `1LB---_0RC0LD_1RB0LA_0LC0RC`, with the potentials the
lowcell and growing-tier lanes found by hand.
-/

namespace Utmost

namespace StepPotential

open PConf

variable {m n : Nat}

/-! ## Certificates -/

/-- A step potential: the base, a weight for each symbol, a number for each state, and bounds
    on both. -/
structure Cert (m n : Nat) where
  /-- The base. -/
  b : Nat
  /-- The weight of a symbol. -/
  phi : Fin n → Nat
  /-- The number of a state. -/
  kappa : Fin m → Int
  /-- A bound on the weights. -/
  phiMax : Nat
  /-- A bound on the absolute values of the numbers. -/
  kMax : Nat

/-- The change of the scaled potential at a step from `q` reading `s`, writing `w`, moving `d`
    into `q'`, in units of `b^(N - j - 1)` for a step at cell `z + j` (`step_le`). -/
def bracket (C : Cert m n) (q : Fin m) (s w : Fin n) : Dir → Fin m → Int
  | .R, q' => (C.b : Int) * ((C.phi w : Int) - C.phi s) + C.kappa q' - C.b * C.kappa q
  | .L, q' => (C.b : Int) * ((C.phi w : Int) - C.phi s) + C.b * C.b * C.kappa q' - C.b * C.kappa q

/-- The check for one entry of the table. -/
def StepOK (C : Cert m n) (M : TM m n) (q : Fin m) (s : Fin n) : Prop :=
  match M.trans q s with
  | .halt => True
  | .step w d q' => bracket C q s w d q' ≤ -1

instance (C : Cert m n) (M : TM m n) (q : Fin m) (s : Fin n) : Decidable (StepOK C M q s) := by
  unfold StepOK; split <;> infer_instance

/-- The certificate's check: a base of at least `2`, the bounds, and every bracket negative. -/
def Valid (C : Cert m n) (M : TM m n) : Prop :=
  2 ≤ C.b ∧ (∀ s, C.phi s ≤ C.phiMax) ∧ (∀ q, (C.kappa q).natAbs ≤ C.kMax) ∧
    ∀ q s, StepOK C M q s

instance (C : Cert m n) (M : TM m n) : Decidable (Valid C M) := by
  unfold Valid; infer_instance

/-- The number of steps at cells `≤ z + L` a run may take while it stays at cells `≥ z`. -/
def bound (C : Cert m n) (L : Nat) : Nat :=
  (2 * C.phiMax + 2 * C.kMax) * C.b ^ (L + 1)

/-! ## The scaled potential -/

/-- `Σ_{j ≤ N} phi (f (z + j)) · b^(N - j)`, by Horner's rule. -/
def tapeVal (C : Cert m n) (f : Int → Fin n) (z : Int) : Nat → Nat
  | 0 => C.phi (f z)
  | N + 1 => C.b * tapeVal C f z N + C.phi (f (z + ((N + 1 : Nat) : Int)))

/-- The potential over the window `[z, z + N]`, scaled by `b^(z + N)`. -/
def val (C : Cert m n) (z : Int) (N : Nat) (c : PConf m n) : Int :=
  (tapeVal C c.f z N : Int) + C.kappa c.q * (C.b : Int) ^ (N - (c.p - z).toNat)

theorem tapeVal_congr (C : Cert m n) {f g : Int → Fin n} (z : Int) :
    ∀ N, (∀ j : Nat, j ≤ N → f (z + j) = g (z + j)) → tapeVal C f z N = tapeVal C g z N
  | 0, h => by
    have := h 0 (Nat.le_refl 0)
    simp only [Int.natCast_zero, Int.add_zero] at this
    show C.phi (f z) = C.phi (g z)
    rw [this]
  | N + 1, h => by
    show C.b * tapeVal C f z N + C.phi (f (z + ((N + 1 : Nat) : Int))) =
      C.b * tapeVal C g z N + C.phi (g (z + ((N + 1 : Nat) : Int)))
    rw [tapeVal_congr C z N (fun j hj => h j (Nat.le_succ_of_le hj)), h (N + 1) (Nat.le_refl _)]

/-- Changing the cell `z + j` changes the value by the change of its weight times
    `b^(N - j)`. -/
theorem tapeVal_update (C : Cert m n) {f g : Int → Fin n} (z : Int) {j : Nat}
    (hg : ∀ y, y ≠ z + j → g y = f y) :
    ∀ N, j ≤ N → (tapeVal C g z N : Int) =
      tapeVal C f z N + ((C.phi (g (z + j)) : Int) - C.phi (f (z + j))) * (C.b : Int) ^ (N - j)
  | 0, hj => by
    have e : j = 0 := Nat.le_zero.mp hj
    subst e
    show ((C.phi (g z) : Nat) : Int) = (C.phi (f z) : Int) +
      ((C.phi (g (z + ((0 : Nat) : Int))) : Int) - C.phi (f (z + ((0 : Nat) : Int)))) *
        (C.b : Int) ^ (0 - 0)
    simp only [Int.natCast_zero, Int.add_zero, Nat.sub_self, Int.pow_zero, Int.mul_one]
    omega
  | N + 1, hj => by
    show ((C.b * tapeVal C g z N + C.phi (g (z + ((N + 1 : Nat) : Int))) : Nat) : Int) =
      ((C.b * tapeVal C f z N + C.phi (f (z + ((N + 1 : Nat) : Int))) : Nat) : Int) +
        ((C.phi (g (z + j)) : Int) - C.phi (f (z + j))) * (C.b : Int) ^ (N + 1 - j)
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · have ih := tapeVal_update C z hg N (Nat.le_of_lt_succ hlt)
      have hne : z + ((N + 1 : Nat) : Int) ≠ z + j := by omega
      rw [hg _ hne]
      have e : N + 1 - j = (N - j) + 1 := by omega
      rw [e, Int.pow_succ]
      simp only [Int.natCast_add, Int.natCast_mul]
      rw [ih]
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm]
      omega
    · subst heq
      have hc : tapeVal C g z N = tapeVal C f z N :=
        tapeVal_congr C z N fun i hi => hg _ (by omega)
      rw [hc, Nat.sub_self, Int.pow_zero, Int.mul_one]
      simp only [Int.natCast_add, Int.natCast_mul]
      omega

theorem tapeVal_add_le (C : Cert m n) (hb : 2 ≤ C.b) (hphi : ∀ s, C.phi s ≤ C.phiMax)
    (f : Int → Fin n) (z : Int) : ∀ N, tapeVal C f z N + C.phiMax ≤ 2 * C.phiMax * C.b ^ N
  | 0 => by
    show C.phi (f z) + C.phiMax ≤ 2 * C.phiMax * C.b ^ 0
    have := hphi (f z)
    rw [Nat.pow_zero]
    omega
  | N + 1 => by
    show C.b * tapeVal C f z N + C.phi (f (z + ((N + 1 : Nat) : Int))) + C.phiMax ≤
      2 * C.phiMax * C.b ^ (N + 1)
    have ih := Nat.mul_le_mul_left C.b (tapeVal_add_le C hb hphi f z N)
    have h1 := hphi (f (z + ((N + 1 : Nat) : Int)))
    have h2 : 2 * C.phiMax ≤ C.b * C.phiMax := Nat.mul_le_mul_right _ hb
    rw [Nat.pow_succ]
    rw [Nat.mul_add] at ih
    have e : C.b * (2 * C.phiMax * C.b ^ N) = 2 * C.phiMax * (C.b ^ N * C.b) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [e] at ih
    have e2 : C.b * C.phiMax = C.phiMax * C.b := Nat.mul_comm _ _
    omega

/-- A number between `-K` and `K` times a power between `0` and `Y`. -/
theorem head_bounds {k : Int} {K : Nat} {X Y : Int} (hk : k.natAbs ≤ K) (h0 : 0 ≤ X)
    (hXY : X ≤ Y) : -((K : Int) * Y) ≤ k * X ∧ k * X ≤ (K : Int) * Y := by
  have hK1 : -(K : Int) ≤ k := by omega
  have hK2 : k ≤ (K : Int) := by omega
  have hK0 : (0 : Int) ≤ K := Int.natCast_nonneg K
  have a1 := Int.mul_le_mul_of_nonneg_right hK1 h0
  have a2 := Int.mul_le_mul_of_nonneg_right hK2 h0
  have a3 := Int.mul_le_mul_of_nonneg_left hXY hK0
  rw [Int.neg_mul] at a1
  constructor <;> omega

theorem pow_nonneg (b : Nat) (e : Nat) : (0 : Int) ≤ (b : Int) ^ e := by
  rw [← Int.natCast_pow]; exact Int.natCast_nonneg _

theorem pow_le_pow {b : Nat} (hb : 1 ≤ b) {i j : Nat} (h : i ≤ j) :
    (b : Int) ^ i ≤ (b : Int) ^ j := by
  rw [← Int.natCast_pow, ← Int.natCast_pow]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right hb h)

/-! ## One step -/

/-- A step at cell `z + j`, inside the window `[z, z + N - 1]` before and after, lowers the
    scaled potential by at least `b^(N - j - 1)`. -/
theorem step_le {C : Cert m n} {M : TM m n} (hC : Valid C M) {d : PConf m n} {z : Int} {N : Nat}
    (h : ¬ halting M d) (hz : z ≤ d.p) (hz' : z ≤ (next M d).p)
    (hN : d.p - z + 1 ≤ N) (hN' : (next M d).p - z + 1 ≤ N) :
    val C z N (next M d) + (C.b : Int) ^ (N - (d.p - z).toNat - 1) ≤ val C z N d := by
  obtain ⟨w, dir, q', hM⟩ := LowCell.step_exists h
  have hok := hC.2.2.2 d.q (d.f d.p)
  unfold StepOK at hok
  rw [hM] at hok
  have hp' := next_p_of_step hM
  have hq' := next_q_of_step hM
  have hnext := next_of_step hM
  -- the cell under the head
  have hj : d.p = z + ((d.p - z).toNat : Int) := by omega
  have hupd := tapeVal_update C (f := d.f) (g := (next M d).f) z (j := (d.p - z).toNat)
    (fun y hy => next_f_of_ne M d (by omega)) N (by omega)
  have hw : (next M d).f (z + ((d.p - z).toNat : Int)) = w := by
    rw [← hj]; exact next_f_self_of_step hM
  rw [hw, ← hj] at hupd
  have e1 : N - (d.p - z).toNat = (N - (d.p - z).toNat - 1) + 1 := by omega
  generalize hX : (C.b : Int) ^ (N - (d.p - z).toNat - 1) = X at *
  have hX0 : 0 ≤ X := by rw [← hX]; exact pow_nonneg _ _
  unfold val
  rw [hq', hupd, e1, Int.pow_succ, hX]
  cases dir with
  | R =>
    have hb' : (C.b : Int) * ((C.phi w : Int) - C.phi (d.f d.p)) + C.kappa q' -
        C.b * C.kappa d.q ≤ -1 := hok
    have hmul := Int.mul_le_mul_of_nonneg_left hb' hX0
    have e2 : N - ((next M d).p - z).toNat = N - (d.p - z).toNat - 1 := by
      rw [hp']; show N - (d.p + 1 - z).toNat = _; omega
    rw [e2, hX]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] at hmul ⊢
    omega
  | L =>
    have hb' : (C.b : Int) * ((C.phi w : Int) - C.phi (d.f d.p)) + C.b * C.b * C.kappa q' -
        C.b * C.kappa d.q ≤ -1 := hok
    have hmul := Int.mul_le_mul_of_nonneg_left hb' hX0
    have hz'' : z ≤ d.p + -1 := by rw [hp'] at hz'; exact hz'
    have e2 : N - ((next M d).p - z).toNat = (N - (d.p - z).toNat - 1) + 1 + 1 := by
      rw [hp']; show N - (d.p + -1 - z).toNat = _; omega
    rw [e2, Int.pow_succ, Int.pow_succ, hX]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] at hmul ⊢
    omega

/-! ## The bound -/

/-- How many of the first `t` steps of the run from `c` start at a cell `≤ z + L`. -/
def low (M : TM m n) (c : PConf m n) (z : Int) (L : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => low M c z L t + if (iter M t c).p ≤ z + L then 1 else 0

theorem p_le (M : TM m n) (c : PConf m n) : ∀ i, (iter M i c).p ≤ c.p + i
  | 0 => by show c.p ≤ c.p + ((0 : Nat) : Int); omega
  | i + 1 => by
    have := p_le M c i
    rcases next_p M (iter M i c) with h | h | h <;>
      · show (next M (iter M i c)).p ≤ c.p + ((i + 1 : Nat) : Int)
        omega

/-- **The step-potential bound.** While the run from `c` does not halt and stays at cells
    `≥ z`, at most `bound C L` of its steps start at a cell `≤ z + L`. -/
theorem low_le {C : Cert m n} {M : TM m n} (hC : Valid C M) {c : PConf m n} {z : Int} {t : Nat}
    (hrun : ∀ i, i < t → ¬ halting M (iter M i c))
    (hge : ∀ i, i ≤ t → z ≤ (iter M i c).p) (L : Nat) :
    low M c z L t ≤ bound C L := by
  have hb : 2 ≤ C.b := hC.1
  let N := (c.p - z).toNat + t + L + 1
  let Y : Int := (C.b : Int) ^ (N - L - 1)
  have hY0 : 0 ≤ Y := pow_nonneg _ _
  -- the potential paid for every step at a cell `≤ z + L`
  have key : ∀ i, i ≤ t → val C z N (iter M i c) + Y * (low M c z L i : Int) ≤ val C z N c := by
    intro i
    induction i with
    | zero => intro _; show val C z N c + Y * ((0 : Nat) : Int) ≤ _; simp
    | succ i ih =>
      intro hi
      have ih := ih (Nat.le_of_succ_le hi)
      have hpi := p_le M c i
      have hpi' := p_le M c (i + 1)
      have hs := step_le hC (d := iter M i c) (z := z) (N := N) (hrun i hi)
        (hge i (Nat.le_of_succ_le hi)) (hge (i + 1) hi) (by omega) (by
          show (iter M (i + 1) c).p - z + 1 ≤ N; omega)
      show val C z N (next M (iter M i c)) +
        Y * ((low M c z L i + if (iter M i c).p ≤ z + L then 1 else 0 : Nat) : Int) ≤ _
      have hge0 : (0 : Int) ≤ (C.b : Int) ^ (N - ((iter M i c).p - z).toNat - 1) :=
        pow_nonneg _ _
      by_cases hlo : (iter M i c).p ≤ z + L
      · rw [if_pos hlo]
        have hYle : Y ≤ (C.b : Int) ^ (N - ((iter M i c).p - z).toNat - 1) :=
          pow_le_pow (by omega) (by omega)
        simp only [Int.natCast_add, Int.mul_add] at ⊢
        simp only [Int.natCast_one, Int.mul_one]
        omega
      · rw [if_neg hlo]
        simp only [Nat.add_zero]
        omega
  have hk := key t (Nat.le_refl t)
  -- the potential at the start and at the end
  have hT0 := tapeVal_add_le C hb hC.2.1 c.f z N
  have hTt : (0 : Int) ≤ (tapeVal C (iter M t c).f z N : Int) := Int.natCast_nonneg _
  have hbN := pow_le_pow (b := C.b) (by omega) (Nat.sub_le N ((c.p - z).toNat))
  have hbNt := pow_le_pow (b := C.b) (by omega) (Nat.sub_le N (((iter M t c).p - z).toNat))
  have h0 := head_bounds (hC.2.2.1 c.q) (pow_nonneg _ _) hbN
  have ht := head_bounds (hC.2.2.1 (iter M t c).q) (pow_nonneg _ _) hbNt
  unfold val at hk
  -- `b^N = b^(L + 1) · Y`
  have eN : (C.b : Int) ^ N = (C.b : Int) ^ (L + 1) * Y := by
    show (C.b : Int) ^ N = (C.b : Int) ^ (L + 1) * (C.b : Int) ^ (N - L - 1)
    rw [← Int.pow_add]; congr 1; omega
  have hT0' : ((tapeVal C c.f z N : Nat) : Int) + C.phiMax ≤
      2 * (C.phiMax : Int) * (C.b : Int) ^ N := by
    have := Int.ofNat_le.mpr hT0
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at this
    exact_mod_cast this
  have hYpos : 0 < Y := by
    show 0 < (C.b : Int) ^ (N - L - 1)
    rw [← Int.natCast_pow]
    exact Int.ofNat_lt.mpr (Nat.pow_pos (by omega))
  have hfin : Y * (low M c z L t : Int) ≤ Y * (bound C L : Int) := by
    have e : Y * (bound C L : Int) =
        (2 * (C.phiMax : Int) + 2 * C.kMax) * (C.b : Int) ^ N := by
      rw [eN]; unfold bound
      rw [Int.natCast_mul, Int.natCast_pow]
      have h2 : ((2 * C.phiMax + 2 * C.kMax : Nat) : Int) = 2 * (C.phiMax : Int) + 2 * C.kMax := by
        omega
      rw [h2]
      generalize 2 * (C.phiMax : Int) + 2 * C.kMax = A
      generalize (C.b : Int) ^ (L + 1) = B
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e]
    generalize (C.b : Int) ^ N = P at *
    simp only [Int.add_mul, Int.mul_assoc] at hT0' ⊢
    omega
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_left hfin hYpos)

theorem low_eq (M : TM m n) (c : PConf m n) (z : Int) (L : Nat) :
    ∀ t, (∀ i, i < t → (iter M i c).p ≤ z + L) → low M c z L t = t
  | 0, _ => rfl
  | t + 1, h => by
    show low M c z L t + (if (iter M t c).p ≤ z + L then 1 else 0) = t + 1
    rw [low_eq M c z L t (fun i hi => h i (Nat.lt_succ_of_lt hi)), if_pos (h t (Nat.lt_succ_self t))]

/-- A run confined to the window `[z, z + L]` for `t` steps has `t ≤ bound C L`. -/
theorem steps_le {C : Cert m n} {M : TM m n} (hC : Valid C M) {c : PConf m n} {z : Int}
    {L t : Nat} (hrun : ∀ i, i < t → ¬ halting M (iter M i c))
    (hin : ∀ i, i ≤ t → z ≤ (iter M i c).p ∧ (iter M i c).p ≤ z + L) : t ≤ bound C L := by
  have := low_le hC hrun (fun i hi => (hin i hi).1) L
  rwa [low_eq M c z L t (fun i hi => (hin i (Nat.le_of_lt hi)).2)] at this

/-- From a configuration in the window `[z, z + L]`, the run halts or leaves the window within
    `bound C L + 1` steps. -/
theorem exits {C : Cert m n} {M : TM m n} (hC : Valid C M) {c : PConf m n} {z : Int} {L : Nat}
    (h1 : z ≤ c.p) (h2 : c.p ≤ z + L) :
    ∃ i, i ≤ bound C L ∧ (halting M (iter M i c) ∨
      ¬ (z ≤ (iter M (i + 1) c).p ∧ (iter M (i + 1) c).p ≤ z + L)) := by
  refine Decidable.byContradiction fun hno => ?_
  have hall : ∀ i, i ≤ bound C L → ¬ halting M (iter M i c) ∧
      (z ≤ (iter M (i + 1) c).p ∧ (iter M (i + 1) c).p ≤ z + L) := by
    intro i hi
    refine ⟨fun hh => hno ⟨i, hi, Or.inl hh⟩, ?_⟩
    exact Decidable.byContradiction fun hw => hno ⟨i, hi, Or.inr hw⟩
  have := steps_le (t := bound C L + 1) hC (fun i hi => (hall i (by omega)).1) (fun i hi => by
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i => exact (hall i (by omega)).2)
  omega

/-! ## The mirror image -/

/-- How many of the first `t` steps of the run from `c` start at a cell `≥ z - L`. -/
def high (M : TM m n) (c : PConf m n) (z : Int) (L : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => high M c z L t + if z - L ≤ (iter M t c).p then 1 else 0

theorem low_reflect (M : TM m n) (c : PConf m n) (z : Int) (L : Nat) :
    ∀ t, low M.reflect c.reflect (-z) L t = high M c z L t
  | 0 => rfl
  | t + 1 => by
    show low M.reflect c.reflect (-z) L t +
        (if (iter M.reflect t c.reflect).p ≤ -z + L then 1 else 0) =
      high M c z L t + (if z - L ≤ (iter M t c).p then 1 else 0)
    rw [low_reflect M c z L t, iter_reflect]
    show _ + (if -(iter M t c).p ≤ -z + L then 1 else 0) = _
    by_cases h : z - L ≤ (iter M t c).p
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

/-- **The mirror of `low_le`.** With a certificate for the reflected table: while the run from
    `c` does not halt and stays at cells `≤ z`, at most `bound C L` of its steps start at a cell
    `≥ z - L`. -/
theorem high_le {C : Cert m n} {M : TM m n} (hC : Valid C M.reflect) {c : PConf m n} {z : Int}
    {t : Nat} (hrun : ∀ i, i < t → ¬ halting M (iter M i c))
    (hle : ∀ i, i ≤ t → (iter M i c).p ≤ z) (L : Nat) :
    high M c z L t ≤ bound C L := by
  rw [← low_reflect]
  refine low_le hC (fun i hi => ?_) (fun i hi => ?_) L
  · rw [iter_reflect]; exact fun hh => hrun i hi ((halting_reflect M _).1 hh)
  · rw [iter_reflect]; show -z ≤ -(iter M i c).p; have := hle i hi; omega

/-! ## The low-cell condition gives a step potential -/

/-- Some move to the left enters `q`. -/
def Entered (M : TM m n) (q : Fin m) : Prop :=
  ∃ p s w, M.trans p s = .step w .L q

instance (M : TM m n) (q : Fin m) : Decidable (Entered M q) := by
  unfold Entered; infer_instance

/-- The certificate for a table with `LowCell.Cond`: base `4`, weight `20` on every non-blank,
    `-8` on the states a move to the left enters and `28` on the rest. -/
def condCert [NeZero n] (M : TM m n) : Cert m n where
  b := 4
  phi s := if s = blank n then 0 else 20
  kappa q := if Entered M q then -8 else 28
  phiMax := 20
  kMax := 28

theorem kappa_bounds (M : TM m n) (q : Fin m) :
    (-8 : Int) ≤ (if Entered M q then (-8 : Int) else 28) ∧
      (if Entered M q then (-8 : Int) else 28) ≤ 28 := by
  by_cases h : Entered M q
  · rw [if_pos h]; decide
  · rw [if_neg h]; decide

theorem valid_of_cond [NeZero n] {M : TM m n} (hM : LowCell.Cond M) : Valid (condCert M) M := by
  refine ⟨show 2 ≤ 4 by decide, fun s => ?_, fun q => ?_, fun q s => ?_⟩
  · show (if s = blank n then 0 else 20) ≤ 20
    split <;> omega
  · show (if Entered M q then (-8 : Int) else 28).natAbs ≤ 28
    split <;> decide
  · unfold StepOK
    cases hT : M.trans q s with
    | halt => trivial
    | step w d q' =>
      have hw : (if w = blank n then 0 else 20 : Nat) ≤ 20 := by split <;> omega
      have hq := kappa_bounds M q
      have hq' := kappa_bounds M q'
      cases d with
      | L =>
        have hE : Entered M q' := ⟨q, s, w, hT⟩
        show (4 : Int) * (((if w = blank n then 0 else 20 : Nat) : Int) -
            ((if s = blank n then 0 else 20 : Nat) : Int)) +
          4 * 4 * (if Entered M q' then (-8 : Int) else 28) -
          4 * (if Entered M q then (-8 : Int) else 28) ≤ -1
        rw [if_pos hE]
        have hs0 : (0 : Int) ≤ ((if s = blank n then 0 else 20 : Nat) : Int) :=
          Int.natCast_nonneg _
        omega
      | R =>
        show (4 : Int) * (((if w = blank n then 0 else 20 : Nat) : Int) -
            ((if s = blank n then 0 else 20 : Nat) : Int)) +
          (if Entered M q' then (-8 : Int) else 28) -
          4 * (if Entered M q then (-8 : Int) else 28) ≤ -1
        by_cases hE : Entered M q
        · obtain ⟨p, s0, w0, hp⟩ := hE
          obtain ⟨hs, hw0⟩ := hM p s0 w0 q hp s w q' hT
          have hE' : Entered M q := ⟨p, s0, w0, hp⟩
          rw [if_pos hE', if_pos hw0, if_neg hs]
          omega
        · rw [if_neg hE]
          have hs0 : (0 : Int) ≤ ((if s = blank n then 0 else 20 : Nat) : Int) :=
            Int.natCast_nonneg _
          omega

/-- **Under the low-cell condition** a run that does not halt and stays at cells `≥ z` takes
    at most `96 · 4^(L + 1)` steps at cells `≤ z + L`. -/
theorem low_le_of_cond [NeZero n] {M : TM m n} (hM : LowCell.Cond M) {c : PConf m n} {z : Int}
    {t : Nat} (hrun : ∀ i, i < t → ¬ halting M (iter M i c))
    (hge : ∀ i, i ≤ t → z ≤ (iter M i c).p) (L : Nat) :
    low M c z L t ≤ 96 * 4 ^ (L + 1) :=
  low_le (valid_of_cond hM) hrun hge L

/-- The mirror of `low_le_of_cond`, under `LowCell.CondR`. -/
theorem high_le_of_condR [NeZero n] {M : TM m n} (hM : LowCell.CondR M) {c : PConf m n}
    {z : Int} {t : Nat} (hrun : ∀ i, i < t → ¬ halting M (iter M i c))
    (hle : ∀ i, i ≤ t → (iter M i c).p ≤ z) (L : Nat) :
    high M c z L t ≤ 96 * 4 ^ (L + 1) :=
  high_le (valid_of_cond hM) hrun hle L

/-! ## Worked examples: #12 and #24 of `(4, 2)`

The potentials the lowcell lane (#12, `decidability/targets/4x2-few.md`) and the growing-tier
lane (#24, `decidability/targets/4x2-growing-tier.md` §6.2) found by hand, as certificates. In
their units, #12's `Psi = Σ f(i) 2^(-i) - kappa(q) 2^(-p)` with `kappa = (1, 6/5, 5/4, 1/2)`
falls by at least `2^(-p)/20` at every step; scaled by 20 and with the sign of `kappa` turned to
this file's convention it is `cert12`. #24's `Psi = Σ_{p ∈ S} 2^p + kappa(q) 2^pos` with
`kappa = (4/5, -9/10, -1/2, 0)` is a potential of the same kind for the mirror image, so its
certificate, scaled by 10, is for `m24.reflect`. Both tables also satisfy the low-cell
condition on that side, which gives a second certificate at base `4` for free.
-/

namespace Examples

/-- Standard-format TM (4, 2): `0LB---_1LC0RD_1LB0LA_1LC1RB` (#12). -/
def m12 : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-- Standard-format TM (4, 2): `1LB---_0RC0LD_1RB0LA_0LC0RC` (#24). -/
def m24 : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

/-- #12's potential: base 2, weight 20 on a 1, `kappa = -20 (1, 6/5, 5/4, 1/2)`. The seven
    brackets are `-56, -12, -2, -6, -70, -40, -4` (twice the lane's `-7/5, -3/10, -1/20, -3/20,
    -7/4, -1, -1/10` times 20). -/
def cert12 : Cert 4 2 where
  b := 2
  phi s := if s.val = 0 then 0 else 20
  kappa q := [(-20 : Int), -24, -25, -10].getD q.val 0
  phiMax := 20
  kMax := 25

theorem valid12 : Valid cert12 m12 := by decide

/-- #12: while a run does not halt and stays at cells `≥ z`, at most `90 · 2^(L + 1)` of its
    steps are at cells `≤ z + L`. -/
theorem low12 {c : PConf 4 2} {z : Int} {t : Nat} (hrun : ∀ i, i < t → ¬ halting m12 (iter m12 i c))
    (hge : ∀ i, i ≤ t → z ≤ (iter m12 i c).p) (L : Nat) :
    low m12 c z L t ≤ 90 * 2 ^ (L + 1) :=
  low_le valid12 hrun hge L

theorem cond12 : LowCell.Cond m12 := by decide

/-- #24's potential, for the mirror image: base 2, weight 10 on a 1, `kappa = 10 (4/5, -9/10,
    -1/2, 0)`. -/
def cert24 : Cert 4 2 where
  b := 2
  phi s := if s.val = 0 then 0 else 10
  kappa q := [(8 : Int), -9, -5, 0].getD q.val 0
  phiMax := 10
  kMax := 9

theorem valid24 : Valid cert24 m24.reflect := by decide

/-- #24: while a run does not halt and stays at cells `≤ z`, at most `38 · 2^(L + 1)` of its
    steps are at cells `≥ z - L`. -/
theorem high24 {c : PConf 4 2} {z : Int} {t : Nat}
    (hrun : ∀ i, i < t → ¬ halting m24 (iter m24 i c))
    (hle : ∀ i, i ≤ t → (iter m24 i c).p ≤ z) (L : Nat) :
    high m24 c z L t ≤ 38 * 2 ^ (L + 1) :=
  high_le valid24 hrun hle L

theorem condR24 : LowCell.CondR m24 := by decide

end Examples

end StepPotential

end Utmost
