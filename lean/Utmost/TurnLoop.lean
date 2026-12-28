import Utmost.FirstVisit
import Utmost.Threshold
import Utmost.Pigeonhole

/-!
# The loop that turns zeros into ones

A two-symbol machine whose one instruction moving left is the loop
`δ(q, 0) = (1, L, q)`, and whose instruction `δ(q, 1)`, the *turn*, halts or
writes `1` (`Shape M q`). This file bounds the crossings of every boundary in
a halting run of such a machine by a function of the tape (`boundedOn`), which
`Utmost/OneTurn.lean` turns into a decider. The case where the turn writes
`0` is not decided here; see `decidability/targets/4x2-structure.md`,
section 3.6.

## The argument

Every instruction but the loop moves right or halts. The loop runs left
turning zeros into ones and stops at the first `1`. Throughout, `hi` is the
rightmost cell the head has been on; every cell right of the head up to `hi`
holds `1`, since it was last left by the loop.

**Crossings and the frontier** (`pot`). Fix a boundary `β` and let `γ` be `1`
when the head is right of `β`, in `q`, on a `0`, and `0` otherwise. Then the
crossings of `β` from right to left, plus `γ`, are at most `hi − start + 1`:
a step of the loop has `γ = 1` before it and is a crossing only if it lands
left of `β`, where `γ = 0`; a step right onto a cell already visited lands on
a `1`; a step right onto a new cell raises `hi`. So what has to be bounded is
`hi`. This part does not use what the turn writes.

**Lost** (`Lost`, `safe_iter`). In `q` on a `0` with zeros all the way left
the machine runs left for ever. So a halting run stays right of the stored
tape's left end and writes nothing left of it.

**The walk** (`u`, `tz`). After the loop stops at a `1` the machine goes
right again over ones only, so the states it takes are one fixed sequence
`u 0 = q, u 1, …`, each the state `δ(·, 1)` of the one before leads to, and
the symbols it writes are fixed too; `tz i` counts the zeros at the end of
the first `i` of them. The first is `1`, because the turn writes `1`.

**The frontier system** (`G`, `Mode`, `inv_next`, `inv_halt`). Take the head on a new
cell beyond the stored tape, in state `s`, with the nearest `1` below at
distance `d`. If `s ≠ q` the instruction `δ(s, 0)` halts, or writes `0` and
leaves `(s', d + 1)` on the next cell, or writes `1` and leaves `(s', 1)`. If
`s = q` the loop runs down `d` cells and the walk comes back up over `d + 1`
ones; if none of `u 0, …, u d` halts on a `1` the head arrives on the next
new cell in `u (d + 1)`, and the nearest `1` below is at distance
`1 + tz (d + 1)`. That is at most `d + 1`: the `1` the loop stopped at is
still there, and nothing below it is read again. So `hi` is where the system
started plus the number of steps it has made. The system carries `a = u d`
as a second component of its control.

**A counter with resets** (`dichotomy`, `G0`, `tame`, `Resets.Agree`). The sequence
`u` is periodic after at most `m` terms. If a symbol written in the periodic
part is `1`, then `tz ≤ 2m` always and every round lands at a distance of at
most `2m + 1`. If none is, let `k` be the place of the last `1`: from
`d = 2m` on, a round lands at `d + 1 − k`, and the state to carry there is
what a fixed number of further steps of the walk make of `a`. So from `2m`
on a step halts, or adds a fixed number, at most `1`, to `d` without reading
it, or lands at `2m + 1` at most. The last is a *reset*.

**The bound** (`Resets.halts_within`, `system_halts`, `reach`).
`Utmost/Threshold.lean` bounds the counter of a halting run of a system with
no resets. A system with resets is such a system after its last reset,
started at the reset's landing place, so its counter is bounded as well, and
a halting run repeats no configuration. With `m` states, on a tape with
`left` and `right` stored cells either side of the head, the system makes
fewer than `m² · (K + 1)` steps, `K = left + right + 6m + 3 + m²`, and the
head gets no further right than that many cells past the stored tape.
-/

namespace Utmost

namespace TurnLoop

open PConf Crossing FirstVisit

theorem sym_cases (s : Fin 2) : s = 0 ∨ s = 1 :=
  match s with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-! ## Counters with resets -/

namespace Resets

variable {S : Type} {step step₀ : Threshold.Conf S → Option (Threshold.Conf S)}

/-- At `x` the system `step` does what `step₀` does, or `step₀` halts and
    `step` lands at `J` at most: a reset. -/
def Agree (step step₀ : Threshold.Conf S → Option (Threshold.Conf S)) (J : Nat)
    (x : Threshold.Conf S) : Prop :=
  step₀ x = step x ∨ (step₀ x = none ∧ ∀ y, step x = some y → y.2 ≤ J)

/-- From a configuration of a run of `step`, the run of `step₀` follows it
    until it halts. -/
theorem follow {J : Nat} {c : Threshold.Conf S}
    (hag : ∀ t x, Threshold.run step t c = some x → Agree step step₀ J x) {r : Nat}
    {xr : Threshold.Conf S} (hr : Threshold.run step r c = some xr) :
    ∀ i, Threshold.run step₀ i xr = Threshold.run step (r + i) c ∨
      ∃ j, j ≤ i ∧ Threshold.run step₀ j xr = none
  | 0 => Or.inl hr.symm
  | i + 1 => by
    rcases follow hag hr i with e | ⟨j, hj, h⟩
    · cases hx : Threshold.run step (r + i) c with
      | none => exact Or.inr ⟨i, by omega, e.trans hx⟩
      | some x =>
        rcases hag (r + i) x hx with h | ⟨h, _⟩
        · refine Or.inl ?_
          rw [Threshold.run_succ_of (e.trans hx), h]
          exact (Threshold.run_succ_of hx).symm
        · refine Or.inr ⟨i + 1, Nat.le_refl _, ?_⟩
          rw [Threshold.run_succ_of (e.trans hx), h]
    · exact Or.inr ⟨j, by omega, h⟩

/-- In a run that halts the counter stays under the bound of `Threshold` for
    a start at `L₀ + J`. -/
theorem counter_le {H D J N : Nat} {code : S → Nat} (hT : Threshold.Tame step₀ H D J)
    (hlt : ∀ σ, code σ < N) (hinj : ∀ σ σ', code σ = code σ' → σ = σ') {σ₀ : S} {L₀ : Nat}
    (hag : ∀ t x, Threshold.run step t (σ₀, L₀) = some x → Agree step step₀ J x)
    (hhalt : ∃ T, Threshold.run step T (σ₀, L₀) = none) :
    ∀ (t : Nat) (σ : S) (L : Nat), Threshold.run step t (σ₀, L₀) = some (σ, L) →
      L ≤ Threshold.cap N H D J (L₀ + J) := by
  intro t σ L ht
  obtain ⟨T, hT'⟩ := hhalt
  -- the stretch since the last reset
  have hP : ∃ r, r ≤ t ∧ ∀ i, r ≤ i → i < t → ∀ x,
      Threshold.run step i (σ₀, L₀) = some x → step₀ x = step x :=
    ⟨t, Nat.le_refl t, fun i h1 h2 => absurd h2 (by omega)⟩
  refine first_elim hP fun r ⟨hrt, hclean⟩ hmin => ?_
  clear hP
  obtain ⟨σr, Lr, hr⟩ := Threshold.run_some_before ht r hrt
  have hLr : Lr ≤ L₀ + J := by
    cases r with
    | zero =>
      have e : some (σ₀, L₀) = some (σr, Lr) := hr
      obtain ⟨_, rfl⟩ := Threshold.pair_inj e
      omega
    | succ r' =>
      obtain ⟨σp, Lp, hp⟩ := Threshold.run_some_before hr r' (by omega)
      have hstep : step (σp, Lp) = some (σr, Lr) := by
        rw [← Threshold.run_succ_of hp]
        exact hr
      rcases hag r' _ hp with h | ⟨_, hJ⟩
      · exfalso
        refine hmin r' (by omega) ⟨by omega, fun i h1 h2 x hx => ?_⟩
        by_cases hi : i = r'
        · subst hi
          rw [hp] at hx
          cases hx
          exact h
        · exact hclean i (by omega) h2 x hx
      · have h2 : (σr, Lr).2 ≤ J := hJ _ hstep
        have h3 : Lr ≤ J := h2
        omega
  have hfol : ∀ i, r + i ≤ t →
      Threshold.run step₀ i (σr, Lr) = Threshold.run step (r + i) (σ₀, L₀) := by
    intro i
    induction i with
    | zero => intro _; exact hr.symm
    | succ i ih =>
      intro hi
      have e := ih (by omega)
      obtain ⟨σi, Li, hx⟩ := Threshold.run_some_before ht (r + i) (by omega)
      have h1 := hclean (r + i) (by omega) (by omega) _ hx
      rw [Threshold.run_succ_of (e.trans hx), h1]
      exact (Threshold.run_succ_of hx).symm
  have hst : Threshold.run step₀ (t - r) (σr, Lr) = some (σ, L) := by
    rw [hfol (t - r) (by omega), show r + (t - r) = t by omega]
    exact ht
  have hh0 : ∃ T', Threshold.run step₀ T' (σr, Lr) = none := by
    have hTt : t < T := by
      apply Nat.lt_of_not_le
      intro hle
      rw [Threshold.run_none_mono hT' t hle] at ht
      cases ht
    rcases follow hag hr (T - r) with h | ⟨j, _, h⟩
    · refine ⟨T - r, ?_⟩
      rw [h, show r + (T - r) = T by omega]
      exact hT'
    · exact ⟨j, h⟩
  have hC : Threshold.Coded step₀ (σr, Lr) N code :=
    ⟨fun _ σ _ _ => hlt σ, fun _ _ σ σ' _ _ _ _ h => hinj σ σ' h⟩
  have h5 := Threshold.counter_le hT hC hh0 (t - r) σ L hst
  unfold Threshold.cap at h5 ⊢
  omega

/-- **A run with resets that halts does so within `N · (cap + 1)` steps.** -/
theorem halts_within {H D J N : Nat} {code : S → Nat} (hT : Threshold.Tame step₀ H D J)
    (hlt : ∀ σ, code σ < N) (hinj : ∀ σ σ', code σ = code σ' → σ = σ') (σ₀ : S) (L₀ : Nat)
    (hag : ∀ t x, Threshold.run step t (σ₀, L₀) = some x → Agree step step₀ J x)
    (hhalt : ∃ T, Threshold.run step T (σ₀, L₀) = none) :
    Threshold.run step (N * (Threshold.cap N H D J (L₀ + J) + 1)) (σ₀, L₀) = none := by
  cases hend : Threshold.run step (N * (Threshold.cap N H D J (L₀ + J) + 1)) (σ₀, L₀) with
  | none => rfl
  | some y =>
    exfalso
    have hdef : ∀ t, t ≤ N * (Threshold.cap N H D J (L₀ + J) + 1) → ∃ σ L,
        Threshold.run step t (σ₀, L₀) = some (σ, L) ∧
          L < Threshold.cap N H D J (L₀ + J) + 1 := by
      intro t ht
      obtain ⟨σ, L, h⟩ := Threshold.run_some_before hend t ht
      exact ⟨σ, L, h, Nat.lt_succ_of_le (counter_le hT hlt hinj hag hhalt t σ L h)⟩
    obtain ⟨i, j, hij, hj, he⟩ := exists_repeat_nat (N * (Threshold.cap N H D J (L₀ + J) + 1))
      (Threshold.num step code (σ₀, L₀) (Threshold.cap N H D J (L₀ + J) + 1)) (fun t ht => by
        obtain ⟨σ, L, h, hL⟩ := hdef t ht
        rw [Threshold.num_of h]
        have h1 : (code σ + 1) * (Threshold.cap N H D J (L₀ + J) + 1) ≤
            N * (Threshold.cap N H D J (L₀ + J) + 1) := Nat.mul_le_mul_right _ (hlt σ)
        rw [Nat.succ_mul] at h1
        omega)
    obtain ⟨σi, Li, hi, hLi⟩ := hdef i (by omega)
    obtain ⟨σj, Lj, hj', hLj⟩ := hdef j hj
    rw [Threshold.num_of hi, Threshold.num_of hj'] at he
    obtain ⟨e1, e2⟩ := Threshold.digits hLi hLj he
    have e3 : σi = σj := hinj _ _ e1
    subst e2 e3
    obtain ⟨T, hT'⟩ := hhalt
    exact Threshold.no_halt_of_repeat hij hi hj' T hT'

end Resets

variable {m : Nat}

/-! ## The walk -/

/-- The state `δ(s, 1)` leads to; `s` itself if it halts. -/
def sig (M : TM m 2) (s : Fin m) : Fin m :=
  match M.trans s 1 with
  | .step _ _ p => p
  | .halt => s

/-- The symbol `δ(s, 1)` writes; `1` if it halts. -/
def wr (M : TM m 2) (s : Fin m) : Fin 2 :=
  match M.trans s 1 with
  | .step w _ _ => w
  | .halt => 1

theorem sig_of {M : TM m 2} {s : Fin m} {w : Fin 2} {d : Dir} {p : Fin m}
    (h : M.trans s 1 = .step w d p) : sig M s = p := by
  unfold sig
  rw [h]

theorem wr_of {M : TM m 2} {s : Fin m} {w : Fin 2} {d : Dir} {p : Fin m}
    (h : M.trans s 1 = .step w d p) : wr M s = w := by
  unfold wr
  rw [h]

theorem sig_halt {M : TM m 2} {s : Fin m} (h : M.trans s 1 = .halt) : sig M s = s := by
  unfold sig
  rw [h]

/-- The states of the walk from `q` over ones. -/
def u (M : TM m 2) (q : Fin m) : Nat → Fin m
  | 0 => q
  | i + 1 => sig M (u M q i)

/-- The number of zeros at the end of the first `i` symbols the walk
    writes. -/
def tz (M : TM m 2) (q : Fin m) : Nat → Nat
  | 0 => 0
  | i + 1 => if wr M (u M q i) = 1 then 0 else tz M q i + 1

/-- `e` steps of the walk, from any state. -/
def pw (M : TM m 2) : Nat → Fin m → Fin m
  | 0, a => a
  | e + 1, a => sig M (pw M e a)

theorem pw_u (M : TM m 2) (q : Fin m) (d : Nat) : ∀ e, pw M e (u M q d) = u M q (d + e)
  | 0 => rfl
  | e + 1 => by
    show sig M (pw M e (u M q d)) = sig M (u M q (d + e))
    rw [pw_u M q d e]

/-- A state of the walk that halts on `1` is where the walk stays. -/
theorem u_halt {M : TM m 2} {q : Fin m} {i : Nat} (h : M.trans (u M q i) 1 = .halt) :
    ∀ k, u M q (i + k) = u M q i
  | 0 => rfl
  | k + 1 => by
    show sig M (u M q (i + k)) = u M q i
    rw [u_halt h k]
    exact sig_halt h

theorem tz_le (M : TM m 2) (q : Fin m) : ∀ n, tz M q n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show (if wr M (u M q n) = 1 then 0 else tz M q n + 1) ≤ n + 1
    have := tz_le M q n
    by_cases h : wr M (u M q n) = 1
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

/-- The last `tz n` of the first `n` symbols are not `1`. -/
theorem tz_zeros (M : TM m 2) (q : Fin m) :
    ∀ n r, n ≤ r + tz M q n → r < n → wr M (u M q r) ≠ 1
  | 0, r, _, h2 => by omega
  | n + 1, r, h1, h2 => by
    have e : tz M q (n + 1) = if wr M (u M q n) = 1 then 0 else tz M q n + 1 := rfl
    by_cases h : wr M (u M q n) = 1
    · rw [e, if_pos h] at h1
      omega
    · rw [e, if_neg h] at h1
      by_cases hr : r = n
      · rw [hr]; exact h
      · exact tz_zeros M q n r (by omega) (by omega)

/-- After the last `1` the zeros are counted from it. -/
theorem tz_after {M : TM m 2} {q : Fin m} {k : Nat} (h1 : wr M (u M q k) = 1)
    (h0 : ∀ r, k < r → wr M (u M q r) ≠ 1) : ∀ e, tz M q (k + e + 1) = e
  | 0 => by
    show (if wr M (u M q k) = 1 then 0 else tz M q k + 1) = 0
    rw [if_pos h1]
  | e + 1 => by
    show (if wr M (u M q (k + e + 1)) = 1 then 0 else tz M q (k + e + 1) + 1) = e + 1
    rw [if_neg (h0 _ (by omega)), tz_after h1 h0 e]

theorem u_period {M : TM m 2} {q : Fin m} {i l : Nat} (h : u M q (i + l) = u M q i) :
    ∀ k, u M q (i + k + l) = u M q (i + k)
  | 0 => h
  | k + 1 => by
    have e : i + (k + 1) + l = (i + k + l) + 1 := by omega
    rw [e]
    show sig M (u M q (i + k + l)) = sig M (u M q (i + k))
    rw [u_period h k]

theorem u_period' {M : TM m 2} {q : Fin m} {i l : Nat} (h : u M q (i + l) = u M q i) (n : Nat)
    (hn : i ≤ n) : u M q (n + l) = u M q n := by
  have h1 := u_period h (n - i)
  rw [show i + (n - i) = n by omega] at h1
  exact h1

theorem u_periods {M : TM m 2} {q : Fin m} {i l : Nat} (h : u M q (i + l) = u M q i) :
    ∀ j n, i ≤ n → u M q (n + j * l) = u M q n
  | 0, n, _ => by rw [Nat.zero_mul]; rfl
  | j + 1, n, hn => by
    rw [Nat.succ_mul, ← Nat.add_assoc, u_period' h (n + j * l) (by omega)]
    exact u_periods h j n hn

theorem last_one (P : Nat → Prop) [DecidablePred P] (h0 : P 0) :
    ∀ B, (∀ r, B ≤ r → ¬ P r) → ∃ k, k < B ∧ P k ∧ ∀ r, k < r → ¬ P r
  | 0, h => absurd h0 (h 0 (Nat.le_refl 0))
  | B + 1, h => by
    by_cases hB : P B
    · exact ⟨B, by omega, hB, fun r hr => h r (by omega)⟩
    · obtain ⟨k, hk, h1, h2⟩ := last_one P h0 B (fun r hr => by
        by_cases e : r = B
        · rw [e]; exact hB
        · exact h r (by omega))
      exact ⟨k, by omega, h1, h2⟩

/-- **The walk's zeros.** Either the zeros at the end of what the walk writes
    never number more than `2m`, or from `d = 2m` on a round's count is
    `d - k` for a fixed `k`, and the state at the place it lands on is a
    function of the state at `d`. -/
theorem dichotomy (M : TM m 2) (q : Fin m) (hq : wr M q = 1) :
    ∃ (k : Nat) (bk : Fin m → Fin m), k ≤ 2 * m ∧
      ((∀ n, tz M q n ≤ 2 * m) ∨
        ∀ d, 2 * m ≤ d → tz M q (d + 1) + k = d ∧ bk (u M q d) = u M q (d + 1 - k)) := by
  obtain ⟨i, j, hij, hjm, he⟩ := exists_repeat (fun n => u M q n)
  obtain ⟨l, hl⟩ : ∃ l, j = i + (l + 1) := ⟨j - i - 1, by omega⟩
  subst hl
  have hper : u M q (i + (l + 1)) = u M q i := he.symm
  by_cases hone : ∃ r, r < l + 1 ∧ wr M (u M q (i + r)) = 1
  · obtain ⟨r1, h2, h3⟩ := hone
    refine ⟨0, id, by omega, Or.inl ?_⟩
    have hP : ∀ k, ∃ r, i + k ≤ r ∧ r < i + k + (l + 1) ∧ wr M (u M q r) = 1 := by
      intro k
      induction k with
      | zero => exact ⟨i + r1, by omega, by omega, h3⟩
      | succ k ih =>
        obtain ⟨r, hr1, hr2, hr3⟩ := ih
        by_cases hr : r = i + k
        · refine ⟨r + (l + 1), by omega, by omega, ?_⟩
          rw [u_period' hper r (by omega)]
          exact hr3
        · exact ⟨r, by omega, by omega, hr3⟩
    intro n
    apply Nat.le_of_not_lt
    intro hlt
    have h4 := tz_le M q n
    obtain ⟨r, hr1, hr2, hr3⟩ := hP (n - (i + (l + 1)))
    exact tz_zeros M q n r (by omega) (by omega) hr3
  · have hzero : ∀ r, i ≤ r → wr M (u M q r) ≠ 1 := by
      have hQ : ∀ k r, i + k ≤ r → r < i + k + (l + 1) → wr M (u M q r) ≠ 1 := by
        intro k
        induction k with
        | zero =>
          intro r h1 h2 h3
          exact hone ⟨r - i, by omega, by rw [show i + (r - i) = r by omega]; exact h3⟩
        | succ k ih =>
          intro r h1 h2
          by_cases hr : r < i + k + (l + 1)
          · exact ih r (by omega) hr
          · have e : r = (i + k) + (l + 1) := by omega
            rw [e, u_period' hper (i + k) (by omega)]
            exact ih (i + k) (by omega) (by omega)
      intro r hr
      exact hQ (r - i) r (by omega) (by omega)
    obtain ⟨k, hk, hk1, hk0⟩ := last_one (fun r => wr M (u M q r) = 1) hq i hzero
    refine ⟨k, pw M (k * l + 1), by omega, Or.inr ?_⟩
    intro d hd
    constructor
    · have h1 := tz_after hk1 hk0 (d - k)
      rw [show k + (d - k) + 1 = d + 1 by omega] at h1
      omega
    · rw [pw_u]
      have h2 : k * (l + 1) = k * l + k := Nat.mul_succ k l
      have e : d + (k * l + 1) = (d + 1 - k) + k * (l + 1) := by omega
      rw [e, u_periods hper k (d + 1 - k) (by omega)]

/-! ## The frontier system -/

/-- The control of the frontier system: the state on the new cell, and the
    state of the walk at the distance of the nearest `1`. -/
abbrev Ctl (m : Nat) : Type := Fin m × Fin m

/-- One step of the frontier system: from a new cell to the next. -/
def G (M : TM m 2) (q : Fin m) (x : Threshold.Conf (Ctl m)) : Option (Threshold.Conf (Ctl m)) :=
  if x.1.1 = q then
    match M.trans x.1.2 1 with
    | .halt => none
    | .step _ _ _ =>
      some ((sig M x.1.2, u M q (1 + tz M q (x.2 + 1))), 1 + tz M q (x.2 + 1))
  else
    match M.trans x.1.1 0 with
    | .halt => none
    | .step w _ s' =>
      if w = 0 then some ((s', sig M x.1.2), x.2 + 1) else some ((s', u M q 1), 1)

/-- The system with its resets made halts: `b` says whether a round from
    `2m` or more lands at `d + 1 - k`, with the state `bk a`, or is a
    reset. -/
def G0 (M : TM m 2) (q : Fin m) (b : Bool) (k : Nat) (bk : Fin m → Fin m)
    (x : Threshold.Conf (Ctl m)) : Option (Threshold.Conf (Ctl m)) :=
  if x.1.1 = q then
    match M.trans x.1.2 1 with
    | .halt => none
    | .step _ _ _ =>
      if 2 * m ≤ x.2 then
        if b = true then some ((sig M x.1.2, bk x.1.2), x.2 + 1 - k) else none
      else some ((sig M x.1.2, u M q (1 + tz M q (x.2 + 1))), 1 + tz M q (x.2 + 1))
  else
    match M.trans x.1.1 0 with
    | .halt => none
    | .step w _ s' => if w = 0 then some ((s', sig M x.1.2), x.2 + 1) else none

section Steps

variable {M : TM m 2} {q : Fin m}

theorem G_round_halt {a : Fin m} (h : M.trans a 1 = .halt) (d : Nat) :
    G M q ((q, a), d) = none := by
  show (if q = q then (match M.trans a 1 with
    | .halt => none
    | .step _ _ _ => some ((sig M a, u M q (1 + tz M q (d + 1))), 1 + tz M q (d + 1))) else _) = _
  rw [if_pos rfl, h]

theorem G_round {a : Fin m} {w : Fin 2} {dir : Dir} {p : Fin m} (h : M.trans a 1 = .step w dir p)
    (d : Nat) :
    G M q ((q, a), d) = some ((sig M a, u M q (1 + tz M q (d + 1))), 1 + tz M q (d + 1)) := by
  show (if q = q then (match M.trans a 1 with
    | .halt => none
    | .step _ _ _ => some ((sig M a, u M q (1 + tz M q (d + 1))), 1 + tz M q (d + 1))) else _) = _
  rw [if_pos rfl, h]

theorem G_blank_halt {s : Fin m} (hs : s ≠ q) (h : M.trans s 0 = .halt) (a : Fin m) (d : Nat) :
    G M q ((s, a), d) = none := by
  show (if s = q then _ else (match M.trans s 0 with
    | .halt => none
    | .step w _ s' =>
      if w = 0 then some ((s', sig M a), d + 1) else some ((s', u M q 1), 1))) = _
  rw [if_neg hs, h]

theorem G_blank0 {s : Fin m} (hs : s ≠ q) {dir : Dir} {s' : Fin m}
    (h : M.trans s 0 = .step 0 dir s') (a : Fin m) (d : Nat) :
    G M q ((s, a), d) = some ((s', sig M a), d + 1) := by
  show (if s = q then _ else (match M.trans s 0 with
    | .halt => none
    | .step w _ s' =>
      if w = 0 then some ((s', sig M a), d + 1) else some ((s', u M q 1), 1))) = _
  rw [if_neg hs, h]
  rfl

theorem G_blank1 {s : Fin m} (hs : s ≠ q) {dir : Dir} {s' : Fin m}
    (h : M.trans s 0 = .step 1 dir s') (a : Fin m) (d : Nat) :
    G M q ((s, a), d) = some ((s', u M q 1), 1) := by
  show (if s = q then _ else (match M.trans s 0 with
    | .halt => none
    | .step w _ s' =>
      if w = 0 then some ((s', sig M a), d + 1) else some ((s', u M q 1), 1))) = _
  rw [if_neg hs, h]
  rfl

variable {b : Bool} {k : Nat} {bk : Fin m → Fin m}

theorem G0_round_halt {a : Fin m} (h : M.trans a 1 = .halt) (d : Nat) :
    G0 M q b k bk ((q, a), d) = none := by
  show (if q = q then (match M.trans a 1 with
    | .halt => none
    | .step _ _ _ =>
      if 2 * m ≤ d then
        if b = true then some ((sig M a, bk a), d + 1 - k) else none
      else some ((sig M a, u M q (1 + tz M q (d + 1))), 1 + tz M q (d + 1))) else _) = _
  rw [if_pos rfl, h]

theorem G0_round {a : Fin m} {w : Fin 2} {dir : Dir} {p : Fin m}
    (h : M.trans a 1 = .step w dir p) (d : Nat) :
    G0 M q b k bk ((q, a), d) =
      if 2 * m ≤ d then
        if b = true then some ((sig M a, bk a), d + 1 - k) else none
      else some ((sig M a, u M q (1 + tz M q (d + 1))), 1 + tz M q (d + 1)) := by
  show (if q = q then (match M.trans a 1 with
    | .halt => none
    | .step _ _ _ =>
      if 2 * m ≤ d then
        if b = true then some ((sig M a, bk a), d + 1 - k) else none
      else some ((sig M a, u M q (1 + tz M q (d + 1))), 1 + tz M q (d + 1))) else _) = _
  rw [if_pos rfl, h]

theorem G0_blank_halt {s : Fin m} (hs : s ≠ q) (h : M.trans s 0 = .halt) (a : Fin m) (d : Nat) :
    G0 M q b k bk ((s, a), d) = none := by
  show (if s = q then _ else (match M.trans s 0 with
    | .halt => none
    | .step w _ s' => if w = 0 then some ((s', sig M a), d + 1) else none)) = _
  rw [if_neg hs, h]

theorem G0_blank0 {s : Fin m} (hs : s ≠ q) {dir : Dir} {s' : Fin m}
    (h : M.trans s 0 = .step 0 dir s') (a : Fin m) (d : Nat) :
    G0 M q b k bk ((s, a), d) = some ((s', sig M a), d + 1) := by
  show (if s = q then _ else (match M.trans s 0 with
    | .halt => none
    | .step w _ s' => if w = 0 then some ((s', sig M a), d + 1) else none)) = _
  rw [if_neg hs, h]
  rfl

theorem G0_blank1 {s : Fin m} (hs : s ≠ q) {dir : Dir} {s' : Fin m}
    (h : M.trans s 0 = .step 1 dir s') (a : Fin m) (d : Nat) :
    G0 M q b k bk ((s, a), d) = none := by
  show (if s = q then _ else (match M.trans s 0 with
    | .halt => none
    | .step w _ s' => if w = 0 then some ((s', sig M a), d + 1) else none)) = _
  rw [if_neg hs, h]
  rfl

end Steps

/-- With its resets made halts the system does not read a counter of `2m` or
    more. -/
theorem tame (M : TM m 2) (q : Fin m) (b : Bool) (k : Nat) (bk : Fin m → Fin m)
    (hk : k ≤ 2 * m) : Threshold.Tame (G0 M q b k bk) (2 * m) 1 (2 * m + 1) where
  shift := by
    rintro ⟨s, a⟩ L e hL
    by_cases hs : s = q
    · have hs' : q = s := hs.symm
      subst hs'
      cases h : M.trans a 1 with
      | halt => rw [G0_round_halt h, G0_round_halt h]; rfl
      | step w dir p =>
        rw [G0_round h, G0_round h, if_pos hL, if_pos (by omega)]
        cases b with
        | true =>
          rw [if_pos rfl, if_pos rfl, show L + e + 1 - k = L + 1 - k + e by omega]
          rfl
        | false => rfl
    · cases h : M.trans s 0 with
      | halt => rw [G0_blank_halt hs h, G0_blank_halt hs h]; rfl
      | step w dir s' =>
        rcases sym_cases w with hw | hw
        · subst hw
          rw [G0_blank0 hs h, G0_blank0 hs h, show L + e + 1 = L + 1 + e by omega]
          rfl
        · subst hw
          rw [G0_blank1 hs h, G0_blank1 hs h]
          rfl
  rise := by
    rintro ⟨s, a⟩ L σ' L' hL hstep
    by_cases hs : s = q
    · have hs' : q = s := hs.symm
      subst hs'
      cases h : M.trans a 1 with
      | halt => rw [G0_round_halt h] at hstep; cases hstep
      | step w dir p =>
        rw [G0_round h, if_pos hL] at hstep
        cases b with
        | true =>
          rw [if_pos rfl] at hstep
          obtain ⟨_, rfl⟩ := Threshold.pair_inj hstep
          omega
        | false => cases hstep
    · cases h : M.trans s 0 with
      | halt => rw [G0_blank_halt hs h] at hstep; cases hstep
      | step w dir s' =>
        rcases sym_cases w with hw | hw
        · subst hw
          rw [G0_blank0 hs h] at hstep
          obtain ⟨_, rfl⟩ := Threshold.pair_inj hstep
          omega
        · subst hw
          rw [G0_blank1 hs h] at hstep
          cases hstep
  jump := by
    rintro ⟨s, a⟩ L σ' L' hL hstep
    by_cases hs : s = q
    · have hs' : q = s := hs.symm
      subst hs'
      cases h : M.trans a 1 with
      | halt => rw [G0_round_halt h] at hstep; cases hstep
      | step w dir p =>
        rw [G0_round h, if_neg (by omega)] at hstep
        obtain ⟨_, rfl⟩ := Threshold.pair_inj hstep
        have := tz_le M q (L + 1)
        omega
    · cases h : M.trans s 0 with
      | halt => rw [G0_blank_halt hs h] at hstep; cases hstep
      | step w dir s' =>
        rcases sym_cases w with hw | hw
        · subst hw
          rw [G0_blank0 hs h] at hstep
          obtain ⟨_, rfl⟩ := Threshold.pair_inj hstep
          omega
        · subst hw
          rw [G0_blank1 hs h] at hstep
          cases hstep

/-- The second component of the control is the state of the walk at the
    counter. -/
theorem cons_step {M : TM m 2} {q : Fin m} {x y : Threshold.Conf (Ctl m)}
    (hx : x.1.2 = u M q x.2) (h : G M q x = some y) : y.1.2 = u M q y.2 := by
  obtain ⟨⟨s, a⟩, d⟩ := x
  have ha : a = u M q d := hx
  by_cases hs : s = q
  · subst hs
    cases h1 : M.trans a 1 with
    | halt => rw [G_round_halt h1] at h; cases h
    | step w dir p =>
      rw [G_round h1] at h
      cases h
      rfl
  · cases h1 : M.trans s 0 with
    | halt => rw [G_blank_halt hs h1] at h; cases h
    | step w dir s' =>
      rcases sym_cases w with hw | hw
      · subst hw
        rw [G_blank0 hs h1] at h
        cases h
        show sig M a = u M q (d + 1)
        rw [ha]
        rfl
      · subst hw
        rw [G_blank1 hs h1] at h
        cases h
        rfl

theorem cons_run {M : TM m 2} {q : Fin m} {g : Threshold.Conf (Ctl m)}
    (hg : g.1.2 = u M q g.2) :
    ∀ t x, Threshold.run (G M q) t g = some x → x.1.2 = u M q x.2
  | 0, x, h => by
    have e : some g = some x := h
    cases e
    exact hg
  | t + 1, x, h => by
    obtain ⟨σ, L, hp⟩ := Threshold.run_some_before h t (by omega)
    rw [Threshold.run_succ_of hp] at h
    exact cons_step (cons_run hg t _ hp) h

/-- The controls as numbers below `m · m`. -/
def code (σ : Ctl m) : Nat :=
  σ.1.val * m + σ.2.val

theorem code_lt (σ : Ctl m) : code σ < m * m := by
  have h1 : (σ.1.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m σ.1.isLt
  have h2 := σ.2.isLt
  rw [Nat.succ_mul] at h1
  unfold code
  omega

theorem code_inj (σ σ' : Ctl m) (h : code σ = code σ') : σ = σ' := by
  obtain ⟨s, a⟩ := σ
  obtain ⟨s', a'⟩ := σ'
  obtain ⟨e1, e2⟩ := Threshold.digits a.isLt a'.isLt h
  have e3 : s = s' := Fin.ext e1
  have e4 : a = a' := Fin.ext e2
  rw [e3, e4]

/-- The number of steps within which the frontier system halts if it halts
    at all, started with the nearest `1` at distance `d`. -/
def steps (m d : Nat) : Nat :=
  m * m * (Threshold.cap (m * m) (2 * m) 1 (2 * m + 1) (d + (2 * m + 1)) + 1)

theorem steps_mono (m : Nat) {d d' : Nat} (h : d ≤ d') : steps m d ≤ steps m d' := by
  unfold steps Threshold.cap
  exact Nat.mul_le_mul_left _ (by omega)

/-- **The frontier system halts within `steps` or never.** -/
theorem system_halts (M : TM m 2) (q : Fin m) (hq : wr M q = 1) (s₀ : Fin m) (d₀ : Nat)
    (hhalt : ∃ T, Threshold.run (G M q) T ((s₀, u M q d₀), d₀) = none) :
    Threshold.run (G M q) (steps m d₀) ((s₀, u M q d₀), d₀) = none := by
  obtain ⟨k, bk, hk, hcase⟩ := dichotomy M q hq
  have hcons := cons_run (M := M) (q := q) (g := ((s₀, u M q d₀), d₀)) rfl
  -- the two systems agree but for resets, with `b` chosen by the case
  have key : ∀ b : Bool,
      (b = false → ∀ n, tz M q n ≤ 2 * m) →
      (b = true → ∀ d, 2 * m ≤ d → tz M q (d + 1) + k = d ∧ bk (u M q d) = u M q (d + 1 - k)) →
      ∀ t x, Threshold.run (G M q) t ((s₀, u M q d₀), d₀) = some x →
        Resets.Agree (G M q) (G0 M q b k bk) (2 * m + 1) x := by
    intro b hα hβ t x hx
    have hc := hcons t x hx
    obtain ⟨⟨s, a⟩, d⟩ := x
    have ha : a = u M q d := hc
    by_cases hs : s = q
    · have hs' : q = s := hs.symm
      subst hs'
      cases h : M.trans a 1 with
      | halt => exact Or.inl (by rw [G0_round_halt h, G_round_halt h])
      | step w dir p =>
        by_cases hd : 2 * m ≤ d
        · cases b with
          | true =>
            obtain ⟨h1, h2⟩ := hβ rfl d hd
            refine Or.inl ?_
            rw [G0_round h, G_round h, if_pos hd, if_pos rfl,
              show 1 + tz M q (d + 1) = d + 1 - k by omega, ha, h2]
          | false =>
            refine Or.inr ⟨by rw [G0_round h, if_pos hd]; rfl, fun y hy => ?_⟩
            rw [G_round h] at hy
            cases hy
            have := hα rfl (d + 1)
            show 1 + tz M q (d + 1) ≤ 2 * m + 1
            omega
        · exact Or.inl (by rw [G0_round h, G_round h, if_neg hd])
    · cases h : M.trans s 0 with
      | halt => exact Or.inl (by rw [G0_blank_halt hs h, G_blank_halt hs h])
      | step w dir s' =>
        rcases sym_cases w with hw | hw
        · subst hw
          exact Or.inl (by rw [G0_blank0 hs h, G_blank0 hs h])
        · subst hw
          refine Or.inr ⟨G0_blank1 hs h a d, fun y hy => ?_⟩
          rw [G_blank1 hs h] at hy
          cases hy
          show 1 ≤ 2 * m + 1
          omega
  unfold steps
  rcases hcase with hα | hβ
  · exact Resets.halts_within (tame M q false k bk hk) code_lt code_inj _ _
      (key false (fun _ => hα) (fun h => by cases h)) hhalt
  · exact Resets.halts_within (tame M q true k bk hk) code_lt code_inj _ _
      (key true (fun h => by cases h) (fun _ => hβ)) hhalt

/-! ## The shape -/

/-- The one instruction of `M` that moves left is `δ(q, 0) = (1, L, q)`. -/
structure Loop (M : TM m 2) (q : Fin m) : Prop where
  loop : M.trans q 0 = .step 1 .L q
  only : ∀ (s : Fin m) (a w : Fin 2) (p : Fin m), M.trans s a = .step w .L p → s = q ∧ a = 0

section Machine

variable {M : TM m 2} {q : Fin m}

theorem left_step (H : Loop M q) {c : PConf m 2} {w : Fin 2} {q' : Fin m}
    (hM : M.trans c.q (c.f c.p) = .step w .L q') :
    c.q = q ∧ c.f c.p = 0 ∧ w = 1 ∧ q' = q := by
  obtain ⟨h1, h2⟩ := H.only _ _ _ _ hM
  rw [h1, h2, H.loop] at hM
  injection hM with e1 _ e3
  exact ⟨h1, h2, e1.symm, e3.symm⟩

theorem at_eq {f : Int → Fin 2} {x y : Int} {v : Fin 2} (h : f y = v) (e : x = y) : f x = v := by
  rw [e]
  exact h

/-- A cell the head is not on keeps its symbol. -/
theorem next_at {c : PConf m 2} {x y : Int} {v : Fin 2} (h : c.f y = v) (e : x = y)
    (hne : y ≠ c.p) : (next M c).f x = v := by
  rw [e, next_f_of_ne M c hne]
  exact h

/-- The cell the head was on holds what was written. -/
theorem next_self {c : PConf m 2} {x : Int} {w : Fin 2} {d : Dir} {q' : Fin m}
    (hM : M.trans c.q (c.f c.p) = .step w d q') (e : x = c.p) : (next M c).f x = w := by
  rw [e]
  exact next_f_self_of_step hM

/-! ## Crossings and the frontier -/

theorem writesL_one (H : Loop M q) {w : Fin 2} (h : writesL M w = true) : w = 1 := by
  obtain ⟨s, _, h1⟩ := List.any_eq_true.1 h
  obtain ⟨a, _, h2⟩ := List.any_eq_true.1 h1
  cases hM : M.trans s a with
  | halt =>
    rw [hM] at h2
    exact absurd h2 Bool.false_ne_true
  | step w' d p =>
    rw [hM] at h2
    cases d with
    | R => exact absurd h2 Bool.false_ne_true
    | L =>
      have e : w' = w := of_decide_eq_true h2
      obtain ⟨e1, e2⟩ := H.only s a w' p hM
      rw [e1, e2, H.loop] at hM
      injection hM with e3 _ _
      rw [← e, ← e3]

/-- Cells right of the head and not beyond the rightmost visited hold `1`. -/
theorem ones (H : Loop M q) (c : PConf m 2) (t : Nat) (x : Int) (h1 : (iter M t c).p < x)
    (h2 : x ≤ hi M c t) : (iter M t c).f x = 1 :=
  writesL_one H (written M c t x h1 h2)

/-- `1` when the head is right of `β`, in `q`, on a `0`: a run left that will
    cross `β` unless it stops first. -/
def gam (q : Fin m) (β : Int) (c : PConf m 2) : Nat :=
  if β < c.p ∧ c.q = q ∧ c.f c.p = 0 then 1 else 0

theorem gam_le (q : Fin m) (β : Int) (c : PConf m 2) : gam q β c ≤ 1 := by
  unfold gam
  split <;> omega

/-- **The crossings of a boundary from right to left are at most the cells the
    head has reached right of where it started, and one.** -/
theorem pot (H : Loop M q) (c : PConf m 2) (β : Int) :
    ∀ t, (lcross M c β t : Int) + (gam q β (iter M t c) : Int) ≤ hi M c t - c.p + 1
  | 0 => by
    have h1 := gam_le q β c
    show ((0 : Nat) : Int) + (gam q β c : Int) ≤ c.p - c.p + 1
    omega
  | t + 1 => by
    have ih := pot H c β t
    have hs := hi_succ M c t
    have hp := p_le_hi M c t
    cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
    | halt =>
      have e : iter M (t + 1) c = iter M t c := next_of_halt hM
      have hl : lcross M c β (t + 1) = lcross M c β t :=
        lcross_succ_neg M c β t (by rw [e]; omega)
      rw [hl, e]
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    | step w d q' =>
      have hp' : (iter M (t + 1) c).p = (iter M t c).p + d.delta := next_p_of_step hM
      have hg' := gam_le q β (iter M (t + 1) c)
      cases d with
      | L =>
        obtain ⟨hq, hf, _, _⟩ := left_step H hM
        have hd : (iter M (t + 1) c).p = (iter M t c).p - 1 := hp'
        have hg : β < (iter M t c).p → gam q β (iter M t c) = 1 := fun h => if_pos ⟨h, hq, hf⟩
        have hg0 : ¬ β < (iter M (t + 1) c).p → gam q β (iter M (t + 1) c) = 0 :=
          fun h => if_neg (fun h' => h h'.1)
        have hhi : hi M c (t + 1) = hi M c t := by
          rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        by_cases hc : β < (iter M t c).p ∧ ¬ β < (iter M (t + 1) c).p
        · rw [lcross_succ_pos M c β t hc]
          have h3 := hg hc.1
          have h4 := hg0 hc.2
          omega
        · rw [lcross_succ_neg M c β t hc]
          by_cases hb : β < (iter M t c).p
          · have h3 := hg hb
            omega
          · have h4 := hg0 (by omega)
            omega
      | R =>
        have hd : (iter M (t + 1) c).p = (iter M t c).p + 1 := hp'
        rw [lcross_succ_neg M c β t (by omega)]
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hone : (iter M (t + 1) c).f (iter M (t + 1) c).p = 1 :=
            next_at (ones H c t _ (by omega) (by omega)) hd (by omega)
          have hg0 : gam q β (iter M (t + 1) c) = 0 :=
            if_neg (fun h' => by
              have h5 := h'.2.2
              rw [hone] at h5
              exact absurd h5 (by decide))
          omega
        · omega

theorem hi_le (M : TM m 2) (c : PConf m 2) (P : Int) :
    ∀ t, (∀ k, k ≤ t → (iter M k c).p ≤ P) → hi M c t ≤ P
  | 0, h => h 0 (Nat.le_refl 0)
  | t + 1, h => by
    have h1 := hi_le M c P t (fun k hk => h k (by omega))
    have h2 := h (t + 1) (Nat.le_refl _)
    rcases hi_succ M c t with ⟨e, _⟩ | ⟨e, e'⟩ <;> omega

/-! ## Lost -/

/-- In `q` with zeros from the head all the way left: the machine runs left
    for ever. -/
def Lost (q : Fin m) (c : PConf m 2) : Prop :=
  c.q = q ∧ ∀ y, y ≤ c.p → c.f y = 0

theorem lost_trans (H : Loop M q) {c : PConf m 2} (h : Lost q c) :
    M.trans c.q (c.f c.p) = .step 1 .L q := by
  rw [h.1, h.2 c.p (Int.le_refl _)]
  exact H.loop

theorem lost_next (H : Loop M q) {c : PConf m 2} (h : Lost q c) : Lost q (next M c) := by
  have hM := lost_trans H h
  have hp : (next M c).p = c.p - 1 := next_p_of_step hM
  exact ⟨next_q_of_step hM, fun y hy => next_at (h.2 y (by omega)) rfl (by omega)⟩

theorem lost_iter (H : Loop M q) {c : PConf m 2} (h : Lost q c) : ∀ t, Lost q (iter M t c)
  | 0 => h
  | t + 1 => lost_next H (lost_iter H h t)

theorem not_lost (H : Loop M q) {c : PConf m 2} {T : Nat} (hT : HaltsAt M c T) (t : Nat)
    (ht : t ≤ T) : ¬ Lost q (iter M t c) := by
  intro h
  have h1 := lost_iter H h (T - t)
  rw [← iter_add, Nat.sub_add_cancel ht] at h1
  have h2 : M.trans (iter M T c).q ((iter M T c).f (iter M T c).p) = .halt := hT.halt
  rw [lost_trans H h1] at h2
  cases h2

/-- The head is right of `e`, and every cell up to `e` holds `0`. -/
def Safe (e : Int) (c : PConf m 2) : Prop :=
  e < c.p ∧ ∀ y, y ≤ e → c.f y = 0

theorem safe_next (H : Loop M q) {e : Int} {c : PConf m 2} (h : Safe e c) :
    Safe e (next M c) ∨ Lost q (next M c) := by
  obtain ⟨hp, hz⟩ := h
  cases hM : M.trans c.q (c.f c.p) with
  | halt =>
    rw [next_of_halt hM]
    exact Or.inl ⟨hp, hz⟩
  | step w d q' =>
    have hp' : (next M c).p = c.p + d.delta := next_p_of_step hM
    have hf : ∀ y, y ≤ e → (next M c).f y = 0 :=
      fun y hy => next_at (hz y hy) rfl (by omega)
    cases d with
    | R =>
      have hd : (next M c).p = c.p + 1 := hp'
      exact Or.inl ⟨by omega, hf⟩
    | L =>
      have hd : (next M c).p = c.p - 1 := hp'
      obtain ⟨_, _, _, hq'⟩ := left_step H hM
      by_cases he : e < c.p - 1
      · exact Or.inl ⟨by omega, hf⟩
      · exact Or.inr ⟨(next_q_of_step hM).trans hq', fun y hy => hf y (by omega)⟩

/-- A run that halts stays right of a cell with nothing but zeros from it
    leftwards. -/
theorem safe_iter (H : Loop M q) {e : Int} {c : PConf m 2} {T : Nat} (hT : HaltsAt M c T)
    (h : Safe e c) : ∀ t, t ≤ T → Safe e (iter M t c)
  | 0, _ => h
  | t + 1, ht => by
    rcases safe_next H (safe_iter H hT h t (by omega)) with h1 | h1
    · exact h1
    · exact absurd h1 (not_lost H hT (t + 1) ht)

/-! ## The machine follows the frontier system -/

/-- Where the machine is between two steps of the system, the frontier being
    the cell `F`, the system in `(s, d)`: on the frontier with no `1` on the
    tape; on the frontier with the nearest `1` at distance `d`; on the run
    left of a round, `j` cells down; or on the walk of a round, `i` cells
    up. -/
inductive Mode (M : TM m 2) (q : Fin m) (F : Int) (s : Fin m) (d : Nat) (c : PConf m 2) : Prop
  | blank (hp : c.p = F) (hq : c.q = s) (hz : ∀ y, c.f y = 0)
  | front (hp : c.p = F) (hq : c.q = s) (hd : 1 ≤ d) (hw : c.f (F - d) = 1)
      (hz : ∀ y, F - d < y → c.f y = 0)
  | left (hs : s = q) (j : Nat) (hj : 1 ≤ j) (hjd : j ≤ d) (hp : c.p = F - j) (hq : c.q = q)
      (hw : c.f (F - d) = 1) (hz : ∀ y, F - d < y → y ≤ c.p → c.f y = 0)
      (ho : ∀ y, c.p < y → y ≤ F → c.f y = 1) (hr : ∀ y, F < y → c.f y = 0)
  | walk (hs : s = q) (i : Nat) (hi1 : 1 ≤ i) (hid : i ≤ d) (hp : c.p = F - d + i)
      (hq : c.q = u M q i) (ho : ∀ y, c.p ≤ y → y ≤ F → c.f y = 1)
      (hw : c.f (c.p - 1 - tz M q i) = 1)
      (hz : ∀ y, c.p - 1 - tz M q i < y → y < c.p → c.f y = 0) (hr : ∀ y, F < y → c.f y = 0)

/-- The machine is where the system started from `g` says, the first new
    cell being `Y`. -/
def Inv (M : TM m 2) (q : Fin m) (Y : Int) (g : Threshold.Conf (Ctl m)) (c : PConf m 2) : Prop :=
  ∃ (n : Nat) (s a : Fin m) (d : Nat),
    Threshold.run (G M q) n g = some ((s, a), d) ∧ Mode M q (Y + n) s d c

/-- A step on a new cell in a state other than `q`. -/
theorem blank_step (H : Loop M q) {Y : Int} {g : Threshold.Conf (Ctl m)} {c : PConf m 2}
    {n : Nat} {s a : Fin m} {d : Nat} (hrun : Threshold.run (G M q) n g = some ((s, a), d))
    (hs : s ≠ q) (hqs : c.q = s) (hf : c.f c.p = 0)
    (hnew : ∀ (s' : Fin m), M.trans c.q (c.f c.p) = .step 0 .R s' →
      Mode M q (Y + (n + 1 : Nat)) s' (d + 1) (next M c))
    (hone : ∀ (s' : Fin m), M.trans c.q (c.f c.p) = .step 1 .R s' →
      Mode M q (Y + (n + 1 : Nat)) s' 1 (next M c))
    (hsame : Mode M q (Y + n) s d c) : Inv M q Y g (next M c) := by
  cases hM : M.trans s 0 with
  | halt =>
    have hM' : M.trans c.q (c.f c.p) = .halt := by rw [hqs, hf]; exact hM
    rw [next_of_halt hM']
    exact ⟨n, s, a, d, hrun, hsame⟩
  | step w dir s' =>
    have hdir : dir = .R := by
      cases dir with
      | R => rfl
      | L => exact absurd (H.only s 0 w s' hM).1 hs
    subst hdir
    have hM' : M.trans c.q (c.f c.p) = .step w .R s' := by rw [hqs, hf]; exact hM
    rcases sym_cases w with hw | hw
    · subst hw
      exact ⟨n + 1, s', sig M a, d + 1, by rw [Threshold.run_succ_of hrun]; exact G_blank0 hs hM a d,
        hnew s' hM'⟩
    · subst hw
      exact ⟨n + 1, s', u M q 1, 1, by rw [Threshold.run_succ_of hrun]; exact G_blank1 hs hM a d,
        hone s' hM'⟩

/-- **One step of the machine.** -/
theorem inv_next (H : Loop M q) (hq1 : wr M q = 1) {Y : Int} {g : Threshold.Conf (Ctl m)}
    (hg : g.1.2 = u M q g.2) {c : PConf m 2} (h : Inv M q Y g c) (hl : ¬ Lost q c) :
    Inv M q Y g (next M c) := by
  obtain ⟨n, s, a, d, hrun, hmode⟩ := h
  have ha : a = u M q d := cons_run hg n _ hrun
  cases hmode with
  | blank hp hqs hz =>
    by_cases hs : s = q
    · exact absurd ⟨hqs.trans hs, fun y _ => hz y⟩ hl
    · refine blank_step H hrun hs hqs (hz _) (fun s' hM => ?_) (fun s' hM => ?_)
        (.blank hp hqs hz)
      · have hp' : (next M c).p = c.p + 1 := next_p_of_step hM
        refine .blank (by omega) (next_q_of_step hM) (fun y => ?_)
        by_cases hy : y = c.p
        · exact next_self hM hy
        · exact next_at (hz y) rfl hy
      · have hp' : (next M c).p = c.p + 1 := next_p_of_step hM
        exact .front (by omega) (next_q_of_step hM) (Nat.le_refl 1) (next_self hM (by omega))
          (fun y hy => next_at (hz y) rfl (by omega))
  | front hp hqs hd hw hz =>
    have hf : c.f c.p = 0 := hz _ (by omega)
    by_cases hs : s = q
    · have hM : M.trans c.q (c.f c.p) = .step 1 .L q := by rw [hqs, hs, hf]; exact H.loop
      have hp' : (next M c).p = c.p - 1 := next_p_of_step hM
      exact ⟨n, s, a, d, hrun, .left hs 1 (Nat.le_refl 1) hd (by omega) (next_q_of_step hM)
        (next_at hw rfl (by omega)) (fun y h1 h2 => next_at (hz y h1) rfl (by omega))
        (fun y h1 h2 => next_self hM (by omega))
        (fun y h1 => next_at (hz y (by omega)) rfl (by omega))⟩
    · refine blank_step H hrun hs hqs hf (fun s' hM => ?_) (fun s' hM => ?_)
        (.front hp hqs hd hw hz)
      · have hp' : (next M c).p = c.p + 1 := next_p_of_step hM
        refine .front (by omega) (next_q_of_step hM) (by omega)
          (next_at hw (by omega) (by omega)) (fun y hy => ?_)
        by_cases hy' : y = c.p
        · exact next_self hM hy'
        · exact next_at (hz y (by omega)) rfl hy'
      · have hp' : (next M c).p = c.p + 1 := next_p_of_step hM
        exact .front (by omega) (next_q_of_step hM) (Nat.le_refl 1) (next_self hM (by omega))
          (fun y hy => next_at (hz y (by omega)) rfl (by omega))
  | left hs j hj hjd hp hqq hw hz ho hr =>
    by_cases hjd' : j < d
    · have hf : c.f c.p = 0 := hz _ (by omega) (Int.le_refl _)
      have hM : M.trans c.q (c.f c.p) = .step 1 .L q := by rw [hqq, hf]; exact H.loop
      have hp' : (next M c).p = c.p - 1 := next_p_of_step hM
      refine ⟨n, s, a, d, hrun, .left hs (j + 1) (by omega) (by omega) (by omega)
        (next_q_of_step hM) (next_at hw rfl (by omega))
        (fun y h1 h2 => next_at (hz y h1 (by omega)) rfl (by omega)) (fun y h1 h2 => ?_)
        (fun y h1 => next_at (hr y h1) rfl (by omega))⟩
      by_cases hy : y = c.p
      · exact next_self hM hy
      · exact next_at (ho y (by omega) h2) rfl hy
    · have hf : c.f c.p = 1 := at_eq hw (by omega)
      cases hM : M.trans q 1 with
      | halt =>
        have hM' : M.trans c.q (c.f c.p) = .halt := by rw [hqq, hf]; exact hM
        rw [next_of_halt hM']
        exact ⟨n, s, a, d, hrun, .left hs j hj hjd hp hqq hw hz ho hr⟩
      | step w dir p' =>
        have hdir : dir = .R := by
          cases dir with
          | R => rfl
          | L => exact absurd (H.only q 1 w p' hM).2 (by decide)
        subst hdir
        have hw1 : wr M q = w := wr_of hM
        rw [hq1] at hw1
        subst hw1
        have hM' : M.trans c.q (c.f c.p) = .step 1 .R p' := by rw [hqq, hf]; exact hM
        have hp' : (next M c).p = c.p + 1 := next_p_of_step hM'
        have hu1 : u M q 1 = p' := sig_of hM
        have htz : tz M q 1 = 0 := if_pos hq1
        refine ⟨n, s, a, d, hrun, .walk hs 1 (Nat.le_refl 1) (by omega) (by omega)
          ((next_q_of_step hM').trans hu1.symm)
          (fun y h1 h2 => next_at (ho y (by omega) h2) rfl (by omega)) ?_ (fun y h1 h2 => ?_)
          (fun y h1 => next_at (hr y h1) rfl (by omega))⟩
        · rw [htz]
          exact next_self hM' (by omega)
        · rw [htz] at h1
          omega
  | walk hs i hi1 hid hp hqu ho hw hz hr =>
    have hf : c.f c.p = 1 := ho _ (Int.le_refl _) (by omega)
    cases hM : M.trans (u M q i) 1 with
    | halt =>
      have hM' : M.trans c.q (c.f c.p) = .halt := by rw [hqu, hf]; exact hM
      rw [next_of_halt hM']
      exact ⟨n, s, a, d, hrun, .walk hs i hi1 hid hp hqu ho hw hz hr⟩
    | step w dir p' =>
      have hdir : dir = .R := by
        cases dir with
        | R => rfl
        | L => exact absurd (H.only _ 1 w p' hM).2 (by decide)
      subst hdir
      have hM' : M.trans c.q (c.f c.p) = .step w .R p' := by rw [hqu, hf]; exact hM
      have hp' : (next M c).p = c.p + 1 := next_p_of_step hM'
      have hq' : (next M c).q = u M q (i + 1) := (next_q_of_step hM').trans (sig_of hM).symm
      have htz : tz M q (i + 1) = if w = 1 then 0 else tz M q i + 1 := by
        rw [← wr_of hM]
        rfl
      have hw' : (next M c).f ((next M c).p - 1 - (tz M q (i + 1) : Nat)) = 1 := by
        rcases sym_cases w with h0 | h1
        · rw [htz, if_neg (by rw [h0]; decide)]
          exact next_at hw (by omega) (by omega)
        · rw [htz, if_pos h1]
          exact (next_self hM' (by omega)).trans h1
      have hz' : ∀ y, (next M c).p - 1 - (tz M q (i + 1) : Nat) < y → y < (next M c).p →
          (next M c).f y = 0 := by
        intro y h1 h2
        rcases sym_cases w with h0 | h1'
        · rw [htz, if_neg (by rw [h0]; decide)] at h1
          by_cases hy : y = c.p
          · exact (next_self hM' hy).trans h0
          · exact next_at (hz y (by omega) (by omega)) rfl hy
        · rw [htz, if_pos h1'] at h1
          omega
      by_cases hid' : i < d
      · exact ⟨n, s, a, d, hrun, .walk hs (i + 1) (by omega) (by omega) (by omega) hq'
          (fun y h1 h2 => next_at (ho y (by omega) h2) rfl (by omega)) hw' hz'
          (fun y h1 => next_at (hr y h1) rfl (by omega))⟩
      · have hid'' : d = i := by omega
        subst hid''
        have hMa : M.trans a 1 = .step w .R p' := by rw [ha]; exact hM
        have hrun' : Threshold.run (G M q) n g = some ((q, a), d) := by
          rw [hs] at hrun
          exact hrun
        refine ⟨n + 1, sig M a, u M q (1 + tz M q (d + 1)), 1 + tz M q (d + 1), ?_, ?_⟩
        · rw [Threshold.run_succ_of hrun']
          exact G_round hMa d
        · refine .front (by omega) ?_ (by omega) (at_eq hw' (by omega)) (fun y hy => ?_)
          · rw [ha]
            exact hq'
          · by_cases hy' : y < (next M c).p
            · exact hz' y (by omega) hy'
            · exact next_at (hr y (by omega)) rfl (by omega)

/-- **When the machine halts the system does.** -/
theorem inv_halt (H : Loop M q) {Y : Int} {g : Threshold.Conf (Ctl m)} (hg : g.1.2 = u M q g.2)
    {c : PConf m 2} (h : Inv M q Y g c) (hh : halting M c) :
    ∃ n, Threshold.run (G M q) n g = none := by
  obtain ⟨n, s, a, d, hrun, hmode⟩ := h
  have ha : a = u M q d := cons_run hg n _ hrun
  have hh' : M.trans c.q (c.f c.p) = .halt := hh
  refine ⟨n + 1, ?_⟩
  rw [Threshold.run_succ_of hrun]
  have hblank : c.q = s → c.f c.p = 0 → G M q ((s, a), d) = none := by
    intro hqs hf
    rw [hqs, hf] at hh'
    have hs : s ≠ q := fun e => by
      rw [e, H.loop] at hh'
      cases hh'
    exact G_blank_halt hs hh' a d
  cases hmode with
  | blank hp hqs hz => exact hblank hqs (hz _)
  | front hp hqs hd hw hz => exact hblank hqs (hz _ (by omega))
  | left hs j hj hjd hp hqq hw hz ho hr =>
    rw [hs]
    by_cases hjd' : j < d
    · rw [hqq, hz c.p (by omega) (Int.le_refl _), H.loop] at hh'
      cases hh'
    · have hf : c.f c.p = 1 := at_eq hw (by omega)
      rw [hqq, hf] at hh'
      have e := u_halt (M := M) (q := q) (i := 0) hh' d
      rw [Nat.zero_add] at e
      exact G_round_halt (by rw [ha, e]; exact hh') d
  | walk hs i hi1 hid hp hqu ho hw hz hr =>
    rw [hs]
    rw [hqu, ho c.p (Int.le_refl _) (by omega)] at hh'
    have e := u_halt hh' (d - i)
    rw [show i + (d - i) = d by omega] at e
    exact G_round_halt (by rw [ha, e]; exact hh') d

/-! ## The bound -/

/-- Cells the head has stayed left of hold what they held. -/
theorem right_untouched (M : TM m 2) (c : PConf m 2) (E : Int) :
    ∀ t, (∀ k, k < t → (iter M k c).p ≤ E) → ∀ y, E < y → (iter M t c).f y = c.f y
  | 0, _, _, _ => rfl
  | t + 1, h, y, hy => by
    have h1 := h t (by omega)
    exact next_at (right_untouched M c E t (fun k hk => h k (by omega)) y hy) rfl (by omega)

/-- **How far right the head of a halting run gets**, from cell `0` on a tape
    that is blank beyond `E` cells to the right and `Lf` to the left. -/
theorem reach (H : Loop M q) (hq1 : wr M q = 1) {c : PConf m 2} {E Lf : Nat} (hp0 : c.p = 0)
    (hE : ∀ y, (E : Int) < y → c.f y = 0) (hL : ∀ y, y ≤ -(Lf : Int) - 1 → c.f y = 0) {T : Nat}
    (hT : HaltsAt M c T) :
    ∀ k, k ≤ T → (iter M k c).p ≤ (E : Int) + 1 + (steps m (Lf + E + 1) : Nat) := by
  intro k hk
  refine cases_dec (∃ j, (E : Int) < (iter M j c).p) (fun hex => ?_) (fun hex => by
    have h1 : ¬ (E : Int) < (iter M k c).p := fun h => hex ⟨k, h⟩
    omega)
  obtain ⟨t₀, ht₀, hmin⟩ := exists_first hex
  clear hex
  have hbefore : ∀ j, j < t₀ → (iter M j c).p ≤ E := fun j hj => by
    have := hmin j hj
    omega
  by_cases hk0 : k < t₀
  · have := hbefore k hk0
    omega
  -- the head is on the first new cell at `t₀`, with blanks from there on
  have hpos : (iter M t₀ c).p = E + 1 := by
    cases t₀ with
    | zero =>
      have e : (iter M 0 c).p = c.p := rfl
      omega
    | succ t' =>
      have h1 := hbefore t' (by omega)
      have h2 := next_p M (iter M t' c)
      have e : iter M (t' + 1) c = next M (iter M t' c) := rfl
      rw [e] at ht₀ ⊢
      omega
  have hzr : ∀ y, (E : Int) < y → (iter M t₀ c).f y = 0 := fun y hy => by
    rw [right_untouched M c E t₀ hbefore y hy]
    exact hE y hy
  have hsafe : Safe (-(Lf : Int) - 1) (iter M t₀ c) :=
    safe_iter H hT ⟨by omega, hL⟩ t₀ (by omega)
  -- the system's start: a blank tape, or a first `1` at or left of `E`; the
  -- goal is decidable, so the case split on the whole tape needs no
  -- excluded middle
  suffices hstart : ∀ d₀, d₀ ≤ Lf + E + 1 →
      Inv M q ((E : Int) + 1) (((iter M t₀ c).q, u M q d₀), d₀) (iter M t₀ c) →
      (iter M k c).p ≤ (E : Int) + 1 + (steps m (Lf + E + 1) : Nat) by
    refine cases_dec (∀ y, (iter M t₀ c).f y = 0)
      (fun hall => hstart 1 (by omega) ⟨0, _, _, _, rfl, .blank (by omega) rfl hall⟩)
      (fun hall => Decidable.byContradiction fun hng => hall fun y => ?_)
    by_cases hy : (E : Int) < y
    · exact hzr y hy
    rcases sym_cases ((iter M t₀ c).f y) with h0 | h1
    · exact h0
    refine absurd ?_ hng
    obtain ⟨j, hj1, hjmin⟩ := exists_first
      (P := fun j : Nat => (iter M t₀ c).f ((E : Int) - j) = 1)
      ⟨((E : Int) - y).toNat, at_eq h1 (by omega)⟩
    refine hstart (j + 1) ?_ ⟨0, _, _, _, rfl,
      .front (by omega) rfl (by omega) (at_eq hj1 (by omega)) (fun y hy => ?_)⟩
    · apply Nat.le_of_not_lt
      intro hlt
      have h1 := hsafe.2 ((E : Int) - j) (by omega)
      rw [h1] at hj1
      exact absurd hj1 (by decide)
    · by_cases hy' : (E : Int) < y
      · exact hzr y hy'
      · rcases sym_cases ((iter M t₀ c).f y) with h0 | h1
        · exact h0
        · exact absurd (at_eq h1 (by omega)) (hjmin ((E : Int) - y).toNat (by omega))
  intro d₀ hd₀ hinv₀
  have hinv : ∀ i, t₀ + i ≤ T →
      Inv M q ((E : Int) + 1) (((iter M t₀ c).q, u M q d₀), d₀) (iter M (t₀ + i) c) := by
    intro i
    induction i with
    | zero => intro _; exact hinv₀
    | succ i ih =>
      intro hi
      exact inv_next H hq1 rfl (ih (by omega)) (not_lost H hT (t₀ + i) (by omega))
  have hinvT : Inv M q ((E : Int) + 1) (((iter M t₀ c).q, u M q d₀), d₀) (iter M T c) := by
    have h1 := hinv (T - t₀) (by omega)
    rw [show t₀ + (T - t₀) = T by omega] at h1
    exact h1
  have hnone := system_halts M q hq1 (iter M t₀ c).q d₀ (inv_halt H rfl hinvT hT.halt)
  obtain ⟨n, s, a, d, hrun, hmode⟩ := hinv (k - t₀) (by omega)
  rw [show t₀ + (k - t₀) = k by omega] at hmode
  have hn : n < steps m d₀ := by
    apply Nat.lt_of_not_le
    intro hle
    rw [Threshold.run_none_mono hnone n hle] at hrun
    cases hrun
  have hmono := steps_mono m hd₀
  have hpF : (iter M k c).p ≤ (E : Int) + 1 + n := by
    cases hmode with
    | blank hp _ _ => omega
    | front hp _ _ _ _ => omega
    | left _ j _ _ hp _ _ _ _ _ => omega
    | walk _ i _ hid hp _ _ _ _ _ => omega
  omega

end Machine

/-- The bound on crossings for the tape `t`. -/
def bound (m : Nat) (t : Tape 2) : Nat :=
  2 * (t.right.length + steps m (t.left.length + t.right.length + 1) + 2) + 1

/-- **A machine whose one instruction moving left is the loop
    `δ(q, 0) = (1, L, q)`, with `δ(q, 1)` halting or writing `1`, crosses
    every boundary a bounded number of times before it halts.** -/
theorem boundedOn {M : TM m 2} {q : Fin m} (H : Loop M q) (hq1 : wr M q = 1) :
    BoundedOn M (bound m) := by
  intro s t T hT β
  have hp0 : (PConf.ofTape s 0 t).p = 0 := rfl
  have h1 := cross_length_le M (PConf.ofTape s 0 t) β T
  have h2 := pot H (PConf.ofTape s 0 t) β T
  have h3 := hi_le M (PConf.ofTape s 0 t) _ T
    (reach H hq1 (E := t.right.length) (Lf := t.left.length) hp0 (fun y hy => t.cell_right 0 y (by omega))
      (fun y hy => t.cell_left 0 y (by omega)) hT)
  unfold bound
  by_cases h4 : β < (iter M T (PConf.ofTape s 0 t)).p
  · rw [if_pos h4] at h1
    omega
  · rw [if_neg h4] at h1
    omega

end TurnLoop

end Utmost
