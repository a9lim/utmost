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

**The frontier system** (`G`, `Mode`, `mode_next`). Take the head on a new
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

**A counter with resets** (`dichotomy`, `G0`, `tame`, `agree`). The sequence
`u` is periodic after at most `m` terms. If a symbol written in the periodic
part is `1`, then `tz ≤ 2m` always and every round lands at a distance of at
most `2m + 1`. If none is, let `k` be the place of the last `1`: from
`d = 2m` on, a round lands at `d + 1 − k`, and the state to carry there is
what a fixed number of further steps of the walk make of `a`. So from `2m`
on a step halts, or adds a fixed number, at most `1`, to `d` without reading
it, or lands at `2m + 1` at most. The last is a *reset*.

**The bound** (`Resets.halts_within`, `system_halts`). `Utmost/Threshold.lean`
bounds the counter of a halting run of a system with no resets. A system
with resets is such a system after its last reset, started at the reset's
landing place, so its counter is bounded as well, and a halting run repeats
no configuration.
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
  -- the stretch since the last reset
  have hP : ∃ r, r ≤ t ∧ ∀ i, r ≤ i → i < t → ∀ x,
      Threshold.run step i (σ₀, L₀) = some x → step₀ x = step x :=
    ⟨t, Nat.le_refl t, fun i h1 h2 => by omega⟩
  obtain ⟨r, ⟨hrt, hclean⟩, hmin⟩ := exists_first hP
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
    obtain ⟨T, hT'⟩ := hhalt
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

theorem last_one (P : Nat → Prop) (h0 : P 0) :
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
  by_cases hone : ∃ r, i ≤ r ∧ r < i + (l + 1) ∧ wr M (u M q r) = 1
  · refine ⟨0, id, by omega, Or.inl ?_⟩
    obtain ⟨r0, h1, h2, h3⟩ := hone
    have hP : ∀ k, ∃ r, i + k ≤ r ∧ r < i + k + (l + 1) ∧ wr M (u M q r) = 1 := by
      intro k
      induction k with
      | zero => exact ⟨r0, by omega, by omega, h3⟩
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
        | zero => intro r h1 h2 h3; exact hone ⟨r, by omega, by omega, h3⟩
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

end TurnLoop

end Utmost
