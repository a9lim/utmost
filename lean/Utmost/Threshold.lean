import Utmost.Position
import Utmost.Pigeonhole

/-!
# A finite control with a counter it tests only below a threshold

The decision behind Lemma S2 of section 23.3 of
`decidability/targets/4x2-structure.md`, without the machine. A system has a
control state and a counter. The control states a run goes through are told
apart by a number below `N` (`Coded`); nothing else is asked of their type, so
that a control state can be a structure and need not be listed. From the
threshold `H` on, a step does
not look at the counter: the same step from a counter `e` larger gives the
same control state and a counter `e` larger, and halts if the other does
(`Tame.shift`). Such a step raises the counter by at most `D` (`Tame.rise`).
Below the threshold a step may do anything, and leaves a counter of at most
`J` (`Tame.jump`).

**The theorem** (`halts_within`). A run of such a system that halts does so
within `N · (L₀ + J + H + N · D + 1)` steps, `L₀` the counter at the start.
So halting is decided by running that long.

**The argument.** The note stops a simulation at the first of three events
and argues by a limit that one of them comes. A decider in Lean needs the
bound, and the bound needs one more step than the note has.

- `no_halt_of_repeat`: a run that is in one configuration twice does not
  halt.
- `no_halt_of_rise` (event (c) of the note): if a run is in one control state
  at two times, with a counter at the second no smaller than at the first,
  and at or above the threshold at every time between, it does not halt. The
  steps between do not look at the counter, so they are taken again from the
  second time, with every counter raised by the difference, and again.
- `stretch_le` (the step added): in a run that halts, along a stretch of
  times at or above the threshold the counter never exceeds its value at the
  start of the stretch by more than `N · D`. Among the first `N + 1` times of
  the stretch two have the same control state, and by the lemma before the
  counter at the second is smaller, by some `δ > 0`. The steps do not look at
  the counter, so from then on every configuration of the stretch is the one
  a period earlier with the counter `δ` smaller.
- `counter_le`: so the counter of a halting run is at most
  `L₀ + J + H + N · D` at every time, since a stretch starts at time `0` or
  just after a step from below the threshold. The configurations of a
  halting run are distinct, and there are at most `N` times that many.

**What it is for.** In the note the control is everything but the open
margin together with the block that margin holds, and the counter is the
length of the block's periodic part; the moments are the entries into the
margin. That the moments of a machine with a table are such a system is
Lemma S1, in `Utmost/Sweeper.lean`.
-/

namespace Utmost

namespace Threshold

variable {S : Type}

/-- A control state and the counter. -/
abbrev Conf (S : Type) := S × Nat

/-- `k` steps of a system; `none` once it has halted. -/
def run (step : Conf S → Option (Conf S)) : Nat → Conf S → Option (Conf S)
  | 0, c => some c
  | k + 1, c => (run step k c).bind step

/-- From `H` on a step does not look at the counter and raises it by at most
    `D`; below `H` it leaves a counter of at most `J`. -/
structure Tame (step : Conf S → Option (Conf S)) (H D J : Nat) : Prop where
  shift : ∀ (σ : S) (L e : Nat), H ≤ L →
    step (σ, L + e) = (step (σ, L)).map fun x => (x.1, x.2 + e)
  rise : ∀ (σ : S) (L : Nat) (σ' : S) (L' : Nat), H ≤ L →
    step (σ, L) = some (σ', L') → L' ≤ L + D
  jump : ∀ (σ : S) (L : Nat) (σ' : S) (L' : Nat), L < H →
    step (σ, L) = some (σ', L') → L' ≤ J

/-- The control states of the run from `c` are told apart by `code`, a number
    below `N`. -/
structure Coded (step : Conf S → Option (Conf S)) (c : Conf S) (N : Nat) (code : S → Nat) :
    Prop where
  lt : ∀ (t : Nat) (σ : S) (L : Nat), run step t c = some (σ, L) → code σ < N
  inj : ∀ (t t' : Nat) (σ σ' : S) (L L' : Nat), run step t c = some (σ, L) →
    run step t' c = some (σ', L') → code σ = code σ' → σ = σ'

variable {step : Conf S → Option (Conf S)}

/-! ## Runs -/

theorem run_succ_of {c x : Conf S} {t : Nat} (h : run step t c = some x) :
    run step (t + 1) c = step x := by
  show (run step t c).bind step = step x
  rw [h]
  rfl

theorem run_none_succ {c : Conf S} {t : Nat} (h : run step t c = none) :
    run step (t + 1) c = none := by
  show (run step t c).bind step = none
  rw [h]
  rfl

theorem run_none_mono {c : Conf S} {a : Nat} (h : run step a c = none) :
    ∀ b, a ≤ b → run step b c = none
  | 0, hab => by
    have e : a = 0 := by omega
    subst e
    exact h
  | b + 1, hab => by
    by_cases e : a = b + 1
    · subst e
      exact h
    · exact run_none_succ (run_none_mono h b (by omega))

theorem run_some_before {c y : Conf S} {t : Nat} (h : run step t c = some y) (s : Nat)
    (hs : s ≤ t) : ∃ σ L, run step s c = some (σ, L) := by
  cases hx : run step s c with
  | none =>
    rw [run_none_mono hx t hs] at h
    cases h
  | some x => exact ⟨x.1, x.2, rfl⟩

theorem run_add (step : Conf S → Option (Conf S)) (a : Nat) (c : Conf S) :
    ∀ b, run step (a + b) c = (run step a c).bind (run step b)
  | 0 => by
    show run step a c = (run step a c).bind (run step 0)
    cases run step a c <;> rfl
  | b + 1 => by
    show (run step (a + b) c).bind step = (run step a c).bind (run step (b + 1))
    rw [run_add step a c b]
    cases run step a c <;> rfl

/-- A run that is in one configuration twice does not halt. -/
theorem no_halt_of_repeat {c x : Conf S} {i j : Nat} (hij : i < j)
    (hi : run step i c = some x) (hj : run step j c = some x) : ∀ k, run step k c ≠ none := by
  have hp : run step (j - i) x = some x := by
    have h := run_add step i c (j - i)
    rw [show i + (j - i) = j by omega, hj, hi] at h
    exact h.symm
  have hall : ∀ a, run step (i + a * (j - i)) c = some x := by
    intro a
    induction a with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact hi
    | succ a ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, run_add, ih]
      exact hp
  intro k hk
  have h1 : k ≤ k * (j - i) := Nat.le_mul_of_pos_right k (by omega)
  have h2 := run_none_mono hk (i + k * (j - i)) (by omega)
  rw [hall k] at h2
  cases h2

/-! ## At or above the threshold -/

/-- At time `t` the run is still going and its counter is at least `H`. -/
def High (step : Conf S → Option (Conf S)) (H : Nat) (c : Conf S) (t : Nat) : Prop :=
  ∃ σ L, run step t c = some (σ, L) ∧ H ≤ L

theorem pair_inj {σ σ' : S} {L L' : Nat} (h : some (σ, L) = some (σ', L')) :
    σ = σ' ∧ L = L' := by
  cases h
  exact ⟨rfl, rfl⟩

/-- **A control state that comes back with a counter no smaller,** above the
    threshold all the while: the run does not halt. -/
theorem no_halt_of_rise {H D J : Nat} (hT : Tame step H D J) {c : Conf S} {i j : Nat}
    {σ : S} {L e : Nat} (hij : i < j) (hi : run step i c = some (σ, L))
    (hj : run step j c = some (σ, L + e)) (hh : ∀ t, i ≤ t → t ≤ j → High step H c t) :
    ∀ k, run step k c ≠ none := by
  have key : ∀ k, ∃ σ' L', run step (i + k) c = some (σ', L') ∧ H ≤ L' ∧
      run step (j + k) c = some (σ', L' + e) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      cases k with
      | zero =>
        obtain ⟨σ1, L1, h1, hH⟩ := hh i (Nat.le_refl i) (by omega)
        rw [hi] at h1
        obtain ⟨rfl, rfl⟩ := pair_inj h1
        exact ⟨σ, L, hi, hH, hj⟩
      | succ k =>
        obtain ⟨σ', L', hx, hH, hxe⟩ := ih k (Nat.lt_succ_self k)
        have hnext : ∃ σ2 L2, run step (i + k + 1) c = some (σ2, L2) ∧ H ≤ L2 := by
          by_cases hk : i + k + 1 ≤ j
          · exact hh (i + k + 1) (by omega) hk
          · obtain ⟨σ3, L3, _, h3H, h3e⟩ := ih (i + k + 1 - j) (by omega)
            refine ⟨σ3, L3 + e, ?_, by omega⟩
            rw [show i + k + 1 = j + (i + k + 1 - j) by omega]
            exact h3e
        obtain ⟨σ2, L2, h2, h2H⟩ := hnext
        have hs : step (σ', L') = some (σ2, L2) := by
          rw [← run_succ_of hx]
          exact h2
        refine ⟨σ2, L2, h2, h2H, ?_⟩
        show run step (j + k + 1) c = some (σ2, L2 + e)
        rw [run_succ_of hxe, hT.shift σ' L' e hH, hs]
        rfl
  intro k hk
  obtain ⟨σ', L', hx, _⟩ := key k
  rw [run_none_mono hk (i + k) (by omega)] at hx
  cases hx

/-- Along times at or above the threshold the counter rises by at most `D` a
    step. -/
theorem rise_le {H D J : Nat} (hT : Tame step H D J) {c : Conf S} {s : Nat} {σs : S}
    {Ls : Nat} (hs : run step s c = some (σs, Ls)) :
    ∀ (k : Nat) (σ : S) (L : Nat), run step (s + k) c = some (σ, L) →
      (∀ u, s ≤ u → u ≤ s + k → High step H c u) → L ≤ Ls + k * D
  | 0, σ, L, h, _ => by
    rw [Nat.add_zero, hs] at h
    obtain ⟨_, rfl⟩ := pair_inj h
    omega
  | k + 1, σ, L, h, hh => by
    obtain ⟨σ', L', hx, hH⟩ := hh (s + k) (by omega) (by omega)
    have ih := rise_le hT hs k σ' L' hx (fun u h1 h2 => hh u h1 (by omega))
    have hstep : step (σ', L') = some (σ, L) := by
      rw [← run_succ_of hx]
      exact h
    have h3 := hT.rise σ' L' σ L hH hstep
    rw [Nat.succ_mul]
    omega

/-- The control state at time `t`, and `d` if the run has halted. -/
def ctl (step : Conf S → Option (Conf S)) (c : Conf S) (d : S) (t : Nat) : S :=
  match run step t c with
  | some x => x.1
  | none => d

theorem ctl_of {c : Conf S} {d σ : S} {L t : Nat} (h : run step t c = some (σ, L)) :
    ctl step c d t = σ := by
  unfold ctl
  rw [h]

/-- **In a run that halts, a stretch of times at or above the threshold never
    carries the counter more than `N · D` above where the stretch began.** -/
theorem stretch_le {H D J N : Nat} {code : S → Nat} (hT : Tame step H D J) {c : Conf S}
    (hC : Coded step c N code) (hhalt : ∃ T, run step T c = none) {s : Nat} {σs : S} {Ls : Nat}
    (hs : run step s c = some (σs, Ls)) :
    ∀ (t : Nat) (σ : S) (L : Nat), s ≤ t → run step t c = some (σ, L) →
      (∀ u, s ≤ u → u ≤ t → High step H c u) → L ≤ Ls + N * D := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro σ L hst ht hh
    by_cases hN : t ≤ s + N
    · have h1 := rise_le hT hs (t - s) σ L (by rw [show s + (t - s) = t by omega]; exact ht)
        (fun u h1 h2 => hh u h1 (by omega))
      have h2 : (t - s) * D ≤ N * D := Nat.mul_le_mul_right D (by omega)
      omega
    · obtain ⟨i, j, hij, hj, he⟩ := exists_repeat_nat N
        (fun i => code (ctl step c σs (s + i))) (fun i hi => by
          obtain ⟨σa, La, ha, _⟩ := hh (s + i) (by omega) (by omega)
          show code (ctl step c σs (s + i)) < N
          rw [ctl_of ha]
          exact hC.lt _ _ _ ha)
      obtain ⟨σa, La, ha, _⟩ := hh (s + i) (by omega) (by omega)
      obtain ⟨σb, Lb, hb, _⟩ := hh (s + j) (by omega) (by omega)
      have hσ : σb = σa := by
        have h1 : code (ctl step c σs (s + i)) = code (ctl step c σs (s + j)) := he
        rw [ctl_of ha, ctl_of hb] at h1
        exact (hC.inj _ _ _ _ _ _ ha hb h1).symm
      subst hσ
      by_cases hle : La ≤ Lb
      · obtain ⟨T, hT'⟩ := hhalt
        exact absurd hT' (no_halt_of_rise hT (show s + i < s + j by omega) ha
          (by rw [show La + (Lb - La) = Lb by omega]; exact hb)
          (fun u h1 h2 => hh u (by omega) (by omega)) T)
      · have key : ∀ k, s + j + k ≤ t → ∃ σ' L', run step (s + j + k) c = some (σ', L') ∧
            run step (s + i + k) c = some (σ', L' + (La - Lb)) := by
          intro k
          induction k with
          | zero =>
            intro _
            exact ⟨σb, Lb, hb, by rw [show Lb + (La - Lb) = La by omega]; exact ha⟩
          | succ k ihk =>
            intro hk
            obtain ⟨σ', L', h1, h2⟩ := ihk (by omega)
            obtain ⟨σ1, L1, g1, gH⟩ := hh (s + j + k) (by omega) (by omega)
            rw [h1] at g1
            obtain ⟨rfl, rfl⟩ := pair_inj g1
            obtain ⟨σ2, L2, g2, _⟩ := hh (s + j + k + 1) (by omega) hk
            have hstep : step (σ', L') = some (σ2, L2) := by
              rw [← run_succ_of h1]
              exact g2
            refine ⟨σ2, L2, g2, ?_⟩
            show run step (s + i + k + 1) c = some (σ2, L2 + (La - Lb))
            rw [run_succ_of h2, hT.shift σ' L' (La - Lb) gH, hstep]
            rfl
        obtain ⟨σ', L', h1, h2⟩ := key (t - (s + j)) (by omega)
        rw [show s + j + (t - (s + j)) = t by omega, ht] at h1
        obtain ⟨rfl, rfl⟩ := pair_inj h1
        have h3 := ih (s + i + (t - (s + j))) (by omega) σ (L + (La - Lb)) (by omega) h2
          (fun u g1 g2 => hh u g1 (by omega))
        omega

/-! ## The bound -/

/-- A bound on the counter of a run that halts. -/
def cap (N H D J L₀ : Nat) : Nat :=
  L₀ + J + H + N * D

theorem counter_le {H D J N : Nat} {code : S → Nat} (hT : Tame step H D J) {σ₀ : S} {L₀ : Nat}
    (hC : Coded step (σ₀, L₀) N code) (hhalt : ∃ T, run step T (σ₀, L₀) = none) :
    ∀ (t : Nat) (σ : S) (L : Nat), run step t (σ₀, L₀) = some (σ, L) →
      L ≤ cap N H D J L₀ := by
  intro t σ L ht
  obtain ⟨T, hT'⟩ := hhalt
  by_cases hL : L < H
  · unfold cap
    omega
  · have hP : ∃ s, s ≤ t ∧ ∀ u, s ≤ u → u ≤ t → High step H (σ₀, L₀) u :=
      ⟨t, Nat.le_refl t, fun u h1 h2 => by
        rw [show u = t by omega]
        exact ⟨σ, L, ht, by omega⟩⟩
    refine first_elim hP fun s ⟨hst, hh⟩ hmin => ?_
    clear hP
    obtain ⟨σs, Ls, hs, _⟩ := hh s (Nat.le_refl s) hst
    have hLs : Ls ≤ L₀ + J := by
      cases s with
      | zero =>
        have e : some (σ₀, L₀) = some (σs, Ls) := hs
        obtain ⟨_, rfl⟩ := pair_inj e
        omega
      | succ s' =>
        obtain ⟨σp, Lp, hp⟩ := run_some_before hs s' (by omega)
        have hlow : Lp < H := by
          apply Nat.lt_of_not_le
          intro hge
          exact hmin s' (by omega) ⟨by omega, fun u h1 h2 => by
            by_cases hu : u = s'
            · rw [hu]
              exact ⟨σp, Lp, hp, hge⟩
            · exact hh u (by omega) h2⟩
        have hstep : step (σp, Lp) = some (σs, Ls) := by
          rw [← run_succ_of hp]
          exact hs
        have h3 := hT.jump σp Lp σs Ls hlow hstep
        omega
    have h4 := stretch_le hT hC ⟨T, hT'⟩ hs t σ L hst ht hh
    unfold cap
    omega

/-- The configuration at time `t` as a number below `N · w`, for counters
    below `w`. -/
def num (step : Conf S → Option (Conf S)) (code : S → Nat) (c : Conf S) (w t : Nat) : Nat :=
  match run step t c with
  | some x => code x.1 * w + x.2
  | none => 0

theorem num_of {code : S → Nat} {c : Conf S} {σ : S} {L w t : Nat}
    (h : run step t c = some (σ, L)) : num step code c w t = code σ * w + L := by
  unfold num
  rw [h]

theorem digits {a b a' b' w : Nat} (hb : b < w) (hb' : b' < w) (h : a * w + b = a' * w + b') :
    a = a' ∧ b = b' := by
  have key : a = a' := by
    rcases Nat.lt_trichotomy a a' with h1 | h1 | h1
    · have h2 : (a + 1) * w ≤ a' * w := Nat.mul_le_mul_right w h1
      rw [Nat.succ_mul] at h2
      omega
    · exact h1
    · have h2 : (a' + 1) * w ≤ a * w := Nat.mul_le_mul_right w h1
      rw [Nat.succ_mul] at h2
      omega
  subst key
  exact ⟨rfl, by omega⟩

/-- **A run that halts does so within `N · (L₀ + J + H + N · D + 1)` steps.** -/
theorem halts_within {H D J N : Nat} {code : S → Nat} (hT : Tame step H D J) (σ₀ : S)
    (L₀ : Nat) (hC : Coded step (σ₀, L₀) N code) (hhalt : ∃ T, run step T (σ₀, L₀) = none) :
    run step (N * (cap N H D J L₀ + 1)) (σ₀, L₀) = none := by
  cases hend : run step (N * (cap N H D J L₀ + 1)) (σ₀, L₀) with
  | none => rfl
  | some y =>
    exfalso
    have hdef : ∀ t, t ≤ N * (cap N H D J L₀ + 1) → ∃ σ L,
        run step t (σ₀, L₀) = some (σ, L) ∧ L < cap N H D J L₀ + 1 := by
      intro t ht
      obtain ⟨σ, L, h⟩ := run_some_before hend t ht
      exact ⟨σ, L, h, Nat.lt_succ_of_le (counter_le hT hC hhalt t σ L h)⟩
    obtain ⟨i, j, hij, hj, he⟩ := exists_repeat_nat (N * (cap N H D J L₀ + 1))
      (num step code (σ₀, L₀) (cap N H D J L₀ + 1)) (fun t ht => by
        obtain ⟨σ, L, h, hL⟩ := hdef t ht
        rw [num_of h]
        have h1 : (code σ + 1) * (cap N H D J L₀ + 1) ≤ N * (cap N H D J L₀ + 1) :=
          Nat.mul_le_mul_right _ (hC.lt _ _ _ h)
        rw [Nat.succ_mul] at h1
        omega)
    obtain ⟨σi, Li, hi, hLi⟩ := hdef i (by omega)
    obtain ⟨σj, Lj, hj', hLj⟩ := hdef j hj
    rw [num_of hi, num_of hj'] at he
    obtain ⟨e1, e2⟩ := digits hLi hLj he
    have e3 : σi = σj := hC.inj _ _ _ _ _ _ hi hj' e1
    subst e2 e3
    obtain ⟨T, hT'⟩ := hhalt
    exact no_halt_of_repeat hij hi hj' T hT'

/-- So halting is decided by running that long. -/
theorem halts_iff {H D J N : Nat} {code : S → Nat} (hT : Tame step H D J) (σ₀ : S) (L₀ : Nat)
    (hC : Coded step (σ₀, L₀) N code) :
    (∃ T, run step T (σ₀, L₀) = none) ↔
      run step (N * (cap N H D J L₀ + 1)) (σ₀, L₀) = none :=
  ⟨halts_within hT σ₀ L₀ hC, fun h => ⟨_, h⟩⟩

end Threshold

end Utmost
