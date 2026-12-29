import Utmost.Position

/-!
# The lowest cell of a stretch that comes back

Some tables can only leave the far side of their tape the way they found it, with one cell
erased. Take a state that some move to the left leads to. If none of these states moves right
on a blank, and every move right they make writes a blank (`Cond`, the *left version*), then
look at any stretch of a run that starts and ends to the right of the lowest cell `lo` it
visits (`Pass`). The head comes onto `lo` by a move to the left, so in one of those states, and
it has to leave to the right, so it reads something other than a blank there and writes a
blank. If it came back later it would read that blank, and would have to move left of `lo` or
halt. So `lo` is visited once, goes from a non-blank to the blank, and nothing left of it is
read (`lowest`).

**What follows.** Between the start and the end of such a stretch, the tape read from a fixed
cell `b` on the far side falls lexicographically wherever `lo` is right of `b`
(`window_falls`). Cells left of every non-blank are never the lowest cell of a stretch, since
the lowest cell holds a non-blank when it is reached. So a chain of stretches that keeps
coming back below a fixed cell `z` is finite: the cells from `b` to `z`, read as a number,
fall at each of them (`descent`). This is the statement for a visit chain: a predicate `P` for
the visits, and a predicate `S` for "settles" that a run inherits from any later point of it.
If every visit settles or is followed by a stretch that goes below `z` and ends at a visit,
every visit settles.

**What a stretch leaves behind** (`IsoCond`, `isolated`). If, in addition, every move right
that writes a non-blank enters a state whose moves right write the blank, then at the end of
any stretch every non-blank the head has passed over is followed by a blank, up to the cell
before the head. The head leaves each of those cells for the last time moving right; if it
leaves one writing a non-blank, the next state must move right again at once, writing a blank,
and it can never come back onto that blank.

**The right version** is the mirror image (`CondR`, `PassR`, `lowest_right`,
`isolated_right`, `descent_right`), by reflection (`PConf.iter_reflect`).

The conditions are decidable from the table (`decide`); `decidability/docket4x2/few8/lowcell.py`
finds them on 30 of the 69 holes of `(4, 2)` left when it ran (13 left, 17 right). The
argument is from the few8 lane (`decidability/targets/4x2-few.md`, "few8 lane").

`iter_ofTape` relates the run with positions to the zipper run, for statements about
`Utmost.run`.
-/

namespace Utmost

namespace LowCell

open PConf

variable {m n : Nat} [NeZero n]

/-! ## The table conditions -/

/-- The left version of the table condition: a state that a move to the left leads to moves
    right only on a non-blank, and then writes the blank. -/
def Cond (M : TM m n) : Prop :=
  ∀ (p : Fin m) (s w : Fin n) (q : Fin m), M.trans p s = .step w .L q →
    ∀ (s' w' : Fin n) (q' : Fin m), M.trans q s' = .step w' .R q' →
      s' ≠ blank n ∧ w' = blank n

instance (M : TM m n) : Decidable (Cond M) := by unfold Cond; infer_instance

/-- A move to the right that writes a non-blank leads to a state whose moves to the right all
    write the blank. -/
def IsoCond (M : TM m n) : Prop :=
  ∀ (p : Fin m) (s w : Fin n) (q : Fin m), M.trans p s = .step w .R q → w ≠ blank n →
    ∀ (s' w' : Fin n) (q' : Fin m), M.trans q s' = .step w' .R q' → w' = blank n

instance (M : TM m n) : Decidable (IsoCond M) := by unfold IsoCond; infer_instance

/-- The right version: the condition for the mirror image. -/
abbrev CondR (M : TM m n) : Prop := Cond M.reflect

abbrev IsoCondR (M : TM m n) : Prop := IsoCond M.reflect

/-! ## Steps, frames, first and last times -/

omit [NeZero n] in
/-- A cell the head does not stand on keeps its symbol. -/
theorem frame_from (M : TM m n) (c : PConf m n) (a : Nat) {x : Int} :
    ∀ k, (∀ i, a ≤ i → i < a + k → (iter M i c).p ≠ x) →
      (iter M (a + k) c).f x = (iter M a c).f x
  | 0, _ => rfl
  | k + 1, h => by
    show (next M (iter M (a + k) c)).f x = _
    rw [next_f_of_ne M _ (fun e => h (a + k) (Nat.le_add_right a k) (Nat.lt_succ_self _) e.symm)]
    exact frame_from M c a k fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2)

omit [NeZero n] in
theorem frame_between {M : TM m n} {c : PConf m n} {a b : Nat} (hab : a ≤ b) {x : Int}
    (h : ∀ i, a ≤ i → i < b → (iter M i c).p ≠ x) : (iter M b c).f x = (iter M a c).f x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact frame_from M c a k h

omit [NeZero n] in
theorem step_exists {M : TM m n} {d : PConf m n} (h : ¬ halting M d) :
    ∃ w dir q', M.trans d.q (d.f d.p) = .step w dir q' := by
  cases hM : M.trans d.q (d.f d.p) with
  | halt => exact absurd hM h
  | step w dir q' => exact ⟨w, dir, q', rfl⟩

private theorem ne_add_sub (x : Int) : ¬ x + 1 = x - 1 := by omega
private theorem ne_sub_add (x : Int) : ¬ x - 1 = x + 1 := by omega

omit [NeZero n] in
/-- A step that moves left is a move to the left in the table. -/
theorem trans_of_left {M : TM m n} {d : PConf m n} (h : ¬ halting M d)
    (hp : (next M d).p = d.p - 1) :
    M.trans d.q (d.f d.p) = .step ((next M d).f d.p) .L (next M d).q := by
  obtain ⟨w, dir, q', hM⟩ := step_exists h
  rw [hM, next_q_of_step hM, next_f_self_of_step hM]
  cases dir with
  | L => rfl
  | R =>
    rw [next_p_of_step hM] at hp
    exact absurd hp (ne_add_sub d.p)

omit [NeZero n] in
/-- A step that moves right is a move to the right in the table. -/
theorem trans_of_right {M : TM m n} {d : PConf m n} (h : ¬ halting M d)
    (hp : (next M d).p = d.p + 1) :
    M.trans d.q (d.f d.p) = .step ((next M d).f d.p) .R (next M d).q := by
  obtain ⟨w, dir, q', hM⟩ := step_exists h
  rw [hM, next_q_of_step hM, next_f_self_of_step hM]
  cases dir with
  | L =>
    rw [next_p_of_step hM] at hp
    exact absurd hp (ne_sub_add d.p)
  | R => rfl

omit [NeZero n] in
theorem iter_succ (M : TM m n) (i : Nat) (c : PConf m n) :
    iter M (i + 1) c = next M (iter M i c) := rfl

omit [NeZero n] in
/-- A step that does not halt moves the head by one cell. -/
theorem iter_p_succ {M : TM m n} {c : PConf m n} {i : Nat} (h : ¬ halting M (iter M i c)) :
    (iter M (i + 1) c).p = (iter M i c).p - 1 ∨ (iter M (i + 1) c).p = (iter M i c).p + 1 :=
  next_p_of_not_halting h

omit [NeZero n] in
/-- The last time among `0, …, t` at which something decidable holds. -/
theorem exists_last {P : Nat → Prop} [DecidablePred P] :
    ∀ {t : Nat}, (∃ i, i ≤ t ∧ P i) → ∃ i, i ≤ t ∧ P i ∧ ∀ j, i < j → j ≤ t → ¬ P j
  | 0, ⟨i, hi, hP⟩ => by
    have e : i = 0 := Nat.le_zero.mp hi
    subst e
    exact ⟨0, Nat.le_refl 0, hP, fun j h1 h2 => absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl 0)⟩
  | t + 1, ⟨i, hi, hP⟩ => by
    by_cases ht : P (t + 1)
    · exact ⟨t + 1, Nat.le_refl _, ht, fun j h1 h2 => absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl _)⟩
    · have hi' : i ≤ t := by
        cases Nat.lt_or_eq_of_le hi with
        | inl h => exact Nat.le_of_lt_succ h
        | inr h => subst h; exact absurd hP ht
      obtain ⟨k, hk, hPk, hlast⟩ := exists_last ⟨i, hi', hP⟩
      refine ⟨k, Nat.le_succ_of_le hk, hPk, fun j h1 h2 => ?_⟩
      cases Nat.lt_or_eq_of_le h2 with
      | inl h => exact hlast j h1 (Nat.le_of_lt_succ h)
      | inr h => subst h; exact ht

omit [NeZero n] in
/-- The head passes every cell between two it has been on, at times `a ≤ b`. -/
theorem exists_between {M : TM m n} {c : PConf m n} {a b : Nat} (hab : a ≤ b) {x : Int}
    (h1 : (iter M a c).p ≤ x) (h2 : x ≤ (iter M b c).p) :
    ∃ s, a ≤ s ∧ s ≤ b ∧ (iter M s c).p = x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have e : ∀ j, iter M (a + j) c = iter M j (iter M a c) := fun j => by
    rw [Nat.add_comm, iter_add]
  rw [e] at h2
  obtain ⟨s, hs, hp⟩ := exists_pos_eq M (iter M a c) k x h1 h2
  exact ⟨a + s, Nat.le_add_right a s, Nat.add_le_add_left hs a, by rw [e]; exact hp⟩

/-! ## The lowest cell -/

/-- `t` steps from `c` that do not halt, `lo` the lowest cell the head is on among them, and
    the head right of `lo` at the start and at the end. -/
structure Pass (M : TM m n) (c : PConf m n) (t : Nat) (lo : Int) : Prop where
  run : ∀ i, i < t → ¬ halting M (iter M i c)
  ge : ∀ i, i ≤ t → lo ≤ (iter M i c).p
  hit : ∃ i, i ≤ t ∧ (iter M i c).p = lo
  start : lo < c.p
  stop : lo < (iter M t c).p

omit [NeZero n] in
/-- At a lowest cell reached after the start, the head has just moved left. -/
theorem arrive_left {M : TM m n} {c : PConf m n} {t : Nat} {lo : Int}
    (hrun : ∀ i, i < t → ¬ halting M (iter M i c)) (hge : ∀ i, i ≤ t → lo ≤ (iter M i c).p)
    {s : Nat} (hs : s + 1 ≤ t) (hps : (iter M (s + 1) c).p = lo) :
    (iter M s c).p = lo + 1 ∧
      M.trans (iter M s c).q ((iter M s c).f (iter M s c).p) =
        .step ((iter M (s + 1) c).f (iter M s c).p) .L (iter M (s + 1) c).q := by
  have hr := hrun s (Nat.lt_of_succ_le hs)
  have hg := hge s (Nat.le_of_succ_le hs)
  have hpp : (iter M s c).p = lo + 1 := by
    rcases iter_p_succ hr with h | h <;> omega
  refine ⟨hpp, trans_of_left hr ?_⟩
  show (iter M (s + 1) c).p = _
  omega

omit [NeZero n] in
/-- At a lowest cell that is not the end, the head moves right. -/
theorem leave_right {M : TM m n} {c : PConf m n} {t : Nat} {lo : Int}
    (hrun : ∀ i, i < t → ¬ halting M (iter M i c)) (hge : ∀ i, i ≤ t → lo ≤ (iter M i c).p)
    {s : Nat} (hs : s < t) (hps : (iter M s c).p = lo) :
    (iter M (s + 1) c).p = lo + 1 ∧
      M.trans (iter M s c).q ((iter M s c).f lo) =
        .step ((iter M (s + 1) c).f lo) .R (iter M (s + 1) c).q := by
  have hr := hrun s hs
  have hg := hge (s + 1) hs
  have hpp : (iter M (s + 1) c).p = lo + 1 := by
    rcases iter_p_succ hr with h | h <;> omega
  have ht := trans_of_right hr (by show (iter M (s + 1) c).p = _; omega)
  rw [hps] at ht
  exact ⟨hpp, ht⟩

/-- **The lowest cell.** Under the left condition, the lowest cell of a stretch that starts and
    ends to its right holds a non-blank at the start and the blank at the end, is visited once,
    and nothing left of it changes. -/
theorem lowest {M : TM m n} (hM : Cond M) {c : PConf m n} {t : Nat} {lo : Int}
    (h : Pass M c t lo) :
    c.f lo ≠ blank n ∧ (iter M t c).f lo = blank n ∧
      (∀ x, x < lo → (iter M t c).f x = c.f x) ∧
      ∃ s, s < t ∧ (iter M s c).p = lo ∧ ∀ i, i ≤ t → (iter M i c).p = lo → i = s := by
  obtain ⟨s, ⟨hst, hs⟩, hfirst⟩ :=
    exists_first (P := fun i => i ≤ t ∧ (iter M i c).p = lo) h.hit
  -- `0 < s < t`
  have hs0 : s ≠ 0 := by
    intro e
    subst e
    exact absurd hs (Int.ne_of_gt h.start)
  have hst' : s < t := by
    cases Nat.lt_or_eq_of_le hst with
    | inl hl => exact hl
    | inr he => subst he; exact absurd hs (Int.ne_of_gt h.stop)
  obtain ⟨s₀, rfl⟩ : ∃ s₀, s = s₀ + 1 := ⟨s - 1, by omega⟩
  -- the arrival at `lo`: a move to the left
  have hne0 : (iter M s₀ c).p ≠ lo := fun e =>
    hfirst s₀ (Nat.lt_succ_self _) ⟨Nat.le_of_succ_le hst, e⟩
  obtain ⟨_, harr⟩ := arrive_left h.run h.ge hst hs
  -- the cell at `lo` when it is reached
  have hcell : (iter M (s₀ + 1) c).f lo = c.f lo :=
    frame_between (Nat.zero_le _) fun i _ hi e =>
      hfirst i hi ⟨Nat.le_trans (Nat.le_of_lt hi) hst, e⟩
  -- the departure: a move to the right, so a non-blank is read and the blank written
  obtain ⟨hp1, hdep⟩ := leave_right h.run h.ge hst' hs
  obtain ⟨hnb, hwb⟩ := hM _ _ _ _ harr _ _ _ hdep
  rw [hcell] at hnb
  -- the head never comes back to `lo`
  have hnoret : ∀ i, s₀ + 1 < i → i ≤ t → (iter M i c).p ≠ lo := by
    intro i hi1 hi2 hpi
    obtain ⟨r, ⟨hr1, hr2, hr3⟩, hrfirst⟩ :=
      exists_first (P := fun i => s₀ + 1 < i ∧ i ≤ t ∧ (iter M i c).p = lo) ⟨i, hi1, hi2, hpi⟩
    have hr2' : r < t := by
      cases Nat.lt_or_eq_of_le hr2 with
      | inl hl => exact hl
      | inr he => subst he; exact absurd hr3 (Int.ne_of_gt h.stop)
    obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
    have hr0 : s₀ + 1 < r₀ := by
      by_cases hrr : s₀ + 1 < r₀
      · exact hrr
      · exfalso
        have : r₀ = s₀ + 1 := by omega
        subst this
        rw [hp1] at hr3
        omega
    have hner : (iter M r₀ c).p ≠ lo := fun e =>
      hrfirst r₀ (Nat.lt_succ_self _) ⟨hr0, Nat.le_of_succ_le hr2, e⟩
    obtain ⟨_, harr'⟩ := arrive_left h.run h.ge hr2 hr3
    have hcell' : (iter M (r₀ + 1) c).f lo = (iter M (s₀ + 1 + 1) c).f lo :=
      frame_between (by omega) fun i h1 h2 e => hrfirst i h2 ⟨by omega, by omega, e⟩
    obtain ⟨_, hdep'⟩ := leave_right h.run h.ge hr2' hr3
    obtain ⟨hnb', _⟩ := hM _ _ _ _ harr' _ _ _ hdep'
    exact hnb' (hcell'.trans hwb)
  refine ⟨hnb, ?_, ?_, s₀ + 1, hst', hs, ?_⟩
  · have := frame_between (M := M) (c := c) (x := lo) (Nat.succ_le_of_lt hst') fun i h1 h2 =>
      hnoret i h1 (Nat.le_of_lt h2)
    exact this.trans hwb
  · intro x hx
    exact frame_between (Nat.zero_le _) fun i _ hi e =>
      absurd (h.ge i (Nat.le_of_lt hi)) (by rw [e]; omega)
  · intro i hi hpi
    by_cases h1 : i < s₀ + 1
    · exact absurd ⟨hi, hpi⟩ (hfirst i h1)
    · by_cases h2 : s₀ + 1 < i
      · exact absurd hpi (hnoret i h2 hi)
      · omega

/-! ## What a stretch leaves behind -/

/-- **Isolated non-blanks.** Under both conditions, at the end of a stretch, a cell `x` that the
    head has been at or to the left of, with `x + 1` left of the head, holds the blank at
    `x + 1` if it holds a non-blank itself. -/
theorem isolated {M : TM m n} (hM : Cond M) (hI : IsoCond M) {c : PConf m n} {t : Nat}
    (hrun : ∀ i, i < t → ¬ halting M (iter M i c)) {x : Int}
    (hvis : ∃ i, i ≤ t ∧ (iter M i c).p ≤ x) (hx : x + 1 < (iter M t c).p)
    (hne : (iter M t c).f x ≠ blank n) : (iter M t c).f (x + 1) = blank n := by
  obtain ⟨i₀, hi₀, hp₀⟩ := hvis
  obtain ⟨s, _, hs2, hs3⟩ := exists_between hi₀ hp₀ (Int.le_of_lt (by omega : x < (iter M t c).p))
  -- the last time at `x`
  obtain ⟨τ, hτt, hτx, hlast⟩ :=
    exists_last (P := fun i => (iter M i c).p = x) ⟨s, hs2, hs3⟩
  have hτt' : τ < t := by
    cases Nat.lt_or_eq_of_le hτt with
    | inl hl => exact hl
    | inr he => subst he; omega
  have hr := hrun τ hτt'
  -- the head leaves `x` for the last time to the right
  have hp1 : (iter M (τ + 1) c).p = x + 1 := by
    rcases iter_p_succ hr with h | h
    · exfalso
      rw [hτx] at h
      obtain ⟨u, hu1, hu2, hu3⟩ := exists_between (M := M) (c := c) hτt' (x := x)
        (by rw [h]; omega) (by omega)
      exact hlast u (by omega) hu2 hu3
    · rw [hτx] at h
      exact h
  have hdep := trans_of_right hr (by show (iter M (τ + 1) c).p = _; rw [hp1, hτx])
  have hx_end : (iter M t c).f x = (iter M (τ + 1) c).f x :=
    frame_between (Nat.succ_le_of_lt hτt') fun i h1 h2 e => hlast i (by omega) (by omega) e
  rw [hτx] at hdep
  have hwne : (iter M (τ + 1) c).f x ≠ blank n := hx_end ▸ hne
  -- the state it enters moves right again, writing the blank
  have hτ1 : τ + 1 < t := by
    cases Nat.lt_or_eq_of_le (show τ + 1 ≤ t from hτt') with
    | inl hl => exact hl
    | inr he => exfalso; rw [← he, hp1] at hx; omega
  have hr1 := hrun (τ + 1) hτ1
  have hp2 : (iter M (τ + 1 + 1) c).p = x + 2 := by
    rcases iter_p_succ hr1 with h | h
    · exfalso
      rw [hp1] at h
      exact hlast (τ + 1 + 1) (by omega) hτ1 (by rw [h]; omega)
    · rw [hp1] at h
      rw [h]
      omega
  have hdep2 := trans_of_right hr1 (by show (iter M (τ + 1 + 1) c).p = _; rw [hp2, hp1]; omega)
  rw [hp1] at hdep2
  have hwb := hI _ _ _ _ hdep hwne _ _ _ hdep2
  -- and never comes back to `x + 1`
  have hnoret : ∀ i, τ + 1 < i → i ≤ t → (iter M i c).p ≠ x + 1 := by
    intro i hi1 hi2 hpi
    obtain ⟨r, ⟨hr1', hr2, hr3⟩, hrfirst⟩ :=
      exists_first (P := fun i => τ + 1 < i ∧ i ≤ t ∧ (iter M i c).p = x + 1) ⟨i, hi1, hi2, hpi⟩
    have hr2' : r < t := by
      cases Nat.lt_or_eq_of_le hr2 with
      | inl hl => exact hl
      | inr he => subst he; omega
    obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
    have hrr := hrun r₀ (Nat.lt_of_succ_lt hr2')
    have hpr0 : (iter M r₀ c).p = x + 2 := by
      have hne1 : (iter M r₀ c).p ≠ x + 1 := by
        intro e
        by_cases hrr' : τ + 1 < r₀
        · exact hrfirst r₀ (Nat.lt_succ_self _) ⟨hrr', Nat.le_of_succ_le hr2, e⟩
        · have : r₀ = τ + 1 := by omega
          subst this
          omega
      have hne2 : (iter M r₀ c).p ≠ x := fun e => hlast r₀ (by omega) (by omega) e
      rcases iter_p_succ hrr with h | h <;> omega
    have harr := trans_of_left hrr (by show (iter M (r₀ + 1) c).p = _; omega)
    have hcell : (iter M (r₀ + 1) c).f (x + 1) = (iter M (τ + 1 + 1) c).f (x + 1) := by
      refine frame_between (by omega) fun i h1 h2 e => ?_
      by_cases hi : i = τ + 1 + 1
      · subst hi
        omega
      · exact hrfirst i h2 ⟨by omega, by omega, e⟩
    have hrr2 := hrun (r₀ + 1) hr2'
    rcases iter_p_succ hrr2 with h | h
    · rw [hr3] at h
      exact hlast (r₀ + 1 + 1) (by omega) hr2' (by rw [h]; omega)
    · have hdep3 := trans_of_right hrr2 (by show (iter M (r₀ + 1 + 1) c).p = _; omega)
      rw [hr3] at hdep3
      obtain ⟨hnb, _⟩ := hM _ _ _ _ harr _ _ _ hdep3
      exact hnb (hcell.trans hwb)
  have := frame_between (M := M) (c := c) (x := x + 1) (Nat.succ_le_of_lt hτ1) fun i h1 h2 =>
    hnoret i h1 (Nat.le_of_lt h2)
  exact this.trans hwb

/-! ## The far side read as a number -/

private theorem add_toNat_sub {b lo : Int} (h : b ≤ lo) : b + ((lo - b).toNat : Int) = lo := by
  omega
private theorem add_lt_of_lt_toNat {b lo : Int} {i : Nat} (h : i < (lo - b).toNat) :
    b + (i : Int) < lo := by
  omega
private theorem toNat_sub_lt {b lo z : Int} (h1 : b ≤ lo) (h2 : lo < z) :
    (lo - b).toNat < (z - b).toNat := by
  omega
private theorem neg_lt_neg' {a b : Int} (h : a < b) : -b < -a := by omega
private theorem lt_neg_of_lt_neg {x b : Int} (h : x < -b) : b < -x := by omega
private theorem neg_add_lt {a x : Int} (h : a < x - 1) : -x + 1 < -a := by omega
private theorem neg_le_neg' {a b : Int} (h : a ≤ b) : -b ≤ -a := by omega
private theorem sub_one_eq (x : Int) : x - 1 = -(-x + 1) := by omega

/-- The cells `b, b + 1, …, b + k - 1` of `f` read as a number in base `n`, cell `b` the most
    significant. -/
def window (f : Int → Fin n) (b : Int) : Nat → Nat
  | 0 => 0
  | k + 1 => window f b k * n + (f (b + k)).val

omit [NeZero n] in
theorem window_congr {f g : Int → Fin n} {b : Int} :
    ∀ k, (∀ i : Nat, i < k → f (b + i) = g (b + i)) → window f b k = window g b k
  | 0, _ => rfl
  | k + 1, h => by
    show window f b k * n + (f (b + k)).val = window g b k * n + (g (b + k)).val
    rw [window_congr k fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)]

omit [NeZero n] in
private theorem window_step {A B a b : Nat} (hAB : A < B) (ha : a < n) :
    A * n + a < B * n + b := by
  have h1 : (A + 1) * n ≤ B * n := Nat.mul_le_mul_right n hAB
  rw [Nat.succ_mul] at h1
  omega

omit [NeZero n] in
/-- Windows that agree up to a cell and are smaller there are smaller. -/
theorem window_lt {f g : Int → Fin n} {b : Int} {j : Nat}
    (hpre : ∀ i : Nat, i < j → f (b + i) = g (b + i)) (hj : (f (b + j)).val < (g (b + j)).val) :
    ∀ k, j < k → window f b k < window g b k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    show window f b k * n + (f (b + k)).val < window g b k * n + (g (b + k)).val
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hjk => exact window_step (window_lt hpre hj k hjk) (f (b + k)).isLt
    | inr hjk =>
      subst hjk
      rw [window_congr j hpre]
      exact Nat.add_lt_add_left hj _

/-- **Descent over a pass.** If no cell left of `b` holds a non-blank at the start, then `b` is
    at or left of the lowest cell, and if the lowest cell is left of `z`, the cells from `b` up
    to `z` read as a number fall; nothing left of `b` becomes non-blank. -/
theorem window_falls {M : TM m n} (hM : Cond M) {c : PConf m n} {t : Nat} {lo : Int}
    (h : Pass M c t lo) {b z : Int} (hb : ∀ x, x < b → c.f x = blank n) (hz : lo < z) :
    b ≤ lo ∧ window (iter M t c).f b (z - b).toNat < window c.f b (z - b).toNat ∧
      ∀ x, x < b → (iter M t c).f x = blank n := by
  obtain ⟨hnb, hblank, hleft, _⟩ := lowest hM h
  have hblo : b ≤ lo := by
    refine Int.not_lt.mp fun hlt => hnb (hb lo hlt)
  refine ⟨hblo, ?_, fun x hx => (hleft x (Int.lt_of_lt_of_le hx hblo)).trans (hb x hx)⟩
  have hj : b + ((lo - b).toNat : Int) = lo := add_toNat_sub hblo
  refine window_lt (j := (lo - b).toNat) (fun i hi => hleft _ (add_lt_of_lt_toNat hi)) ?_ _
    (toNat_sub_lt hblo hz)
  rw [hj, hblank]
  show 0 < (c.f lo).val
  refine Nat.pos_of_ne_zero fun e => hnb ?_
  exact Fin.ext e

/-- **A chain of passes below a fixed cell is finite.** `P` marks the visits and `S` the
    configurations whose runs settle, in whatever sense: a run settles if it does from any
    later point it reaches without halting. If from every visit with no non-blank left of `b`
    the run settles, or makes a pass whose lowest cell is left of `z` and ends at a visit, then
    every such visit settles. -/
theorem descent {M : TM m n} (hM : Cond M) (b z : Int) (P S : PConf m n → Prop)
    (hS : ∀ c t, (∀ i, i < t → ¬ halting M (iter M i c)) → S (iter M t c) → S c)
    (hstep : ∀ c, P c → (∀ x, x < b → c.f x = blank n) →
      S c ∨ ∃ t lo, Pass M c t lo ∧ lo < z ∧ P (iter M t c)) :
    ∀ c, P c → (∀ x, x < b → c.f x = blank n) → S c := by
  suffices H : ∀ N c, window c.f b (z - b).toNat < N → P c →
      (∀ x, x < b → c.f x = blank n) → S c from
    fun c hP hb => H _ c (Nat.lt_succ_self _) hP hb
  intro N
  induction N with
  | zero => intro c h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro c hN hP hb
    rcases hstep c hP hb with hSc | ⟨t, lo, hp, hz, hP'⟩
    · exact hSc
    · obtain ⟨_, hlt, hb'⟩ := window_falls hM hp hb hz
      exact hS c t hp.run (ih _ (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hN)) hP' hb')

/-! ## The right version -/

/-- A stretch whose highest cell `hi` is right of its start and its end. -/
structure PassR (M : TM m n) (c : PConf m n) (t : Nat) (hi : Int) : Prop where
  run : ∀ i, i < t → ¬ halting M (iter M i c)
  le : ∀ i, i ≤ t → (iter M i c).p ≤ hi
  hit : ∃ i, i ≤ t ∧ (iter M i c).p = hi
  start : c.p < hi
  stop : (iter M t c).p < hi

omit [NeZero n] in
theorem iter_reflect_p (M : TM m n) (c : PConf m n) (i : Nat) :
    (iter M.reflect i c.reflect).p = -(iter M i c).p := by
  rw [iter_reflect]
  rfl

omit [NeZero n] in
theorem iter_reflect_f (M : TM m n) (c : PConf m n) (i : Nat) (x : Int) :
    (iter M.reflect i c.reflect).f x = (iter M i c).f (-x) := by
  rw [iter_reflect]
  rfl

omit [NeZero n] in
theorem not_halting_reflect {M : TM m n} {c : PConf m n} {i : Nat}
    (h : ¬ halting M (iter M i c)) : ¬ halting M.reflect (iter M.reflect i c.reflect) := by
  rw [iter_reflect]
  exact fun h' => h ((halting_reflect M _).1 h')

omit [NeZero n] in
theorem PassR.reflect {M : TM m n} {c : PConf m n} {t : Nat} {hi : Int} (h : PassR M c t hi) :
    Pass M.reflect c.reflect t (-hi) where
  run i hi' := not_halting_reflect (h.run i hi')
  ge i hi' := by rw [iter_reflect_p]; have := h.le i hi'; omega
  hit := by
    obtain ⟨i, hi', hp⟩ := h.hit
    exact ⟨i, hi', by rw [iter_reflect_p, hp]⟩
  start := by show -hi < -c.p; have := h.start; omega
  stop := by rw [iter_reflect_p]; have := h.stop; omega

/-- **The highest cell**, under the right condition. -/
theorem lowest_right {M : TM m n} (hM : CondR M) {c : PConf m n} {t : Nat} {hi : Int}
    (h : PassR M c t hi) :
    c.f hi ≠ blank n ∧ (iter M t c).f hi = blank n ∧
      (∀ x, hi < x → (iter M t c).f x = c.f x) ∧
      ∃ s, s < t ∧ (iter M s c).p = hi ∧ ∀ i, i ≤ t → (iter M i c).p = hi → i = s := by
  obtain ⟨h1, h2, h3, s, hs, hps, huniq⟩ := lowest hM h.reflect
  rw [iter_reflect_f, Int.neg_neg] at h2
  refine ⟨fun e => h1 (by show c.f (- -hi) = _; rw [Int.neg_neg]; exact e), h2, ?_, s, hs, ?_, ?_⟩
  · intro x hx
    have := h3 (-x) (by omega)
    rw [iter_reflect_f, Int.neg_neg] at this
    exact this.trans (by show c.f (- -x) = c.f x; rw [Int.neg_neg])
  · rw [iter_reflect_p] at hps
    omega
  · intro i hi' hpi
    exact huniq i hi' (by rw [iter_reflect_p, hpi])

/-- **Isolated non-blanks**, the right version: read towards the left, each non-blank the head
    has passed over is followed by a blank. -/
theorem isolated_right {M : TM m n} (hM : CondR M) (hI : IsoCondR M) {c : PConf m n} {t : Nat}
    (hrun : ∀ i, i < t → ¬ halting M (iter M i c)) {x : Int}
    (hvis : ∃ i, i ≤ t ∧ x ≤ (iter M i c).p) (hx : (iter M t c).p < x - 1)
    (hne : (iter M t c).f x ≠ blank n) : (iter M t c).f (x - 1) = blank n := by
  have h := isolated (c := c.reflect) (t := t) (x := -x) hM hI
    (fun i hi => not_halting_reflect (hrun i hi))
    (by obtain ⟨i, hi, hp⟩ := hvis; exact ⟨i, hi, by rw [iter_reflect_p]; exact neg_le_neg' hp⟩)
    (by rw [iter_reflect_p]; exact neg_add_lt hx)
    (by rw [iter_reflect_f, Int.neg_neg]; exact hne)
  rw [iter_reflect_f] at h
  rw [sub_one_eq x]
  exact h

/-- The cells `b, b - 1, …, b - k + 1` of `f` read as a number, cell `b` the most significant. -/
def windowR (f : Int → Fin n) (b : Int) (k : Nat) : Nat :=
  window (fun x => f (-x)) (-b) k

/-- **A chain of passes above a fixed cell is finite**, the right version of `descent`. -/
theorem descent_right {M : TM m n} (hM : CondR M) (b z : Int) (P S : PConf m n → Prop)
    (hS : ∀ c t, (∀ i, i < t → ¬ halting M (iter M i c)) → S (iter M t c) → S c)
    (hstep : ∀ c, P c → (∀ x, b < x → c.f x = blank n) →
      S c ∨ ∃ t hi, PassR M c t hi ∧ z < hi ∧ P (iter M t c)) :
    ∀ c, P c → (∀ x, b < x → c.f x = blank n) → S c := by
  have hS' : ∀ (d : PConf m n) t, (∀ i, i < t → ¬ halting M.reflect (iter M.reflect i d)) →
      S (iter M.reflect t d).reflect → S d.reflect := by
    intro d t hrun hSd
    obtain ⟨e, rfl⟩ : ∃ e, d = e.reflect := ⟨d.reflect, (reflect_reflect d).symm⟩
    rw [iter_reflect, reflect_reflect] at hSd
    rw [reflect_reflect]
    refine hS e t (fun i hi h' => hrun i hi ?_) hSd
    rw [iter_reflect]
    exact (halting_reflect M _).2 h'
  have hstep' : ∀ (d : PConf m n), P d.reflect → (∀ x, x < -b → d.f x = blank n) →
      S d.reflect ∨ ∃ t lo, Pass M.reflect d t lo ∧ lo < -z ∧ P (iter M.reflect t d).reflect := by
    intro d hPd hbd
    obtain ⟨e, rfl⟩ : ∃ e, d = e.reflect := ⟨d.reflect, (reflect_reflect d).symm⟩
    rw [reflect_reflect] at hPd ⊢
    rcases hstep e hPd (fun x hx => by
        have := hbd (-x) (neg_lt_neg' hx)
        rw [show e.reflect.f (-x) = e.f (- -x) from rfl, Int.neg_neg] at this
        exact this) with hSe | ⟨t, hi, hp, hz, hP'⟩
    · exact Or.inl hSe
    · refine Or.inr ⟨t, -hi, hp.reflect, neg_lt_neg' hz, ?_⟩
      rw [iter_reflect, reflect_reflect]
      exact hP'
  intro c hP hb
  have H := descent (M := M.reflect) hM (-b) (-z) (fun d => P d.reflect) (fun d => S d.reflect)
    hS' hstep' c.reflect (by show P c.reflect.reflect; rw [reflect_reflect]; exact hP)
    (fun x hx => by show c.f (-x) = _; exact hb _ (lt_neg_of_lt_neg hx))
  rw [reflect_reflect] at H
  exact H

/-! ## Positions and zippers -/

/-- The run with positions follows the zipper run while it does not halt. -/
theorem iter_ofTape (M : TM m n) :
    ∀ (k : Nat) (q : Fin m) (p : Int) (t : Tape n),
      (∀ i, i < k → ¬ halting M (iter M i (PConf.ofTape q p t))) →
      ∃ q' p' t', run M k (.running q t) = .running q' t' ∧
        iter M k (PConf.ofTape q p t) = PConf.ofTape q' p' t'
  | 0, q, p, t, _ => ⟨q, p, t, rfl, rfl⟩
  | k + 1, q, p, t, h => by
    have h0 := h 0 (Nat.succ_pos k)
    cases hM : M.trans q t.head with
    | halt => exact absurd ((PConf.ofTape_trans M q p t).trans hM) h0
    | step w d q₁ =>
      have hn := PConf.next_ofTape (p := p) hM
      obtain ⟨q', p', t', hr, hi⟩ := iter_ofTape M k q₁ (p + d.delta) _ fun i hi => by
        have := h (i + 1) (Nat.succ_lt_succ hi)
        rw [iter_succ', hn] at this
        exact this
      refine ⟨q', p', t', ?_, ?_⟩
      · show run M k (step M (.running q t)) = _
        rw [show step M (.running q t) = .running q₁ (Tape.move d { t with head := w }) by
          simp only [step, hM]]
        exact hr
      · rw [iter_succ', hn]
        exact hi

end LowCell

end Utmost
