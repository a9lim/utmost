import Utmost.Extent

/-!
# Extent certificates whose calls need only not raise the measure

`decidability/targets/4x2-repeat.md`. The extent family (`Utmost.Extent`)
shows that every visit on a tail ends by induction on a measure that each
sub-visit lowers. Here a sub-visit in the same stratum need only not raise it
(`edgeOK`), and the decider also stops at a *nested repeat*: a configuration
from which the visit, run on its own, comes in the same state onto a word
equal up to blanks to its own, one cell or more deeper (`NRV`). Such a visit
never comes back and never halts: the inner copy is the outer visit again,
started later, and would still be running after the outer one had ended
(`nrv_runs`).

**Visits run on their own.** `vrun` runs a visit with only the cells between
the head and the visit's first cell on its right, and stops (`out`) when it
steps right off that cell: Walk's `bsim` without fuel or escapes. More cells
on the right change nothing until the visit steps onto them (`frameApp`), the
left word matters only up to blanks (`frameEz`), and the real run is the
visit's with the real right part appended (`frameR`). A visit *lands* as in
`Utmost.Extent` (an escape, a halt, a come-back), or it is *bad*: its run
reaches a configuration whose state and word a given predicate holds of
(`LandsV`).

**Why every visit on a tail lands or is bad.** Along a chain of nested
sub-visits in which the measure never falls, the measure is constant, so the
extent of the words is bounded and some pair (state, word up to blanks)
comes back, a nested repeat. The induction is Extent's on the stratum, the
weight and `ext * B + pot`, with one more level inside: the list `C` of the
pairs of the open visits above at the same measure (`visitR_in`). A
sub-visit at the same measure on the visit's own pair is a nested repeat of
the visit; on a pair of `C`, the visit is bad at once; otherwise it is proved
with `C` grown by the visit's pair, and since every pair at measure `μ` has
extent at most `μ` (`0 < B`), the number of such pairs not in `C` falls
(`cnt_lt`). The predicate of badness is `Pc C`: a nested repeat, or a pair
of `C`; at the top `C` is empty.

**The decider** simulates until the run halts, escapes, meets the glider, or
some configuration it has passed is found to be a nested repeat within as
many steps (`hit`).
-/

namespace Utmost

namespace ExtentRep

open Extent hiding decide decided check muOK edgeOK trefs keyT keyV vOK checkL Spec checkL_spec
  blank_visit word_visit sim_case trefs_step edge_cases inR_tail back_inR cover visitR_in visitRW visitR
  VisitV sub_vlen visitV visit cellAt cell_gen Settles settles_of_landsC glide_settles walk_blank arrive
  settles glider_runs stop_not_halts decideL decidedL Lands LandsC VisitAt Esc
open Walk (cell pre ez BT code entR entL cell_nil cell_cons_zero cell_cons_succ cell_tail
  headD_eq_cell ez_iff ez_trans ez_head ez_tail ez_cons ez_refl pre_ez ez_nil pre_take pre_cons
  entR_of entL_of step_left step_right step_halt)

variable {m n : Nat} [NeZero n]

/-! ## Visits run on their own -/

/-- A visit run on its own: running, with on the right only the cells
    between the head and the visit's first cell; stepped right off that cell
    in `r`, leaving `L`; or halted. -/
inductive VCfg (m n : Nat) where
  | run (q : Fin m) (t : Tape n)
  | out (r : Fin m) (L : List (Fin n))
  | halt

variable (M : TM m n)

def vstep : VCfg m n → VCfg m n
  | .run q t =>
    match M.trans q t.head with
    | .halt => .halt
    | .step w .L q' => .run q' ⟨t.left.tail, t.left.headD (blank n), w :: t.right⟩
    | .step w .R q' =>
      match t.right with
      | [] => .out q' (w :: t.left)
      | b :: r => .run q' ⟨w :: t.left, b, r⟩
  | .out r L => .out r L
  | .halt => .halt

def vrun : Nat → VCfg m n → VCfg m n
  | 0, v => v
  | k + 1, v => vrun k (vstep M v)

/-- The visit from `q` on `L`: the head on its first cell, the rest on the
    left, nothing on the right. -/
def vis (q : Fin m) (L : List (Fin n)) : VCfg m n := .run q ⟨L.tail, L.headD (blank n), []⟩

/-- The cell a visit steps out onto: none past the visit's own cells, or
    the first of `Z`. -/
def exitTo : List (Fin n) → Fin m → List (Fin n) → VCfg m n
  | [], r, L => .out r L
  | z :: Z, r, L => .run r ⟨L, z, Z⟩

variable {M}

theorem vrun_add (a b : Nat) (v : VCfg m n) : vrun M (a + b) v = vrun M b (vrun M a v) := by
  induction a generalizing v with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (vstep M v)

theorem vrun_out (k : Nat) (r : Fin m) (L : List (Fin n)) : vrun M k (.out r L) = .out r L := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem vrun_halt (k : Nat) : vrun M k (.halt : VCfg m n) = .halt := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem vrun_one (v : VCfg m n) : vrun M 1 v = vstep M v := rfl

theorem vrun_succ (k : Nat) (v : VCfg m n) : vrun M (k + 1) v = vstep M (vrun M k v) := by
  rw [vrun_add]; rfl

theorem vstep_left {q q' : Fin m} {x w : Fin n} (h : M.trans q x = .step w .L q')
    (l X : List (Fin n)) :
    vstep M (.run q ⟨l, x, X⟩) = .run q' ⟨l.tail, l.headD (blank n), w :: X⟩ := by
  simp [vstep, h]

theorem vstep_right {q q' : Fin m} {x w b : Fin n} (h : M.trans q x = .step w .R q')
    (l X : List (Fin n)) :
    vstep M (.run q ⟨l, x, b :: X⟩) = .run q' ⟨w :: l, b, X⟩ := by
  simp [vstep, h]

theorem vstep_out {q q' : Fin m} {x w : Fin n} (h : M.trans q x = .step w .R q')
    (l : List (Fin n)) :
    vstep M (.run q ⟨l, x, []⟩) = .out q' (w :: l) := by
  simp [vstep, h]

theorem vstep_halt {q : Fin m} {x : Fin n} (h : M.trans q x = .halt) (l X : List (Fin n)) :
    vstep M (.run q ⟨l, x, X⟩) = .halt := by
  simp [vstep, h]

/-- More cells on the right change nothing until the visit steps onto the
    first of them. -/
theorem frameApp (Z : List (Fin n)) : ∀ (k : Nat) (q : Fin m) (l : List (Fin n)) (x : Fin n)
    (X : List (Fin n)),
    (∀ q' a y Y, vrun M k (.run q ⟨l, x, X⟩) = .run q' ⟨a, y, Y⟩ →
      vrun M k (.run q ⟨l, x, X ++ Z⟩) = .run q' ⟨a, y, Y ++ Z⟩) ∧
    (vrun M k (.run q ⟨l, x, X⟩) = .halt → vrun M k (.run q ⟨l, x, X ++ Z⟩) = .halt) ∧
    (∀ r L, vrun M k (.run q ⟨l, x, X⟩) = .out r L →
      ∃ j ≤ k, vrun M j (.run q ⟨l, x, X ++ Z⟩) = exitTo Z r L)
  | 0, q, l, x, X => by
    refine ⟨fun q' a y Y h => ?_, (fun h => by cases h), (fun r L h => by cases h)⟩
    simp only [vrun, VCfg.run.injEq, Tape.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | k + 1, q, l, x, X => by
    cases hT : M.trans q x with
    | halt =>
      have e1 : vrun M (k + 1) (.run q ⟨l, x, X⟩) = .halt := by
        show vrun M k (vstep M _) = _; rw [vstep_halt hT, vrun_halt]
      have e2 : vrun M (k + 1) (.run q ⟨l, x, X ++ Z⟩) = .halt := by
        show vrun M k (vstep M _) = _; rw [vstep_halt hT, vrun_halt]
      rw [e1]
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ => e2), (fun _ _ h => by cases h)⟩
    | step w d q2 =>
      cases d with
      | L =>
        have ih := frameApp Z k q2 l.tail (l.headD (blank n)) (w :: X)
        have e1 : vrun M (k + 1) (.run q ⟨l, x, X⟩) =
            vrun M k (.run q2 ⟨l.tail, l.headD (blank n), w :: X⟩) := by
          show vrun M k (vstep M _) = _; rw [vstep_left hT]
        have e2 : ∀ j, vrun M (j + 1) (.run q ⟨l, x, X ++ Z⟩) =
            vrun M j (.run q2 ⟨l.tail, l.headD (blank n), (w :: X) ++ Z⟩) := fun j => by
          show vrun M j (vstep M _) = _; rw [vstep_left hT]; rfl
        rw [e1, e2]
        refine ⟨ih.1, ih.2.1, fun r L h => ?_⟩
        obtain ⟨j, hj, h'⟩ := ih.2.2 r L h
        exact ⟨j + 1, by omega, by rw [e2]; exact h'⟩
      | R =>
        cases X with
        | cons b X =>
          have ih := frameApp Z k q2 (w :: l) b X
          have e1 : vrun M (k + 1) (.run q ⟨l, x, b :: X⟩) = vrun M k (.run q2 ⟨w :: l, b, X⟩) := by
            show vrun M k (vstep M _) = _; rw [vstep_right hT]
          have e2 : ∀ j, vrun M (j + 1) (.run q ⟨l, x, (b :: X) ++ Z⟩) =
              vrun M j (.run q2 ⟨w :: l, b, X ++ Z⟩) := fun j => by
            show vrun M j (vstep M _) = _; rw [List.cons_append, vstep_right hT]
          rw [e1, e2]
          refine ⟨ih.1, ih.2.1, fun r L h => ?_⟩
          obtain ⟨j, hj, h'⟩ := ih.2.2 r L h
          exact ⟨j + 1, by omega, by rw [e2]; exact h'⟩
        | nil =>
          have e1 : vrun M (k + 1) (.run q ⟨l, x, []⟩) = .out q2 (w :: l) := by
            show vrun M k (vstep M _) = _; rw [vstep_out hT, vrun_out]
          rw [e1]
          refine ⟨(fun _ _ _ _ h => by cases h), (fun h => by cases h), (fun r L h => ?_)⟩
          simp only [VCfg.out.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨1, by omega, ?_⟩
          show vstep M (.run q ⟨l, x, [] ++ Z⟩) = _
          cases Z with
          | nil => rw [List.nil_append, vstep_out hT]; rfl
          | cons z Z => rw [List.nil_append, vstep_right hT]; rfl

/-- The left word matters only up to blanks at its end. -/
theorem frameEz : ∀ (k : Nat) (q : Fin m) (l l' : List (Fin n)) (x : Fin n) (X : List (Fin n)),
    ez l l' = true →
    (∀ q' a y Y, vrun M k (.run q ⟨l, x, X⟩) = .run q' ⟨a, y, Y⟩ →
      ∃ a', ez a a' = true ∧ vrun M k (.run q ⟨l', x, X⟩) = .run q' ⟨a', y, Y⟩) ∧
    (vrun M k (.run q ⟨l, x, X⟩) = .halt → vrun M k (.run q ⟨l', x, X⟩) = .halt) ∧
    (∀ r L, vrun M k (.run q ⟨l, x, X⟩) = .out r L →
      ∃ L', ez L L' = true ∧ vrun M k (.run q ⟨l', x, X⟩) = .out r L')
  | 0, q, l, l', x, X, hl => by
    refine ⟨fun q' a y Y h => ?_, (fun h => by cases h), (fun r L h => by cases h)⟩
    simp only [vrun, VCfg.run.injEq, Tape.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨l', hl, rfl, rfl, rfl, rfl⟩
  | k + 1, q, l, l', x, X, hl => by
    cases hT : M.trans q x with
    | halt =>
      have e1 : ∀ l : List (Fin n), vrun M (k + 1) (.run q ⟨l, x, X⟩) = .halt := fun l => by
        show vrun M k (vstep M _) = _; rw [vstep_halt hT, vrun_halt]
      rw [e1, e1]
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ => rfl), (fun _ _ h => by cases h)⟩
    | step w d q2 =>
      cases d with
      | L =>
        have hh : l.headD (blank n) = l'.headD (blank n) := by
          rw [headD_eq_cell, headD_eq_cell, ez_head hl]
        have ih := frameEz k q2 l.tail l'.tail (l.headD (blank n)) (w :: X) (ez_tail hl)
        have e1 : ∀ l : List (Fin n), vrun M (k + 1) (.run q ⟨l, x, X⟩) =
            vrun M k (.run q2 ⟨l.tail, l.headD (blank n), w :: X⟩) := fun l => by
          show vrun M k (vstep M _) = _; rw [vstep_left hT]
        rw [e1, e1, ← hh]
        exact ih
      | R =>
        cases X with
        | cons b X =>
          have ih := frameEz k q2 (w :: l) (w :: l') b X (ez_cons w hl)
          have e1 : ∀ l : List (Fin n), vrun M (k + 1) (.run q ⟨l, x, b :: X⟩) =
              vrun M k (.run q2 ⟨w :: l, b, X⟩) := fun l => by
            show vrun M k (vstep M _) = _; rw [vstep_right hT]
          rw [e1, e1]
          exact ih
        | nil =>
          have e1 : ∀ l : List (Fin n), vrun M (k + 1) (.run q ⟨l, x, []⟩) = .out q2 (w :: l) :=
            fun l => by show vrun M k (vstep M _) = _; rw [vstep_out hT, vrun_out]
          rw [e1, e1]
          refine ⟨(fun _ _ _ _ h => by cases h), (fun h => by cases h), (fun r L h => ?_)⟩
          simp only [VCfg.out.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨w :: l', ez_cons w hl, rfl⟩

/-- The real run is the visit's, with the real right part appended. -/
theorem frameR (R : List (Fin n)) : ∀ (k : Nat) (q : Fin m) (l : List (Fin n)) (x : Fin n)
    (X : List (Fin n)),
    (∀ q' a y Y, vrun M k (.run q ⟨l, x, X⟩) = .run q' ⟨a, y, Y⟩ →
      run M k (.running q ⟨l, x, X ++ R⟩) = .running q' ⟨a, y, Y ++ R⟩) ∧
    (vrun M k (.run q ⟨l, x, X⟩) = .halt → (run M k (.running q ⟨l, x, X ++ R⟩)).isHalted = true) ∧
    (∀ r L, vrun M k (.run q ⟨l, x, X⟩) = .out r L →
      ∃ j, j < k ∧ run M (j + 1) (.running q ⟨l, x, X ++ R⟩) = .running r (Tape.atR L R))
  | 0, q, l, x, X => by
    refine ⟨fun q' a y Y h => ?_, (fun h => by cases h), (fun r L h => by cases h)⟩
    simp only [vrun, VCfg.run.injEq, Tape.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  | k + 1, q, l, x, X => by
    cases hT : M.trans q x with
    | halt =>
      have e1 : vrun M (k + 1) (.run q ⟨l, x, X⟩) = .halt := by
        show vrun M k (vstep M _) = _; rw [vstep_halt hT, vrun_halt]
      have e2 : run M (k + 1) (.running q ⟨l, x, X ++ R⟩) = .halted ⟨l, x, X ++ R⟩ := by
        show run M k (step M _) = _; rw [step_halt hT, run_halted]
      rw [e1, e2]
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ => rfl), (fun _ _ h => by cases h)⟩
    | step w d q2 =>
      cases d with
      | L =>
        have ih := frameR R k q2 l.tail (l.headD (blank n)) (w :: X)
        have e1 : vrun M (k + 1) (.run q ⟨l, x, X⟩) =
            vrun M k (.run q2 ⟨l.tail, l.headD (blank n), w :: X⟩) := by
          show vrun M k (vstep M _) = _; rw [vstep_left hT]
        have e2 : ∀ j, run M (j + 1) (.running q ⟨l, x, X ++ R⟩) =
            run M j (.running q2 ⟨l.tail, l.headD (blank n), (w :: X) ++ R⟩) := fun j => by
          show run M j (step M _) = _; rw [step_left hT]; rfl
        rw [e1, e2]
        refine ⟨ih.1, ih.2.1, fun r L h => ?_⟩
        obtain ⟨j, hj, h'⟩ := ih.2.2 r L h
        exact ⟨j + 1, by omega, by rw [e2]; exact h'⟩
      | R =>
        cases X with
        | cons b X =>
          have ih := frameR R k q2 (w :: l) b X
          have e1 : vrun M (k + 1) (.run q ⟨l, x, b :: X⟩) = vrun M k (.run q2 ⟨w :: l, b, X⟩) := by
            show vrun M k (vstep M _) = _; rw [vstep_right hT]
          have e2 : ∀ j, run M (j + 1) (.running q ⟨l, x, (b :: X) ++ R⟩) =
              run M j (.running q2 ⟨w :: l, b, X ++ R⟩) := fun j => by
            show run M j (step M _) = _; rw [List.cons_append, step_right hT]; rfl
          rw [e1, e2]
          refine ⟨ih.1, ih.2.1, fun r L h => ?_⟩
          obtain ⟨j, hj, h'⟩ := ih.2.2 r L h
          exact ⟨j + 1, by omega, by rw [e2]; exact h'⟩
        | nil =>
          have e1 : vrun M (k + 1) (.run q ⟨l, x, []⟩) = .out q2 (w :: l) := by
            show vrun M k (vstep M _) = _; rw [vstep_out hT, vrun_out]
          rw [e1]
          refine ⟨(fun _ _ _ _ h => by cases h), (fun h => by cases h), (fun r L h => ?_)⟩
          simp only [VCfg.out.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨0, by omega, by show run M 0 (step M _) = _; rw [List.nil_append, step_right hT]; rfl⟩

/-! ## Nested repeats -/

variable (M)

/-- The visit from `q` on `W` comes, in state `q`, onto a word equal to `W`
    up to blanks, one cell or more deeper, while still open. -/
def NRV (q : Fin m) (W : List (Fin n)) : Prop :=
  ∃ k l x X, vrun M k (vis q W) = .run q ⟨l, x, X⟩ ∧ X ≠ [] ∧ ez W (x :: l) = true

/-- `NRV` within `k` steps. -/
def nrvB (q : Fin m) (W : List (Fin n)) (k : Nat) : Bool :=
  match vrun M k (vis q W) with
  | .run q' t => decide (q' = q) && !t.right.isEmpty && ez W (t.head :: t.left)
  | _ => false

variable {M}

theorem nrv_of_nrvB {q : Fin m} {W : List (Fin n)} {k : Nat} (h : nrvB M q W k = true) : NRV M q W := by
  unfold nrvB at h
  split at h
  · rename_i q' t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact ⟨k, t.left, t.head, t.right, ht, h1, h2⟩
  · exact absurd h Bool.false_ne_true

theorem nrvB_of_nrv {q : Fin m} {W : List (Fin n)} (h : NRV M q W) : ∃ k, nrvB M q W k = true := by
  obtain ⟨k, l, x, X, hk, hX, hez⟩ := h
  refine ⟨k, ?_⟩
  unfold nrvB
  rw [hk]
  simp only [decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  exact ⟨hX, hez⟩

theorem ez_symm {a b : List (Fin n)} (h : ez a b = true) : ez b a = true :=
  (ez_iff b a).2 fun i => ((ez_iff a b).1 h i).symm

theorem ez_headD_tail (L : List (Fin n)) : ez L (L.headD (blank n) :: L.tail) = true := by
  cases L with
  | nil => exact (ez_iff _ _).2 fun i => by cases i <;> simp [cell_nil, cell_cons_zero, cell_cons_succ]
  | cons x l => exact ez_refl _

/-- The visit run of a nested repeat never ends. -/
theorem nrv_runs {q : Fin m} {W : List (Fin n)} (h : NRV M q W) :
    ∀ j, ∃ q' t', vrun M j (vis q W) = .run q' t' := by
  obtain ⟨k, l, x, X, hk, hX, hez⟩ := h
  have hx : W.headD (blank n) = x := by
    rw [headD_eq_cell]; have := ez_head hez; rwa [cell_cons_zero] at this
  have hl : ez W.tail l = true := by
    have := ez_tail hez; simpa using this
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp only [vrun, vis, VCfg.run.injEq, Tape.mk.injEq] at hk
      exact absurd hk.2.2.2.symm hX
    · exact h0
  intro j
  induction j with
  | zero => exact ⟨q, _, rfl⟩
  | succ j ih =>
    obtain ⟨q1, ⟨a1, y1, Y1⟩, h1⟩ := ih
    -- the inner copy is running at step `k + j`
    have h6 : ∃ t, vrun M (k + j) (vis q W) = .run q1 t := by
      have fe0 := frameEz (M := M) j q W.tail l x [] hl
      have h1' : vrun M j (.run q ⟨W.tail, x, []⟩) = .run q1 ⟨a1, y1, Y1⟩ := by
        unfold vis at h1; rwa [hx] at h1
      obtain ⟨a2, -, h3⟩ := fe0.1 q1 a1 y1 Y1 h1'
      have h5 := (frameApp (M := M) X j q l x []).1 q1 a2 y1 Y1 h3
      rw [List.nil_append] at h5
      exact ⟨_, by rw [vrun_add, hk]; exact h5⟩
    obtain ⟨t6, h6⟩ := h6
    have hsplit : k + j = (j + 1) + (k - 1) := by omega
    cases h2 : vrun M (j + 1) (vis q W) with
    | run q' t' => exact ⟨q', t', rfl⟩
    | halt =>
      rw [hsplit, vrun_add, h2, vrun_halt] at h6
      cases h6
    | out r L =>
      rw [hsplit, vrun_add, h2, vrun_out] at h6
      cases h6

/-- From a nested repeat the real run never halts. -/
theorem nrv_not_halts {q : Fin m} {W : List (Fin n)} (h : NRV M q W) (R : List (Fin n)) :
    ¬ Halts M (.running q ⟨W.tail, W.headD (blank n), R⟩) := by
  rintro ⟨k, hk⟩
  obtain ⟨q', ⟨a, y, Y⟩, h1⟩ := nrv_runs h k
  have := (frameR (M := M) R k q W.tail (W.headD (blank n)) []).1 q' a y Y h1
  rw [List.nil_append] at this
  rw [this] at hk
  exact Bool.false_ne_true hk


/-! ## The check: calls need only not raise the measure -/

variable (M) (c : Cert m n)

/-- `Extent.muOK` with `≤`: an `ext * B + pot` no larger. -/
def muOK (v l : Nat) (q2 : Fin m) (g : Nat) (f : AW n) : Bool :=
  (decide (g < c.cap) && decide (potAt c q2 f + g * c.B ≤ v + c.B)) ||
    (decide (f.2 = 0) && decide (ext f.1 * c.B + potAt c q2 f ≤ l * c.B + v))

/-- `Extent.edgeOK` through `muOK`: a lower stratum, a lighter word, or the
    same or a lower stratum with a word no heavier and a measure no larger. -/
def edgeOK (k v l : Nat) (q2 : Fin m) (g : Nat) (dl : Option Int) (f : AW n) : Bool :=
  isSimA c f || decide (rkAt c q2 f < k) || (decide (rkAt c q2 f ≤ k) &&
    ((c.wv && WalkW.wle dl (some (-1))) ||
      ((!c.wv || WalkW.wle dl (some 0)) && muOK c v l q2 g f)))

/-- `Extent.trefs` through `edgeOK`. -/
def trefs (k v l : Nat) (mf : Int) : Nat → Fin m → Fin n → AW n → Nat → Option Int → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, q, x, a, g, z =>
    match M.trans q x with
    | .step w .L q2 => has c q2 a && inR c (clsA c.dfa a) &&
        refine c.dfa c.K (edgeOK c k v l q2 g (wdl c a mf z)) a &&
        (get c q2 a).toList.all fun od =>
          match od.1 with
          | none => true
          | some (r, a', g') => trefs k v l mf f r w a' (gadd c.cap g g') (WalkW.wadd z od.2)
    | _ => true

def keyT (q : Fin m) (f : AW n) : Bool :=
  (headsA c.dfa f).all fun xa => trefs M c (rkAt c q f) (potAt c q f) (lo f)
    (muFrom c.dfa c.wt f.1 f.2) c.fuel q xa.1 xa.2 0 (some (hw c.wt f xa.1 xa.2))

def keyV (q : Fin m) (f : AW n) : Bool := cond (isSimA c f) (simAt M c q f.1) (keyT M c q f)

def vOK : Bool := (List.finRange m).all fun q => !entL M q ||
  (List.range c.dfa.nc).all fun l => decide (l = 0) || !inR c l || allRef c.dfa (keyV M c q) c.K [] l

/-- `Extent.checkL` with `vOK` through `edgeOK`, and `0 < B`, so that a
    word's extent is at most its measure. -/
def checkL : Bool :=
  Walk.escOK M c.toWalk && procOK M c && blankOK M c && tableOK M c && vOK M c &&
    gliderOK M c && nodesOK M c && startOK M c && rOK c && closedOK c && decide (0 < c.B)

structure Spec (M : TM m n) (c : Cert m n) : Prop where
  esc : Walk.escOK M c.toWalk = true
  proc : procOK M c = true
  blank : blankOK M c = true
  table : tableOK M c = true
  v : vOK M c = true
  glider : gliderOK M c = true
  nodes : nodesOK M c = true
  start : startOK M c = true
  r : rOK c = true
  closed : closedOK c = true
  B : 0 < c.B

variable {M c}

theorem checkL_spec (h : checkL M c = true) : Spec M c := by
  simp only [checkL, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ## How a visit lands -/

variable (M c)

/-- The visit run from `v` reaches an escape. -/
def VEsc (v : VCfg m n) : Prop :=
  ∃ k q t, vrun M k v = .run q t ∧ Walk.escB c.toWalk q t = true

/-- The visit run from `v` reaches a configuration whose state and word `P`
    holds of. -/
def Bad (P : Fin m → List (Fin n) → Prop) (v : VCfg m n) : Prop :=
  ∃ k q t, vrun M k v = .run q t ∧ P q (t.head :: t.left)

/-- How the visit run from `v` ends: it escapes; or it is bad; or it halts,
    and `H` holds; or it steps off its first cell in a state a move to the
    right enters, leaving a word of which `B` holds. -/
def LandsV (P : Fin m → List (Fin n) → Prop) (v : VCfg m n) (H : Prop)
    (B : Fin m → List (Fin n) → Prop) : Prop :=
  VEsc M c v ∨ Bad M P v ∨ ((∃ k, vrun M k v = .halt) ∧ H) ∨
    (∃ r L' k, vrun M k v = .out r L' ∧ entR M r = true ∧ B r L')

variable {M c}

theorem LandsV.pre {P : Fin m → List (Fin n) → Prop} {v v' : VCfg m n} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (k : Nat) (hk : vrun M k v = v') (h : LandsV M c P v' H B) :
    LandsV M c P v H B := by
  rcases h with ⟨j, q, t, h1, h2⟩ | ⟨j, q, t, h1, h2⟩ | ⟨⟨j, h1⟩, h2⟩ | ⟨r, L', j, h1, h2, h3⟩
  · exact Or.inl ⟨k + j, q, t, by rw [vrun_add, hk, h1], h2⟩
  · exact Or.inr (Or.inl ⟨k + j, q, t, by rw [vrun_add, hk, h1], h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨k + j, by rw [vrun_add, hk, h1]⟩, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, L', k + j, by rw [vrun_add, hk, h1], h2, h3⟩))

theorem LandsV.mono {P P' : Fin m → List (Fin n) → Prop} {v : VCfg m n} {H H' : Prop}
    {B B' : Fin m → List (Fin n) → Prop} (h : LandsV M c P v H B) (hP : ∀ q W, P q W → P' q W)
    (hH : H → H') (hB : ∀ r L, B r L → B' r L) : LandsV M c P' v H' B' := by
  rcases h with h | ⟨j, q, t, h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, L', j, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j, q, t, h1, hP _ _ h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, hH h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, L', j, h1, h2, hB _ _ h3⟩))

/-- An escape with more on the right, or with the left equal up to blanks,
    is one. -/
theorem escB_mono {q : Fin m} {a a' Y : List (Fin n)} {y : Fin n} (Z : List (Fin n))
    (ha : ez a a' = true) (h : Walk.escB c.toWalk q ⟨a, y, Y⟩ = true) :
    Walk.escB c.toWalk q ⟨a', y, Y ++ Z⟩ = true := by
  simp only [Walk.escB, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · left
    simp only [Walk.esc0B, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, ez_trans h.2 ha⟩
  · exact Or.inr (Walk.tcB_ext Z ha h)

/-- What the simulation of a visit says of its run on its own. -/
def VBOK (M : TM m n) (c : Cert m n) (v : VCfg m n) : Walk.BRes m n → Prop
  | .fail => True
  | .esc => VEsc M c v
  | .halt => ∃ k, vrun M k v = .halt
  | .back r w => (∃ k, vrun M k v = .out r w) ∧ entR M r = true

theorem VBOK.pre {v v' : VCfg m n} {b : Walk.BRes m n} (k : Nat) (hk : vrun M k v = v')
    (h : VBOK M c v' b) : VBOK M c v b := by
  cases b with
  | fail => trivial
  | esc => obtain ⟨j, q, t, h1, h2⟩ := h; exact ⟨k + j, q, t, by rw [vrun_add, hk, h1], h2⟩
  | halt => obtain ⟨j, h1⟩ := h; exact ⟨k + j, by rw [vrun_add, hk, h1]⟩
  | back r w => obtain ⟨⟨j, h1⟩, h2⟩ := h; exact ⟨⟨k + j, by rw [vrun_add, hk, h1]⟩, h2⟩

/-- `Walk.bsim` is the visit run, with escapes. -/
theorem bsim_vspec : ∀ (f : Nat) (q : Fin m) (t : Tape n),
    VBOK M c (.run q t) (Walk.bsim M c.toWalk f q t)
  | 0, _, _ => trivial
  | f + 1, q, ⟨l, x, rs⟩ => by
    simp only [Walk.bsim]
    by_cases he : Walk.escB c.toWalk q ⟨l, x, rs⟩ = true
    · rw [if_pos he]
      exact ⟨0, q, _, rfl, he⟩
    · rw [if_neg he]
      cases hT : M.trans q x with
      | halt => exact ⟨1, by rw [vrun_one, vstep_halt hT]⟩
      | step w d q' =>
        cases d with
        | L =>
          exact VBOK.pre 1 (by rw [vrun_one, vstep_left hT]) (bsim_vspec f q' _)
        | R =>
          cases rs with
          | nil => exact ⟨⟨1, by rw [vrun_one, vstep_out hT]⟩, entR_of hT⟩
          | cons b r => exact VBOK.pre 1 (by rw [vrun_one, vstep_right hT]) (bsim_vspec f q' _)

/-! ## Cells -/

/-- `Extent.cell_gen` for visits run on their own: a run onto a cell holding
    `x`, with `Lb` below, ends as the cell process says, given that the
    sub-visits it makes do, or `G` holds; the sub-visits are told where in
    the run from `vt` they start. -/
theorem cell_gen (b0 : Nat) (w0 : Int) (T : Nat → Fin m → Fin n → AW n → Nat → Option Int → Bool)
    (I : List (Fin n) → Prop) (G : Prop) (P : Fin m → List (Fin n) → Prop) (vt : VCfg m n)
    (h0 : ∀ q x a g z, T 0 q x a g z = false)
    (hs : ∀ f q x a g z w q2, M.trans q x = .step w .L q2 → T (f + 1) q x a g z = true →
      has c q2 a = true ∧ ∀ r a' g' d, (some (r, a', g'), d) ∈ (get c q2 a).toList →
        T f r w a' (gadd c.cap g g') (WalkW.wadd z d) = true)
    (hsub : ∀ f q x a g z w q2 Lb, M.trans q x = .step w .L q2 → T (f + 1) q x a g z = true →
      ma c.dfa a Lb = true → GB c.cap g (ext Lb) b0 →
      WalkW.Ok (muW c.dfa c.wt (Lb.drop a.1.length)) w0 z → I Lb →
      (∃ k, vrun M k vt = .run q2 ⟨Lb.tail, Lb.headD (blank n), [w]⟩) →
      G ∨ LandsV M c P (vis q2 Lb) (CovH c q2 Lb) (fun r L' => CovB c q2 Lb r L' ∧ I L')) :
    ∀ f q x Lb, I Lb → (∃ k, vrun M k vt = .run q ⟨Lb, x, []⟩) →
      (∃ a0 g0 z0, ma c.dfa a0 Lb = true ∧ GB c.cap g0 (ext Lb) b0 ∧
        WalkW.Ok (muW c.dfa c.wt (Lb.drop a0.1.length)) w0 z0 ∧ T f q x a0 g0 z0 = true) →
      G ∨ LandsV M c P (.run q ⟨Lb, x, []⟩) (PH M c f q x Lb)
        (fun r L' => PB M c f q x Lb r L' ∧ I L'.tail)
  | 0, q, x, _, _, _, ⟨a0, g0, z0, _, _, _, h⟩ => by
    rw [h0 q x a0 g0 z0] at h; exact absurd h Bool.false_ne_true
  | f + 1, q, x, Lb, hI, ⟨kt, hkt⟩, ⟨a0, g0, z0, hm0, hg0, hz0, hT⟩ => by
    cases hT' : M.trans q x with
    | halt =>
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨1, by rw [vrun_one, vstep_halt hT']⟩,
        fun a g _ _ => ⟨none, ?_⟩⟩)))
      simp [proc, hT']
    | step w d q2 =>
      cases d with
      | R =>
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q2, w :: Lb, 1,
          by rw [vrun_one, vstep_out hT'], entR_of hT',
          ⟨fun a g b hm _ hg => ⟨consA c.dfa c.K w a, g, some (cutW c.dfa c.wt c.K w a),
            by simp [proc, hT'], ma_consA c.K w hm, hg, ?_⟩, hI⟩⟩)))
        simp only [WB, WalkW.Ok]
        rw [cut_spec c.K w hm]
        push_cast
        omega
      | L =>
        have s1 : vrun M 1 (.run q ⟨Lb, x, []⟩) = .run q2 ⟨Lb.tail, Lb.headD (blank n), [w]⟩ := by
          rw [vrun_one, vstep_left hT']
        obtain ⟨hh0, hrec⟩ := hs f q x a0 g0 z0 w q2 hT' hT
        have fa := frameApp (M := M) [w]
        rcases hsub f q x a0 g0 z0 w q2 Lb hT' hT hm0 hg0 hz0 hI ⟨kt + 1, by rw [vrun_add, hkt, s1]⟩ with
          hG | ⟨k, q', ⟨a, y, Y⟩, h1, h2⟩ | ⟨k, q', ⟨a, y, Y⟩, h1, h2⟩ | ⟨⟨k, h1⟩, hc⟩ |
            ⟨r, L1, k, h1, _, hc, hI1⟩
        · exact Or.inl hG
        · have h3 := (fa k q2 Lb.tail (Lb.headD (blank n)) []).1 q' a y Y h1
          rw [List.nil_append] at h3
          exact Or.inr (Or.inl ⟨1 + k, q', ⟨a, y, Y ++ [w]⟩, by rw [vrun_add, s1, h3], escB_mono [w] (ez_refl a) h2⟩)
        · have h3 := (fa k q2 Lb.tail (Lb.headD (blank n)) []).1 q' a y Y h1
          rw [List.nil_append] at h3
          exact Or.inr (Or.inr (Or.inl ⟨1 + k, q', ⟨a, y, Y ++ [w]⟩, by rw [vrun_add, s1, h3], h2⟩))
        · have h3 := (fa k q2 Lb.tail (Lb.headD (blank n)) []).2.1 h1
          rw [List.nil_append] at h3
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨1 + k, by rw [vrun_add, s1, h3]⟩,
            fun a g hm hrefs => ?_⟩)))
          simp only [refs, hT', Bool.and_eq_true] at hrefs
          obtain ⟨d0, hd0⟩ := hc a hrefs.1 hm
          refine ⟨none, ?_⟩
          simp only [proc, hT', List.mem_flatMap]
          exact ⟨(none, d0), hd0, List.mem_singleton_self _⟩
        · obtain ⟨j, -, h3⟩ := (fa k q2 Lb.tail (Lb.headD (blank n)) []).2.2 r L1 h1
          rw [List.nil_append] at h3
          change vrun M j _ = .run r ⟨L1, w, []⟩ at h3
          obtain ⟨A1, g1, d1, hm1, hA1, hg1, hw1⟩ := hc a0 hh0 hm0
          have ih := cell_gen b0 w0 T I G P vt h0 hs hsub f r w L1 hI1
            ⟨kt + 1 + j, by rw [vrun_add, vrun_add, hkt, s1, h3]⟩
            ⟨A1, gadd c.cap g0 g1, WalkW.wadd z0 d1, hA1, hg0.add hg1, WalkW.Ok.trans hz0 hw1,
              hrec r A1 g1 d1 hm1⟩
          rcases ih with hG | ih
          · exact Or.inl hG
          refine Or.inr (LandsV.pre (1 + j) (by rw [vrun_add, s1, h3]) (LandsV.mono ih (fun _ _ h => h) ?_ ?_))
          · intro hph a g hm hrefs
            simp only [refs, hT', Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨A', g', d', hm', hA', -, -⟩ := hc a hrefs.1 hm
            obtain ⟨d2, hd2⟩ := hph A' (gadd c.cap g g') hA' (hrefs.2 _ hm')
            refine ⟨WalkW.wadd d' d2, ?_⟩
            simp only [proc, hT', List.mem_flatMap]
            exact ⟨(some (r, A', g'), d'), hm', List.mem_map.mpr ⟨(none, d2), hd2, rfl⟩⟩
          · rintro r' L' ⟨hpb, hI'⟩
            refine ⟨fun a g b hm hrefs hg => ?_, hI'⟩
            simp only [refs, hT', Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨A', g', d', hm', hA', hg', hw'⟩ := hc a hrefs.1 hm
            obtain ⟨a'', g'', d'', hm'', hA'', hg'', hw''⟩ :=
              hpb A' (gadd c.cap g g') b hA' (hrefs.2 _ hm') (hg.add hg')
            simp only [proc, hT', List.mem_flatMap]
            exact ⟨a'', g'', WalkW.wadd d' d'', ⟨(some (r, A', g'), d'), hm',
              List.mem_map.mpr ⟨(some (r', a'', g''), d''), hm'', rfl⟩⟩, hA'', hg'',
              WalkW.Ok.trans hw' hw''⟩

end ExtentRep

end Utmost
