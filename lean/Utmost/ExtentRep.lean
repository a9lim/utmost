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
pairs of the open visits above at the same measure (`visitR_cnt`). A
sub-visit at the same measure on the visit's own pair is a nested repeat of
the visit; on a pair of `C`, the visit is bad at once; otherwise it is proved
with `C` grown by the visit's pair, and since every pair at measure `μ` has
extent at most `μ` (`0 < B`), the number of such pairs not in `C` falls
(`cnt_lt`). The predicate of badness is `Pc C`: a nested repeat, or a pair
of `C`; at the top `C` is empty.

**The decider** simulates until the run halts, escapes, meets the glider, or
reaches a configuration that `nrvB` shows to be a nested repeat within as
many visit steps as there are cells on its right (`stopR`). A nested repeat
found in `k` steps goes one cell deeper every `k` steps, each time to a
nested repeat found in `k` steps again, so after `k * k` steps it has at
least `k` cells on its right and the test sees it (`nrv_settles`).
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


/-! ## Contexts -/

/-- A word up to blanks at its end, as a list. -/
def canon (W : List (Fin n)) : List (Fin n) := W.take (ext W)

theorem canon_ez {a b : List (Fin n)} (h : ez a b = true) : canon a = canon b := by
  unfold canon
  rw [ext_ez h]
  exact take_eq_of_cells _ a b (fun i _ => (ez_iff a b).1 h i)
    (by rw [← ext_ez h]; exact ext_le_length a) (ext_le_length b)

theorem ez_of_canon {a b : List (Fin n)} (h : canon a = canon b) : ez a b = true := by
  have ha := ez_take_ext a
  have hb := ez_take_ext b
  unfold canon at h
  rw [h] at ha
  exact ez_trans (ez_symm ha) hb

theorem canon_length (W : List (Fin n)) : (canon W).length = ext W := by
  unfold canon; rw [List.length_take]; exact Nat.min_eq_left (ext_le_length W)

variable (M) in
/-- Bad for a list `C` of pairs: a nested repeat, or a pair of `C`. -/
def Pc (C : List (Fin m × List (Fin n))) (q : Fin m) (W : List (Fin n)) : Prop :=
  NRV M q W ∨ (q, canon W) ∈ C

theorem Pc_nil {C : List (Fin m × List (Fin n))} {q : Fin m} {W : List (Fin n)}
    (h : Pc M [] q W) : Pc M C q W := by
  rcases h with h | h
  · exact Or.inl h
  · simp at h

variable (M c) in
/-- The visit from `q` on `L` ends as the table says, or is bad for `C`. -/
def VisitC (C : List (Fin m × List (Fin n))) (q : Fin m) (L : List (Fin n)) : Prop :=
  LandsV M c (Pc M C) (vis q L) (CovH c q L) (CovB c q L)

/-- The words of at most `k` cells. -/
def allW : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => [] :: (allW k).flatMap fun w => (List.finRange n).map fun x => x :: w

theorem mem_allW : ∀ (k : Nat) (p : List (Fin n)), p.length ≤ k → p ∈ allW k
  | 0, [], _ => by simp [allW]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], _ => by simp [allW]
  | k + 1, x :: p, h => by
    simp only [allW, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact Or.inr ⟨p, mem_allW k p (by simp at h; omega), x, rfl⟩

variable (m) in
/-- The pairs of a state and a word of at most `μ` cells. -/
def U (μ : Nat) : List (Fin m × List (Fin n)) :=
  (List.finRange m).flatMap fun q => (allW μ).map fun p => (q, p)

/-- The pairs of `U μ` not in `C`. -/
def cnt (μ : Nat) (C : List (Fin m × List (Fin n))) : Nat :=
  ((U m μ).filter fun e => decide (e ∉ C)).length

theorem mem_U {μ : Nat} (q : Fin m) {W : List (Fin n)} (h : ext W ≤ μ) : (q, canon W) ∈ U m μ := by
  simp only [U, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨q, canon W, mem_allW μ _ (by rw [canon_length]; exact h), rfl⟩

theorem filter_le {α : Type} [BEq α] [LawfulBEq α] (e : α) (C : List α) : ∀ l : List α,
    (l.filter fun x => decide (x ∉ e :: C)).length ≤ (l.filter fun x => decide (x ∉ C)).length
  | [] => Nat.le_refl _
  | a :: l => by
    have ih := filter_le e C l
    by_cases h1 : a ∈ C
    · have h2 : a ∈ e :: C := List.mem_cons_of_mem e h1
      simp only [List.filter_cons, h1, h2, not_true_eq_false, decide_false, Bool.false_eq_true,
        if_false]
      exact ih
    · by_cases h2 : a ∈ e :: C
      · simp only [List.filter_cons, h1, h2, not_true_eq_false, not_false_eq_true, decide_false,
          decide_true, Bool.false_eq_true, if_false, if_true, List.length_cons]
        omega
      · simp only [List.filter_cons, h1, h2, not_false_eq_true, decide_true, if_true,
          List.length_cons]
        omega

theorem filter_lt {α : Type} [BEq α] [LawfulBEq α] {e : α} {C : List α} (hC : e ∉ C) : ∀ l : List α,
    e ∈ l → (l.filter fun x => decide (x ∉ e :: C)).length < (l.filter fun x => decide (x ∉ C)).length
  | [], h => by simp at h
  | a :: l, hmem => by
    have hle := filter_le e C l
    by_cases h2' : (a == e) = true
    · have h2 := eq_of_beq h2'
      subst h2
      simp only [List.filter_cons, List.mem_cons_self, hC, not_true_eq_false, not_false_eq_true,
        decide_false, decide_true, Bool.false_eq_true, if_false, if_true, List.length_cons]
      omega
    · have h2 : a ≠ e := fun h => h2' (beq_iff_eq.2 h)
      have hmem' : e ∈ l := (List.mem_cons.1 hmem).resolve_left (Ne.symm h2)
      have ih := filter_lt hC l hmem'
      by_cases h1 : a ∈ C
      · have h3 : a ∈ e :: C := List.mem_cons_of_mem e h1
        simp only [List.filter_cons, h1, h3, not_true_eq_false, decide_false, Bool.false_eq_true,
          if_false]
        exact ih
      · have h3 : a ∉ e :: C := by simp [h1, h2]
        simp only [List.filter_cons, h1, h3, not_false_eq_true, decide_true, if_true,
          List.length_cons]
        omega

omit [NeZero n] in
theorem cnt_lt {μ : Nat} {e : Fin m × List (Fin n)} {C : List (Fin m × List (Fin n))}
    (hU : e ∈ U m μ) (hC : e ∉ C) : cnt μ (e :: C) < cnt μ C := by
  unfold cnt; exact filter_lt hC _ hU

theorem ext_le_mu (hB : 0 < c.B) (q : Fin m) (L : List (Fin n)) : ext L ≤ mu c q L := by
  unfold mu
  have : ext L ≤ ext L * c.B := Nat.le_mul_of_pos_right _ hB
  omega

/-- Bad for `C` grown by the visit's own pair, from a sub-visit started in
    the visit's run: the visit is bad for `C` (its own pair one cell deeper
    is a nested repeat), or the sub-visit is. -/
theorem lift_ctx {C : List (Fin m × List (Fin n))} {q q2 : Fin m} {L Lb : List (Fin n)} {w : Fin n}
    {H : Prop} {B : Fin m → List (Fin n) → Prop}
    (hreach : ∃ k, vrun M k (vis q L) = .run q2 ⟨Lb.tail, Lb.headD (blank n), [w]⟩)
    (h : LandsV M c (Pc M ((q, canon L) :: C)) (vis q2 Lb) H B) :
    Bad M (Pc M C) (vis q L) ∨ LandsV M c (Pc M C) (vis q2 Lb) H B := by
  obtain ⟨k0, hk0⟩ := hreach
  rcases h with h | ⟨k, q', ⟨a, y, Y⟩, h1, h2⟩ | h | h
  · exact Or.inr (Or.inl h)
  · rcases h2 with h2 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨k, q', _, h1, Or.inl h2⟩))
    · rcases List.mem_cons.1 h2 with h3 | h3
      · simp only [Prod.mk.injEq] at h3
        obtain ⟨rfl, h3⟩ := h3
        have h4 := (frameApp (M := M) [w] k q2 Lb.tail (Lb.headD (blank n)) []).1 q' a y Y h1
        rw [List.nil_append] at h4
        refine Or.inl ⟨0, q', ⟨L.tail, L.headD (blank n), []⟩, rfl,
          Or.inl ⟨k0 + k, a, y, Y ++ [w], ?_, by simp, ?_⟩⟩
        · show vrun M (k0 + k) (vis q' L) = _
          rw [vrun_add, hk0]; exact h4
        · exact ez_trans (ez_symm (ez_headD_tail L)) (ez_of_canon h3.symm)
      · exact Or.inr (Or.inr (Or.inl ⟨k, q', _, h1, Or.inr h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## Visits -/

/-- Visits on the blank word end as the table says: by the kernel's
    simulation. -/
theorem blank_visit (h : checkL M c = true) {q : Fin m} (hq : entL M q = true)
    {L : List (Fin n)} (hL : ext L = 0) (P : Fin m → List (Fin n) → Prop) :
    LandsV M c P (vis q L) (CovH c q L) (CovB c q L) := by
  have hb := List.all_eq_true.mp (checkL_spec h).blank q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at hb
  have hez : ez [] L = true := ez_nil_of_ext hL
  have hspec := bsim_vspec (M := M) (c := c) c.bfuel q ⟨[], blank n, []⟩
  have hl : ez [] L.tail = true := Walk.ez_nil_tail hez
  have hh : L.headD (blank n) = blank n := by rw [headD_eq_cell]; exact ez_nil hez 0
  have fe := fun k => frameEz (M := M) k q [] L.tail (blank n) [] hl
  have hvis : vis q L = .run q ⟨L.tail, blank n, []⟩ := by unfold vis; rw [hh]
  rw [hvis]
  have hma : ∀ A : AW n, ma c.dfa A [] = ma c.dfa A L := fun A => ma_ez hez
  unfold blankAt at hb
  generalize Walk.bsim M c.toWalk c.bfuel q ⟨[], blank n, []⟩ = b at hb hspec
  cases b with
  | fail => exact absurd hb Bool.false_ne_true
  | esc =>
    obtain ⟨k, q', ⟨a, y, Y⟩, h1, h2⟩ := hspec
    obtain ⟨a', ha', h3⟩ := (fe k).1 q' a y Y h1
    have h4 := escB_mono [] ha' h2
    rw [List.append_nil] at h4
    exact Or.inl ⟨k, q', _, h3, h4⟩
  | halt =>
    obtain ⟨k, hk⟩ := hspec
    refine Or.inr (Or.inr (Or.inl ⟨⟨k, (fe k).2.1 hk⟩, fun A hA hm => ?_⟩))
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h1
    obtain ⟨d', hd', -⟩ := memW_spec c h1
    exact ⟨d', hd'⟩
  | back r w =>
    obtain ⟨⟨k, hk⟩, hent⟩ := hspec
    obtain ⟨w', hw, hk'⟩ := (fe k).2.2 r w hk
    refine Or.inr (Or.inr (Or.inr ⟨r, w', k, hk', hent, fun A hA hm => ?_⟩))
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
      List.any_eq_true] at h1
    obtain ⟨⟨o, d⟩, ho, h2⟩ := h1
    dsimp only at h2
    match o, ho, h2 with
    | some (r', a, g), ho, h2 =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := h2
      refine ⟨a, g, d, ho, by rw [← ma_ez hw]; exact h3, fun hg => ?_, ?_⟩
      · rw [← ext_ez hw, hL]
        omega
      · have h6 := WalkW.ok_of_okB h5
        have h7 : ext (L.drop e.2.1.1.length) = 0 := by
          rcases Nat.eq_zero_or_pos (ext (L.drop e.2.1.1.length)) with h | h
          · exact h
          · have := ext_drop_pos.1 h; omega
        unfold WB
        rw [← muW_drop_ez hw, muW_of_ext h7]
        exact h6

/-- Visits on a word `p` describes up to blanks end as the table says, when
    `simAt` passes on `p`: by the kernel's simulation. -/
theorem word_visit {q : Fin m} {p L : List (Fin n)} (hez : ez p L = true)
    (hb : simAt M c q p = true) (P : Fin m → List (Fin n) → Prop) :
    LandsV M c P (vis q L) (CovH c q L) (CovB c q L) := by
  have hspec := bsim_vspec (M := M) (c := c) c.bfuel q ⟨p.tail, p.headD (blank n), []⟩
  have hh : L.headD (blank n) = p.headD (blank n) := by
    rw [headD_eq_cell, headD_eq_cell, ez_head hez]
  have fe := fun k => frameEz (M := M) k q p.tail L.tail (p.headD (blank n)) [] (ez_tail hez)
  have hvis : vis q L = .run q ⟨L.tail, p.headD (blank n), []⟩ := by unfold vis; rw [hh]
  rw [hvis]
  have hma : ∀ A : AW n, ma c.dfa A p = ma c.dfa A L := fun A => ma_ez hez
  unfold simAt at hb
  generalize Walk.bsim M c.toWalk c.bfuel q ⟨p.tail, p.headD (blank n), []⟩ = b at hb hspec
  cases b with
  | fail => exact absurd hb Bool.false_ne_true
  | esc =>
    obtain ⟨k, q', ⟨a, y, Y⟩, h1, h2⟩ := hspec
    obtain ⟨a', ha', h3⟩ := (fe k).1 q' a y Y h1
    have h4 := escB_mono [] ha' h2
    rw [List.append_nil] at h4
    exact Or.inl ⟨k, q', _, h3, h4⟩
  | halt =>
    obtain ⟨k, hk⟩ := hspec
    refine Or.inr (Or.inr (Or.inl ⟨⟨k, (fe k).2.1 hk⟩, fun A hA hm => ?_⟩))
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h1
    obtain ⟨d', hd', -⟩ := memW_spec c h1
    exact ⟨d', hd'⟩
  | back r w =>
    obtain ⟨⟨k, hk⟩, hent⟩ := hspec
    obtain ⟨w', hw, hk'⟩ := (fe k).2.2 r w hk
    refine Or.inr (Or.inr (Or.inr ⟨r, w', k, hk', hent, fun A hA hm => ?_⟩))
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
      List.any_eq_true] at h1
    obtain ⟨⟨o, d⟩, ho, h2⟩ := h1
    dsimp only at h2
    match o, ho, h2 with
    | some (r', a, g), ho, h2 =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := h2
      refine ⟨a, g, d, ho, by rw [← ma_ez hw]; exact h3, fun hg => ?_, ?_⟩
      · rw [← ext_ez hw, ← ext_ez hez]
        omega
      · have h6 := WalkW.ok_of_okB h5
        unfold WB
        rw [← muW_drop_ez hw, ← muW_drop_ez hez]
        exact h6

/-- A visit on a tail whose full key is simulated ends as the table says. -/
theorem sim_case (h : checkL M c = true) {q : Fin m} (hq : entL M q = true) {L : List (Fin n)}
    (hL : 0 < ext L) (hR : inR c (c.dfa.cls L) = true)
    (hs : isSimA c (full c.dfa c.K L) = true) (P : Fin m → List (Fin n) → Prop) :
    LandsV M c P (vis q L) (CovH c q L) (CovB c q L) := by
  have hv := List.all_eq_true.mp (checkL_spec h).v q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at hv
  have hc0 : c.dfa.cls L ≠ 0 := DFA.cls_pos.2 hL
  have hv2 := List.all_eq_true.mp hv (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt L))
  simp only [hc0, hR, decide_false, Bool.not_true, Bool.false_or] at hv2
  have hk : keyV M c q (full c.dfa c.K L) = true :=
    allRef_spec c.K [] L (c.dfa.cls L) (by simp) (by simp [pre]) (by simp) hc0 hv2
  have hf := ma_full (D := c.dfa) c.K L
  unfold keyV at hk
  rw [hs] at hk
  generalize full c.dfa c.K L = F at hf hs hk
  obtain ⟨p, e⟩ := F
  simp only [isSimA, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨he, -⟩ := hs
  subst he
  exact word_visit hf hk P

theorem trefs_step {k v l : Nat} {mf : Int} {f : Nat} {q : Fin m} {x : Fin n} {a : AW n}
    {g : Nat} {z : Option Int} {w : Fin n} {q2 : Fin m} (hT : M.trans q x = .step w .L q2)
    (h : trefs M c k v l mf (f + 1) q x a g z = true) :
    has c q2 a = true ∧ inR c (clsA c.dfa a) = true ∧
      refine c.dfa c.K (edgeOK c k v l q2 g (wdl c a mf z)) a = true ∧
      ∀ r a' g' d, (some (r, a', g'), d) ∈ (get c q2 a).toList →
        trefs M c k v l mf f r w a' (gadd c.cap g g') (WalkW.wadd z d) = true := by
  simp only [trefs, hT, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun r a' g' d hm => h.2 _ hm⟩

/-- A sub-visit that the check lets through is in a lower stratum, on a
    lighter word, or in the same or a lower stratum with a measure no
    larger. -/
theorem edge_cases {k v l g : Nat} {q2 : Fin m} {L Lb : List (Fin n)} {a : AW n}
    {dl : Option Int} (hl : l ≤ ext L) (hL : 0 < ext L) (hb : isSimA c (full c.dfa c.K Lb) = false)
    (hm : ma c.dfa a Lb = true) (hg : GB c.cap g (ext Lb) (ext L.tail))
    (hd : WalkW.Ok (muW c.dfa c.wt Lb) (muW c.dfa c.wt L) dl)
    (hr : refine c.dfa c.K (edgeOK c k v l q2 g dl) a = true) :
    rkAt c q2 (full c.dfa c.K Lb) < k ∨
      (rkAt c q2 (full c.dfa c.K Lb) ≤ k ∧ wm c Lb < wm c L) ∨
      (rkAt c q2 (full c.dfa c.K Lb) ≤ k ∧ wm c Lb ≤ wm c L ∧ mu c q2 Lb ≤ ext L * c.B + v) := by
  have he := refine_spec hm hr
  simp only [edgeOK, muOK, hb, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at he
  rcases he with hlt | ⟨hle, ⟨hv, hw⟩ | ⟨hw, he⟩⟩
  · exact Or.inl hlt
  · have h1 := WalkW.Ok.mono hd hw
    simp only [WalkW.Ok] at h1
    refine Or.inr (Or.inl ⟨hle, ?_⟩)
    simp only [wm, hv, if_true]
    omega
  refine Or.inr (Or.inr ⟨hle, ?_, ?_⟩)
  · unfold wm
    cases hv : c.wv
    · exact Nat.le_refl _
    · rw [hv] at hw
      have h1 := WalkW.Ok.mono hd (by simpa using hw)
      simp only [WalkW.Ok] at h1
      simp only [if_true]
      omega
  unfold mu
  rcases he with ⟨hg1, h2⟩ | ⟨hx, h2⟩
  · have h3 := hg hg1
    have h4 : ext Lb * c.B ≤ (ext L.tail + g) * c.B := Nat.mul_le_mul_right _ h3
    rw [Nat.add_mul] at h4
    have h5 : ext L * c.B = ext L.tail * c.B + c.B := by
      rw [ext_tail_pos hL, Nat.add_mul, Nat.one_mul]
    omega
  · have hf := ma_full (D := c.dfa) c.K Lb
    generalize full c.dfa c.K Lb = f at hf hx h2
    obtain ⟨p, e⟩ := f
    simp only at hx h2
    subst hx
    rw [ext_of_ma_zero hf]
    have h4 : l * c.B ≤ ext L * c.B := Nat.mul_le_mul_right _ hl
    omega

/-- The visit on a tail from a key the table has comes back with a tail. -/
theorem back_inR (h : checkL M c = true) {q : Fin m} {a A' : AW n} {g : Nat} {r : Fin m}
    {d : Option Int} (ha : has c q a = true) (hR : inR c (clsA c.dfa a) = true)
    (ho : (some (r, A', g), d) ∈ (get c q a).toList) : inR c (clsA c.dfa A') = true := by
  obtain ⟨e, he, rfl, rfl, hg⟩ := has_spec c ha
  have hc := List.all_eq_true.mp (checkL_spec h).closed e he
  simp only [hR, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  rw [hg] at ho
  exact hc _ ho

/-- How the visit from `q` on a nonblank word `L` ends, from the cell process
    of its first cell, given that the table covers it at `L`. -/
theorem cover (h : checkL M c = true) {q : Fin m} {L : List (Fin n)} (hL : 0 < ext L)
    {P : Fin m → List (Fin n) → Prop} {I : List (Fin n) → Prop}
    (hc : LandsV M c P (.run q ⟨L.tail, cell L 0, []⟩) (PH M c c.fuel q (cell L 0) L.tail)
      (fun r L' => PB M c c.fuel q (cell L 0) L.tail r L' ∧ I L'.tail)) :
    LandsV M c P (vis q L) (CovH c q L) (fun r L' => CovB c q L r L' ∧ I L'.tail) := by
  have hs := checkL_spec h
  have hvis : vis q L = .run q ⟨L.tail, cell L 0, []⟩ := by unfold vis; rw [headD_eq_cell]
  rw [hvis]
  refine LandsV.mono hc (fun _ _ h => h) (fun hph A hA hm => ?_) (fun r L' hpb => ⟨fun A hA hm => ?_, hpb.2⟩)
  · obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have hk := List.all_eq_true.mp hs.table e he
    simp only [keyOK, isBlankA_false hm hL, Bool.false_or, List.all_eq_true,
      Bool.and_eq_true] at hk
    obtain ⟨a1, hmem1, hm1⟩ := headsA_spec hm
    have hk1 := hk _ hmem1
    obtain ⟨d, hd⟩ := hph a1 0 hm1 hk1.1
    obtain ⟨d', hd', -⟩ := memW_spec c (hk1.2 _ hd)
    exact ⟨d', by simpa [wgrow] using hd'⟩
  · obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have hk := List.all_eq_true.mp hs.table e he
    simp only [keyOK, isBlankA_false hm hL, Bool.false_or, List.all_eq_true,
      Bool.and_eq_true] at hk
    obtain ⟨a1, hmem1, hm1⟩ := headsA_spec hm
    have hk1 := hk _ hmem1
    obtain ⟨a', g', d, hmp, hma', hg', hw'⟩ := hpb.1 a1 0 (ext L.tail) hm1 hk1.1 GB.zero
    obtain ⟨d', hd', hle⟩ := memW_spec c (hk1.2 _ hmp)
    refine ⟨a', _, d', hd', hma', wgrow_GB hm hm1 hma' hg', ?_⟩
    rcases hle with hn | hle
    · exact absurd hn (by simp [wgrow])
    · have hs' := hw_spec (W := c.wt) hmem1 hm1
      unfold WB at hw' ⊢
      rw [hs'] at hw'
      exact (WalkW.Ok.shift _ hw').mono hle


/-! ## The induction -/

/-- Every visit on a tail of stratum at most `ρ`, weight at most `ω` and
    measure `μ` ends as the table says or is bad for `C`, given that those of
    lower strata, weights or measures end as the table says or reach a nested
    repeat: by induction on the pairs at measure `μ` outside `C`. A sub-visit
    at the same measure is proved with the visit's own pair added to `C`. -/
theorem visitR_cnt (h : checkL M c = true) (ρ ω μ : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitC M c [] q L)
    (ihw : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L < ω → VisitC M c [] q L)
    (ihm : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L ≤ ω → mu c q L < μ → VisitC M c [] q L) :
    ∀ N C q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L ≤ ω → mu c q L = μ → cnt μ C < N →
      VisitC M c C q L
  | 0, _, _, _, _, _, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, C, q, L, hq, hR, hρ, hω, hμ, hN => by
    by_cases hL0 : ext L = 0
    · exact blank_visit h hq hL0 _
    have hL : 0 < ext L := by omega
    have hs := checkL_spec h
    by_cases hC : (q, canon L) ∈ C
    · refine Or.inr (Or.inl ⟨0, q, ⟨L.tail, L.headD (blank n), []⟩, rfl, Or.inr ?_⟩)
      show (q, canon (L.headD (blank n) :: L.tail)) ∈ C
      rw [← canon_ez (ez_headD_tail L)]; exact hC
    have hU : (q, canon L) ∈ U m μ := mem_U q (by rw [← hμ]; exact ext_le_mu hs.B q L)
    have hv := List.all_eq_true.mp hs.v q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or] at hv
    have hc0 : c.dfa.cls L ≠ 0 := DFA.cls_pos.2 hL
    have hv2 := List.all_eq_true.mp hv (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt L))
    simp only [hc0, hR, decide_false, Bool.not_true, Bool.false_or] at hv2
    have hkv : keyV M c q (full c.dfa c.K L) = true :=
      allRef_spec c.K [] L (c.dfa.cls L) (by simp) (by simp [pre]) (by simp) hc0 hv2
    by_cases hsim : isSimA c (full c.dfa c.K L) = true
    · exact sim_case h hq hL hR hsim _
    have hk : keyT M c q (full c.dfa c.K L) = true := by
      unfold keyV at hkv
      rw [Bool.eq_false_iff.mpr hsim] at hkv
      exact hkv
    obtain ⟨a0, hmem, hm0⟩ := headsA_spec (ma_full (D := c.dfa) c.K L)
    have ht := List.all_eq_true.mp hk _ hmem
    simp only at ht
    have hmL : (muW c.dfa c.wt L : Int) = (muFrom c.dfa c.wt (full c.dfa c.K L).1 (full c.dfa c.K L).2 : Int) +
        (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length) : Int) := by
      exact_mod_cast muW_ma (W := c.wt) (ma_full (D := c.dfa) c.K L)
    have hz0 : WalkW.Ok (muW c.dfa c.wt (L.tail.drop a0.1.length))
        (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length))
        (some (hw c.wt (full c.dfa c.K L) (cell L 0) a0)) := by
      simp only [WalkW.Ok]
      rw [hw_spec (W := c.wt) hmem hm0]
      exact Int.le_refl _
    have hvis : vis q L = .run q ⟨L.tail, cell L 0, []⟩ := by unfold vis; rw [headD_eq_cell]
    have hc := cell_gen (ext L.tail) (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length))
      (trefs M c (rkAt c q (full c.dfa c.K L)) (potAt c q (full c.dfa c.K L)) (lo (full c.dfa c.K L))
        (muFrom c.dfa c.wt (full c.dfa c.K L).1 (full c.dfa c.K L).2))
      (fun _ => True) (Bad M (Pc M C) (vis q L)) (Pc M C) (vis q L)
      (fun _ _ _ _ _ => rfl)
      (fun f q x a g z w q2 hT h => let t := trefs_step hT h; ⟨t.1, t.2.2.2⟩)
      (fun f q' x a g z w q2 Lb hT ht hm hg hz _ hreach => by
        have lift : LandsV M c (Pc M C) (vis q2 Lb) (CovH c q2 Lb) (CovB c q2 Lb) →
            Bad M (Pc M C) (vis q L) ∨ LandsV M c (Pc M C) (vis q2 Lb) (CovH c q2 Lb)
              (fun r L' => CovB c q2 Lb r L' ∧ True) :=
          fun h' => Or.inr (h'.mono (fun _ _ h => h) id fun _ _ h => ⟨h, trivial⟩)
        have nil : VisitC M c [] q2 Lb →
            LandsV M c (Pc M C) (vis q2 Lb) (CovH c q2 Lb) (CovB c q2 Lb) :=
          fun h' => h'.mono (fun _ _ h => Pc_nil h) id fun _ _ h => h
        by_cases hLb : ext Lb = 0
        · exact lift (blank_visit h (entL_of hT) hLb _)
        have hRb := inR_cls hm (trefs_step hT ht).2.1
        by_cases hsb : isSimA c (full c.dfa c.K Lb) = true
        · exact lift (sim_case h (entL_of hT) (by omega) hRb hsb _)
        have hd := wdl_spec hm hz hmL
        rcases edge_cases (lo_le (ma_full (D := c.dfa) c.K L)) hL (Bool.eq_false_iff.mpr hsb) hm hg hd
            (trefs_step hT ht).2.2.1 with hlt | ⟨hle, hwm⟩ | ⟨hle, hwm, hmu⟩
        · exact lift (nil (ih q2 Lb (entL_of hT) hRb (by omega)))
        · exact lift (nil (ihw q2 Lb (entL_of hT) hRb (by omega) (by omega)))
        · have hmu' : mu c q2 Lb ≤ μ := by rw [← hμ]; exact hmu
          rcases Nat.lt_or_ge (mu c q2 Lb) μ with hlt | hge
          · exact lift (nil (ihm q2 Lb (entL_of hT) hRb (by omega) (by omega) hlt))
          · have hcnt := cnt_lt (μ := μ) hU hC
            have h2 := visitR_cnt h ρ ω μ ih ihw ihm N ((q, canon L) :: C) q2 Lb (entL_of hT) hRb
              (by omega) (by omega) (by omega) (by omega)
            rcases lift_ctx hreach h2 with hb | h3
            · exact Or.inl hb
            · exact lift h3)
      c.fuel q (cell L 0) L.tail trivial ⟨0, by rw [hvis]; rfl⟩
      ⟨a0, 0, some (hw c.wt (full c.dfa c.K L) (cell L 0) a0), hm0, GB.zero, hz0, ht⟩
    rcases hc with hb | hc
    · exact Or.inr (Or.inl hb)
    · exact (cover (I := fun _ => True) h hL hc).mono (fun _ _ h => h) id fun r L' h => h.1

/-- Every visit on a tail of stratum at most `ρ` and weight at most `ω` ends
    as the table says or reaches a nested repeat, given that those of lower
    strata or weights do: by induction on the measure. -/
theorem visitRmu (h : checkL M c = true) (ρ ω : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitC M c [] q L)
    (ihw : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L < ω → VisitC M c [] q L) :
    ∀ N q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L ≤ ω → mu c q L < N → VisitC M c [] q L
  | 0, _, _, _, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, q, L, hq, hR, hρ, hω, hN =>
    visitR_cnt h ρ ω (mu c q L) ih ihw
      (fun q' L' a b c' d hlt => visitRmu h ρ ω ih ihw N q' L' a b c' d (by omega))
      _ [] q L hq hR hρ hω rfl (Nat.lt_succ_self _)

theorem visitRW (h : checkL M c = true) (ρ : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitC M c [] q L) :
    ∀ ω q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L < ω → VisitC M c [] q L
  | 0, _, _, _, _, _, hω => absurd hω (Nat.not_lt_zero _)
  | ω + 1, q, L, hq, hR, hρ, hω =>
    visitRmu h ρ ω ih (visitRW h ρ ih ω) _ q L hq hR hρ (by omega) (Nat.lt_succ_self _)

theorem visitR (h : checkL M c = true) : ∀ ρ q L, entL M q = true → inR c (c.dfa.cls L) = true →
    rkAt c q (full c.dfa c.K L) < ρ → VisitC M c [] q L
  | 0, _, _, _, _, hρ => absurd hρ (Nat.not_lt_zero _)
  | ρ + 1, q, L, hq, hR, hρ =>
    visitRW h ρ (visitR h ρ) _ q L hq hR (by omega) (Nat.lt_succ_self _)

variable (M c) in
/-- The visit from `q` on `L` ends as the table says, leaving a word with no
    more cells before its tail, or reaches a nested repeat. -/
def VisitV (q : Fin m) (L : List (Fin n)) : Prop :=
  LandsV M c (Pc M []) (vis q L) (CovH c q L) (fun r L' => CovB c q L r L' ∧ vlen c L' ≤ vlen c L)

theorem sub_vlen (h : checkL M c = true) {j : Nat}
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = false → vlen c L ≤ j → VisitV M c q L)
    {q2 : Fin m} {a : AW n} {Lb : List (Fin n)} (hq : entL M q2 = true) (ha : has c q2 a = true)
    (hm : ma c.dfa a Lb = true) (hj : vlen c Lb ≤ j) : VisitV M c q2 Lb := by
  cases hR : inR c (c.dfa.cls Lb)
  · exact ih q2 Lb hq hR hj
  · refine (visitR h _ q2 Lb hq hR (Nat.lt_succ_self _)).mono (fun _ _ h => h) id fun r L' hb => ⟨hb, ?_⟩
    obtain ⟨A', g, d, ho, hA', -, -⟩ := hb a ha hm
    rw [cls_ma hm] at hR
    rw [vlen_of_inR (inR_cls hA' (back_inR h ha hR ho))]
    exact Nat.zero_le _

theorem visitV (h : checkL M c = true) : ∀ j q L, entL M q = true → inR c (c.dfa.cls L) = false →
    vlen c L ≤ j → VisitV M c q L
  | j, q, L, hq, hR, hj => by
    have hv := vlen_of_not_inR hR
    have hL : 0 < ext L := by
      have : c.dfa.cls L ≠ 0 := fun h0 => by rw [h0, inR_zero] at hR; exact absurd hR (by decide)
      exact DFA.cls_pos.1 this
    have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (checkL_spec h).proc q
      (List.mem_finRange q)) (cell L 0) (List.mem_finRange _)) (c.dfa.cls L.tail)
      (List.mem_range.mpr (DFA.cls_lt _))
    have hvis : vis q L = .run q ⟨L.tail, cell L 0, []⟩ := by unfold vis; rw [headD_eq_cell]
    have hc := cell_gen (ext L.tail) 0 (fun f q x a _ _ => refs M c f q x a)
      (fun Lb => vlen c Lb ≤ vlen c L.tail) False (Pc M []) (vis q L)
      (fun _ _ _ _ _ => rfl)
      (fun f q x a g z w q2 hT h => refs_step hT h)
      (fun f q' x a g z w q2 Lb hT hr hm _ _ hI _ => by
        cases j with
        | zero => exfalso; omega
        | succ j =>
          exact Or.inr ((sub_vlen h (visitV h j) (entL_of hT) (refs_step hT hr).1 hm (by omega)).mono
            (fun _ _ h => h) id fun r L' hb => ⟨hb.1, Nat.le_trans hb.2 hI⟩))
      c.fuel q (cell L 0) L.tail (Nat.le_refl _) ⟨0, by rw [hvis]; rfl⟩
      ⟨([], c.dfa.cls L.tail), 0, none, ma_nil_cls _, GB.zero, trivial, hp⟩
    rcases hc with hf | hc
    · exact hf.elim
    refine (cover (I := fun Lb => vlen c Lb ≤ vlen c L.tail) h hL hc).mono (fun _ _ h => h) id
      fun r L' hb => ⟨hb.1, ?_⟩
    have := vlen_le_tail (c := c) L'
    omega

theorem visit (h : checkL M c = true) {q : Fin m} (hq : entL M q = true) (L : List (Fin n)) :
    VisitC M c [] q L := by
  cases hR : inR c (c.dfa.cls L)
  · exact (visitV h _ q L hq hR (Nat.le_refl _)).mono (fun _ _ h => h) id fun r L' h => h.1
  · exact visitR h _ q L hq hR (Nat.lt_succ_self _)

/-- A visit run onto any cell, with any word on its left, ends as the cell
    process says, or reaches a nested repeat. -/
theorem cellV (h : checkL M c = true) (q : Fin m) (x : Fin n) (L : List (Fin n)) :
    LandsV M c (Pc M []) (.run q ⟨L, x, []⟩) (PH M c c.fuel q x L) (PB M c c.fuel q x L) := by
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (checkL_spec h).proc q
    (List.mem_finRange q)) x (List.mem_finRange x)) (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt _))
  rcases cell_gen (ext L) 0 (fun f q x a _ _ => refs M c f q x a) (fun _ => True) False (Pc M [])
    (.run q ⟨L, x, []⟩)
    (fun _ _ _ _ _ => rfl)
    (fun f q x a g z w q2 hT h => refs_step hT h)
    (fun f q x a g z w q2 Lb hT _ _ _ _ _ _ =>
      Or.inr ((visit h (entL_of hT) Lb).mono (fun _ _ h => h) id fun r L' h => ⟨h, trivial⟩))
    c.fuel q x L trivial ⟨0, rfl⟩ ⟨([], c.dfa.cls L), 0, none, ma_nil_cls _, GB.zero, trivial, hp⟩
    with hf | hc
  · exact hf.elim
  · exact hc.mono (fun _ _ h => h) id fun r L' h => h.1


/-! ## Nested repeats are reached -/

/-- `nrvB` at the witness's own step count. -/
theorem nrvB_of {q : Fin m} {W l : List (Fin n)} {x : Fin n} {X : List (Fin n)} {k : Nat}
    (hk : vrun M k (vis q W) = .run q ⟨l, x, X⟩) (hX : X ≠ []) (hez : ez W (x :: l) = true) :
    nrvB M q W k = true := by
  unfold nrvB
  rw [hk]
  simp only [decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  exact ⟨hX, hez⟩

/-- A nested repeat replays on any word equal to it up to blanks. -/
theorem nrv_replay {q : Fin m} {W l : List (Fin n)} {x : Fin n} {X : List (Fin n)} {k : Nat}
    (hk : vrun M k (vis q W) = .run q ⟨l, x, X⟩) (hez : ez W (x :: l) = true)
    {l' : List (Fin n)} {x' : Fin n} (h' : ez W (x' :: l') = true) :
    ∃ a', ez (x' :: l') (x :: a') = true ∧ vrun M k (.run q ⟨l', x', []⟩) = .run q ⟨a', x, X⟩ := by
  have hx : W.headD (blank n) = x' := by
    rw [headD_eq_cell]; exact ez_head h'
  have hl : ez W.tail l' = true := ez_tail h'
  obtain ⟨a', ha', h1⟩ := (frameEz (M := M) k q W.tail l' (W.headD (blank n)) [] hl).1 q l x X hk
  rw [hx] at h1
  exact ⟨a', ez_trans (ez_trans (ez_symm h') hez) (ez_cons x ha'), h1⟩

/-- From a nested repeat the run goes one cell deeper every `k` steps. -/
theorem nrv_deep {q : Fin m} {W l : List (Fin n)} {x : Fin n} {X : List (Fin n)} {k : Nat}
    (hk : vrun M k (vis q W) = .run q ⟨l, x, X⟩) (hX : X ≠ []) (hez : ez W (x :: l) = true)
    (R : List (Fin n)) : ∀ j, ∃ l' x' Y, run M (j * k) (.running q ⟨W.tail, W.headD (blank n), R⟩) =
      .running q ⟨l', x', Y ++ R⟩ ∧ j ≤ Y.length ∧ ez W (x' :: l') = true
  | 0 => ⟨W.tail, W.headD (blank n), [], by simp [run], Nat.le_refl _, ez_headD_tail W⟩
  | j + 1 => by
    obtain ⟨l', x', Y, h1, h2, h3⟩ := nrv_deep hk hX hez R j
    obtain ⟨a', ha', h4⟩ := nrv_replay hk hez h3
    have h5 := (frameR (M := M) (Y ++ R) k q l' x' []).1 q a' x X h4
    rw [List.nil_append] at h5
    refine ⟨a', x, X ++ Y, ?_, ?_, ez_trans h3 ha'⟩
    · rw [Nat.succ_mul, run_add, h1, h5, List.append_assoc]
    · have : X.length ≠ 0 := fun h0 => hX (List.eq_nil_of_length_eq_zero h0)
      rw [List.length_append]; omega

variable (M c) in
/-- Where the decider stops: an escape or the glider, or a nested repeat
    found within as many steps as there are cells on the right. -/
def stopR (q : Fin m) (t : Tape n) : Bool :=
  stopB c q t || (List.range (t.right.length + 1)).any (nrvB M q (t.head :: t.left))

variable (M c) in
/-- The run from `s` halts, escapes, meets the glider or finds a nested
    repeat. -/
abbrev Settles (s : Config m n) : Prop := Rank.Reaches M (stopAt (stopR M c)) s

/-- A run from a nested repeat finds it: after `k * k` steps it is `k`
    cells deeper. -/
theorem nrv_settles {q : Fin m} {W : List (Fin n)} (h : NRV M q W) (R : List (Fin n)) :
    Settles M c (.running q ⟨W.tail, W.headD (blank n), R⟩) := by
  obtain ⟨k, l, x, X, hk, hX, hez⟩ := h
  obtain ⟨l', x', Y, h1, h2, h3⟩ := nrv_deep hk hX hez R k
  obtain ⟨a', ha', h4⟩ := nrv_replay hk hez h3
  refine ⟨k * k, ?_⟩
  rw [h1]
  show stopR M c q _ = true
  simp only [stopR, Bool.or_eq_true, List.any_eq_true, List.mem_range]
  refine Or.inr ⟨k, ?_, nrvB_of h4 hX ha'⟩
  rw [List.length_append]; omega

variable (M c) in
/-- The run escapes or reaches a nested repeat. -/
def Doom (s : Config m n) : Prop :=
  ∃ k q' t', run M k s = .running q' t' ∧
    (Walk.escB c.toWalk q' t' = true ∨ NRV M q' (t'.head :: t'.left))

theorem doom_settles {s : Config m n} (h : Doom M c s) : Settles M c s := by
  obtain ⟨k, q', ⟨a, y, Y⟩, h1, h2 | h2⟩ := h
  · exact ⟨k, by rw [h1]; simp [stopAt, stopR, stopB, h2]⟩
  · exact Rank.reaches_of_reaches ⟨k, h1⟩ (nrv_settles h2 Y)

theorem doom_not_halts (h : checkL M c = true) {s : Config m n} (hd : Doom M c s) : ¬ Halts M s := by
  obtain ⟨k, q', ⟨a, y, Y⟩, h1, h2⟩ := hd
  intro hh
  have h3 := halts_of_halts_run M k s hh
  rw [h1] at h3
  rcases h2 with h2 | h2
  · exact Walk.esc_not_halts (checkL_spec h).esc q' _ h2 h3
  · exact nrv_not_halts h2 Y h3

variable (M c) in
/-- How a run onto a cell, with `R` on its right, ends: it escapes or reaches
    a nested repeat; or it halts, and `H` holds; or it comes back onto `R`
    after at least one step, in a state a move to the right enters, leaving a
    word of which `B` holds. -/
def LandsR (s : Config m n) (R : List (Fin n)) (H : Prop) (B : Fin m → List (Fin n) → Prop) :
    Prop :=
  Doom M c s ∨ (Halts M s ∧ H) ∨
    (∃ r L' j, run M (j + 1) s = .running r (Tape.atR L' R) ∧ entR M r = true ∧ B r L')

/-- A visit run with `R` put on its right is the machine's run. -/
theorem landsR_of {q : Fin m} {L : List (Fin n)} {x : Fin n} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : LandsV M c (Pc M []) (.run q ⟨L, x, []⟩) H B)
    (R : List (Fin n)) : LandsR M c (.running q ⟨L, x, R⟩) R H B := by
  have fr := frameR (M := M) R
  rcases h with ⟨k, q', ⟨a, y, Y⟩, h1, h2⟩ | ⟨k, q', ⟨a, y, Y⟩, h1, h2⟩ | ⟨⟨k, h1⟩, h2⟩ |
      ⟨r, L', k, h1, h2, h3⟩
  · have h4 := (fr k q L x []).1 q' a y Y h1
    rw [List.nil_append] at h4
    exact Or.inl ⟨k, q', _, h4, Or.inl (escB_mono R (ez_refl a) h2)⟩
  · have h4 := (fr k q L x []).1 q' a y Y h1
    rw [List.nil_append] at h4
    rcases h2 with h2 | h2
    · exact Or.inl ⟨k, q', _, h4, Or.inr h2⟩
    · exact absurd h2 (List.not_mem_nil)
  · have h4 := (fr k q L x []).2.1 h1
    rw [List.nil_append] at h4
    exact Or.inr (Or.inl ⟨⟨k, h4⟩, h2⟩)
  · obtain ⟨j, -, h4⟩ := (fr k q L x []).2.2 r L' h1
    rw [List.nil_append] at h4
    exact Or.inr (Or.inr ⟨r, L', j, h4, h2, h3⟩)

theorem cellAt (h : checkL M c = true) (q : Fin m) (x : Fin n) (L R : List (Fin n)) :
    LandsR M c (.running q ⟨L, x, R⟩) R (PH M c c.fuel q x L) (PB M c c.fuel q x L) :=
  landsR_of (cellV h q x L) R

/-! ## The walk -/

theorem settles_of_landsR {s : Config m n} {R : List (Fin n)} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : LandsR M c s R H B)
    (hb : ∀ r L', entR M r = true → B r L' → Settles M c (.running r (Tape.atR L' R))) :
    Settles M c s := by
  rcases h with hd | ⟨hh, -⟩ | ⟨r, L', j, h1, h2, h3⟩
  · exact doom_settles hd
  · exact reaches_stop_of_halts _ M s hh
  · exact Rank.reaches_of_reaches ⟨j + 1, h1⟩ (hb r L' h2 h3)

theorem glide_settles {q : Fin m} {a : AW n} {L : List (Fin n)} (hg : inG c q a = true)
    (hm : ma c.dfa a L = true) : Settles M c (.running q ⟨L, blank n, []⟩) := by
  refine ⟨0, ?_⟩
  obtain ⟨g, hgm, rfl, rfl⟩ := inG_spec hg
  show stopR M c g.1 ⟨L, blank n, []⟩ = true
  simp only [stopR, stopB, glideB, Bool.or_eq_true, Bool.and_eq_true, decide_true, true_and,
    List.any_eq_true, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨g, hgm, rfl, hm⟩)

theorem walk_blank (h : checkL M c = true) : ∀ (l μ : Nat) (q : Fin m) (a : AW n) (L : List (Fin n))
    (l0 φ : Nat), nodeAt c q a = some (l0, φ) → l0 ≤ l →
    c.scale * muW c.dfa c.wt (L.drop a.1.length) + φ ≤ μ → ma c.dfa a L = true →
    Settles M c (.running q ⟨L, blank n, []⟩) := by
  intro l
  induction l using Nat.strongRecOn with
  | _ l ihl =>
  intro μ
  induction μ using Nat.strongRecOn with
  | _ μ ihμ =>
  intro q a L l0 φ hna hl hμ hm
  obtain ⟨e, he, rfl, rfl, he2⟩ := nodeAt_spec hna
  have hn := List.all_eq_true.mp (checkL_spec h).nodes e he
  simp only [Bool.and_eq_true, List.all_eq_true] at hn
  refine settles_of_landsR (cellAt h e.1 (blank n) L []) fun r L' _ hpb => ?_
  obtain ⟨a', g', d, hmp, hma', -, hok⟩ := hpb e.2.1 0 (ext L) hm hn.1 GB.zero
  have hst : stepOK c e.2.2.1 e.2.2.2 r a' d = true := by
    have := hn.2 _ hmp
    simpa using this
  rw [he2] at hst
  unfold stepOK at hst
  simp only [Bool.or_eq_true] at hst
  rcases hst with hg | hst
  · exact glide_settles hg hma'
  · cases hnb : nodeAt c r a' with
    | none => rw [hnb] at hst; exact absurd hst (by simp)
    | some e' =>
      obtain ⟨l', φ'⟩ := e'
      rw [hnb] at hst
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
      rcases hst with hlt | ⟨rfl, hd⟩
      · exact ihl l' (by omega) _ r a' L' l' φ' hnb (Nat.le_refl _) (Nat.le_refl _) hma'
      · cases d with
        | none => exact absurd hd (by simp)
        | some d =>
          simp only [decide_eq_true_eq] at hd
          simp only [WB, WalkW.Ok] at hok
          have hmul : (c.scale : Int) * muW c.dfa c.wt (L'.drop a'.1.length) ≤
              c.scale * (muW c.dfa c.wt (L.drop e.2.1.1.length) + d) :=
            Int.mul_le_mul_of_nonneg_left hok (Int.natCast_nonneg _)
          rw [Int.mul_add] at hmul
          have hlt : c.scale * muW c.dfa c.wt (L'.drop a'.1.length) + φ' < μ := by
            have : ((c.scale * muW c.dfa c.wt (L'.drop a'.1.length) + φ' : Nat) : Int) < μ := by
              push_cast
              omega
            omega
          exact ihμ _ hlt r a' L' l' φ' hnb hl (Nat.le_refl _) hma'

theorem arrive (h : checkL M c = true) : ∀ (R : List (Fin n)) (q : Fin m) (L : List (Fin n)),
    entR M q = true → Settles M c (.running q (Tape.atR L R))
  | [], q, L, hq => by
    have hs := List.all_eq_true.mp (checkL_spec h).start q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true] at hs
    have key : ∀ a : AW n, ma c.dfa a L = true → (inG c q a = true ∨ (nodeAt c q a).isSome = true) →
        Settles M c (.running q (Tape.atR L [])) := by
      intro a hm hs
      rcases hs with hg | hn
      · exact glide_settles hg hm
      · cases hna : nodeAt c q a with
        | none => rw [hna] at hn; exact absurd hn (by simp)
        | some e =>
          exact walk_blank h e.1 _ q a L e.1 e.2 hna (Nat.le_refl _) (Nat.le_refl _) hm
    exact key _ (ma_nil_cls L) (hs _ (List.mem_range.mpr (DFA.cls_lt L)))
  | x :: R, q, L, _ =>
    settles_of_landsR (cellAt h q x L R) fun r L' hr _ => arrive h R r L' hr

theorem settles (h : checkL M c = true) : ∀ s : Config m n, Settles M c s
  | .halted _ => ⟨0, rfl⟩
  | .running q ⟨L, x, R⟩ =>
    settles_of_landsR (cellAt h q x L R) fun r L' hr _ => arrive h R r L' hr

/-! ## Nothing where the decider stops halts -/

theorem glider_runs (h : checkL M c = true) : ∀ (T : Nat) (q : Fin m) (L : List (Fin n)),
    (c.glider.toList.any fun g => decide (g.1 = q) && ma c.dfa g.2 L) = true →
    (run M T (.running q ⟨L, blank n, []⟩)).isHalted = false := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro q L hg
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨g, hgm, rfl, hm⟩ := hg
    have hs := checkL_spec h
    have hgl := List.all_eq_true.mp hs.glider g hgm
    simp only [Bool.and_eq_true, List.all_eq_true] at hgl
    cases hT : (run M T (.running g.1 ⟨L, blank n, []⟩)).isHalted with
    | false => rfl
    | true =>
      exfalso
      rcases cellAt h g.1 (blank n) L [] with hd | ⟨-, hph⟩ | ⟨r, L', j, hj, -, hpb⟩
      · exact doom_not_halts h hd ⟨T, hT⟩
      · obtain ⟨d, hd⟩ := hph g.2 0 hm hgl.1
        have := hgl.2 _ hd
        exact Bool.false_ne_true this
      · obtain ⟨a', g', d, hmp, hma', -, -⟩ := hpb g.2 0 (ext L) hm hgl.1 GB.zero
        have hin : inG c r a' = true := by simpa using hgl.2 _ hmp
        obtain ⟨g'', hg'', rfl, rfl⟩ := inG_spec hin
        by_cases hjT : T < j + 1
        · have := isHalted_run_mono M (Nat.le_of_lt hjT) hT
          rw [hj] at this
          exact Bool.false_ne_true this
        · obtain ⟨i, rfl⟩ : ∃ i, T = j + 1 + i := ⟨T - (j + 1), by omega⟩
          rw [run_add, hj] at hT
          have := ih i (by omega) g''.1 L'
            (List.any_eq_true.mpr ⟨g'', hg'', by simp [hma']⟩)
          rw [show Tape.atR L' [] = ⟨L', blank n, []⟩ from rfl, this] at hT
          exact Bool.false_ne_true hT

theorem stop_not_halts (h : checkL M c = true) (q : Fin m) (t : Tape n)
    (hs : stopR M c q t = true) : ¬ HaltsFrom M q t := by
  simp only [stopR, stopB, Bool.or_eq_true, List.any_eq_true] at hs
  rcases hs with (he | hg) | ⟨k, -, hk⟩
  · exact Walk.esc_not_halts (checkL_spec h).esc q t he
  · obtain ⟨L, x, R⟩ := t
    simp only [glideB, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨rfl, rfl⟩, hg⟩ := hg
    rintro ⟨k, hk⟩
    rw [glider_runs h k q L hg] at hk
    exact Bool.false_ne_true hk
  · obtain ⟨L, x, R⟩ := t
    exact nrv_not_halts (nrv_of_nrvB hk) R

/-! ## The decider -/

variable (M c)

/-- With the checks passed, simulate until the machine halts, escapes, meets
    the glider or finds a nested repeat. -/
def decideL (h : checkL M c = true) : Fin m → Tape n → Bool :=
  decideByStop M (stopR M c) (settles h)

variable {M c}

theorem decidedL (h : checkL M c = true) : MachineDecidedBy M (decideL M c h) :=
  machineDecidedBy_of_stop (stop_not_halts h) (settles h)

variable (M c)

/-- The checks, on the machine or on its mirror image. -/
def check : Bool := if c.mirror then checkL M.reflect c else checkL M c

/-- The decider of a certificate that passes its checks. -/
def decide (h : check M c = true) : Fin m → Tape n → Bool :=
  if hm : c.mirror = true then
    fun q t => decideL M.reflect c (by rw [check, if_pos hm] at h; exact h) q t.reflect
  else decideL M c (by rw [check, if_neg hm] at h; exact h)

variable {M c}

/-- A machine with a certificate that passes the non-strict checks is
    decided. -/
theorem decided (h : check M c = true) : MachineDecidedBy M (decide M c h) := by
  intro q t
  unfold decide
  by_cases hm : c.mirror = true
  · rw [dif_pos hm]
    exact (decidedL _ q t.reflect).trans (haltsFrom_reflect M q t)
  · rw [dif_neg hm]
    exact decidedL _ q t

end ExtentRep

end Utmost
