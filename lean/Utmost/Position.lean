import Utmost.Symmetry

/-!
# Configurations with a position

`Utmost.Tape` is a zipper: it knows what is left and right of the head and
not where the head is. An argument about one cell of the tape, or one boundary
between two cells, needs the position. This file gives the same machine a
second reading in which the tape is a function from the integers to the
symbols and the head has an integer position.

- `PConf m n` is a running configuration: state, position, tape.
- `PConf.next M` is one step. A configuration on a halting instruction stays
  as it is, so `PConf.iter M t c` is defined for every `t`, and the run has
  halted at time `t` when `PConf.halting M (iter M t c)`.
- `PConf.HaltsAt M c T`: the run from `c` is on a halting instruction at time
  `T` and not before.
- `PConf.ofTape q p t` is the zipper `t` with its head put on cell `p`.
  `halting_of_run` and `run_of_halting` connect `run` on the zipper with
  `iter` on its image, in the two directions a decider's proof uses.
- `PConf.reflect` is the mirror image; `iter_reflect` says that the reflected
  machine does on it what `M` does on the original.

Nothing here is specific to a class of machines.
-/

namespace Utmost

/-- The change of position of a move. -/
def Dir.delta : Dir → Int
  | .L => -1
  | .R => 1

/-- Among the times at which something decidable holds there is a first. For a
    property that is not decidable, `first_elim` gives the first time while
    proving a decidable statement. -/
theorem exists_first {P : Nat → Prop} [DecidablePred P] (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, j < k → ¬ P j := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases hex : ∃ j, j < k ∧ P j
    · obtain ⟨j, hj, hPj⟩ := hex
      exact ih j hj hPj
    · exact ⟨k, hk, fun j hj hPj => hex ⟨j, hj, hPj⟩⟩

/-- Case analysis on any proposition, while proving a decidable one: the two
    cases give the goal or a contradiction with its negation, without excluded
    middle for `P`. -/
theorem cases_dec {G : Prop} [Decidable G] (P : Prop) (hp : P → G) (hn : ¬ P → G) : G :=
  Decidable.byContradiction fun hg => hg (hn fun h => hg (hp h))

/-- `exists_first` for a property that need not be decidable, while proving a
    decidable statement: if no first time gave the goal, by strong induction no
    time would have the property. -/
theorem first_elim {G : Prop} [Decidable G] {P : Nat → Prop} (h : ∃ k, P k)
    (hG : ∀ k, P k → (∀ j, j < k → ¬ P j) → G) : G := by
  refine Decidable.byContradiction fun hg => ?_
  have hno : ∀ k, ¬ P k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih => exact fun hk => hg (hG k hk ih)
  obtain ⟨k, hk⟩ := h
  exact hno k hk

/-- Once halted, a run stays halted. -/
theorem isHalted_run_mono {m n : Nat} [NeZero n] (M : TM m n) {a b : Nat} (hab : a ≤ b)
    {c : Config m n} (h : (run M a c).isHalted = true) : (run M b c).isHalted = true := by
  have e : b = a + (b - a) := by omega
  rw [e, run_add]
  cases hc : run M a c with
  | halted t => rw [run_halted]; rfl
  | running q t => rw [hc] at h; exact absurd h Bool.false_ne_true

/-- A running configuration with the tape as a function of the cell. -/
structure PConf (m n : Nat) where
  /-- The state. -/
  q : Fin m
  /-- The cell the head is on. -/
  p : Int
  /-- The symbol on each cell. -/
  f : Int → Fin n

namespace PConf

variable {m n : Nat}

theorem ext' {c c' : PConf m n} (hq : c.q = c'.q) (hp : c.p = c'.p) (hf : ∀ x, c.f x = c'.f x) :
    c = c' := by
  obtain ⟨q, p, f⟩ := c
  obtain ⟨q', p', f'⟩ := c'
  have hf' : f = f' := funext hf
  simp only at hq hp
  rw [hq, hp, hf']

/-- The configuration is on a halting instruction. -/
def halting (M : TM m n) (c : PConf m n) : Prop :=
  M.trans c.q (c.f c.p) = .halt

instance (M : TM m n) (c : PConf m n) : Decidable (halting M c) :=
  inferInstanceAs (Decidable (_ = _))

/-- One step. A configuration on a halting instruction stays as it is. -/
def next (M : TM m n) (c : PConf m n) : PConf m n :=
  match M.trans c.q (c.f c.p) with
  | .halt => c
  | .step w d q' => ⟨q', c.p + d.delta, fun x => if x = c.p then w else c.f x⟩

/-- The configuration after `t` steps. -/
def iter (M : TM m n) : Nat → PConf m n → PConf m n
  | 0, c => c
  | t + 1, c => next M (iter M t c)

theorem next_of_halt {M : TM m n} {c : PConf m n} (h : M.trans c.q (c.f c.p) = .halt) :
    next M c = c := by
  simp only [next, h]

theorem next_of_step {M : TM m n} {c : PConf m n} {w : Fin n} {d : Dir} {q' : Fin m}
    (h : M.trans c.q (c.f c.p) = .step w d q') :
    next M c = ⟨q', c.p + d.delta, fun x => if x = c.p then w else c.f x⟩ := by
  simp only [next, h]

theorem iter_succ' (M : TM m n) (t : Nat) (c : PConf m n) :
    iter M (t + 1) c = iter M t (next M c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show next M (iter M (t + 1) c) = next M (iter M t (next M c))
    rw [ih]

/-- A step moves the head by at most one cell. -/
theorem next_p (M : TM m n) (c : PConf m n) :
    (next M c).p = c.p ∨ (next M c).p = c.p - 1 ∨ (next M c).p = c.p + 1 := by
  cases hM : M.trans c.q (c.f c.p) with
  | halt => rw [next_of_halt hM]; exact Or.inl rfl
  | step w d q' =>
    rw [next_of_step hM]
    cases d with
    | L => exact Or.inr (Or.inl rfl)
    | R => exact Or.inr (Or.inr rfl)

/-- A step that does not halt moves the head by exactly one cell. -/
theorem next_p_of_not_halting {M : TM m n} {c : PConf m n} (h : ¬ halting M c) :
    (next M c).p = c.p - 1 ∨ (next M c).p = c.p + 1 := by
  cases hM : M.trans c.q (c.f c.p) with
  | halt => exact absurd hM h
  | step w d q' =>
    rw [next_of_step hM]
    cases d with
    | L => exact Or.inl rfl
    | R => exact Or.inr rfl

/-- A step changes no cell but the one under the head. -/
theorem next_f_of_ne (M : TM m n) (c : PConf m n) {x : Int} (h : x ≠ c.p) :
    (next M c).f x = c.f x := by
  cases hM : M.trans c.q (c.f c.p) with
  | halt => rw [next_of_halt hM]
  | step w d q' =>
    rw [next_of_step hM]
    show (if x = c.p then w else c.f x) = c.f x
    rw [if_neg h]

theorem next_q_of_step {M : TM m n} {c : PConf m n} {w : Fin n} {d : Dir} {q' : Fin m}
    (h : M.trans c.q (c.f c.p) = .step w d q') : (next M c).q = q' := by
  rw [next_of_step h]

theorem next_p_of_step {M : TM m n} {c : PConf m n} {w : Fin n} {d : Dir} {q' : Fin m}
    (h : M.trans c.q (c.f c.p) = .step w d q') : (next M c).p = c.p + d.delta := by
  rw [next_of_step h]

theorem next_f_self_of_step {M : TM m n} {c : PConf m n} {w : Fin n} {d : Dir} {q' : Fin m}
    (h : M.trans c.q (c.f c.p) = .step w d q') : (next M c).f c.p = w := by
  rw [next_of_step h]
  exact if_pos rfl

/-- Two configurations in the same state, reading the same symbol, do the same
    thing: the second, `d` cells to the right of the first, stays `d` cells to
    its right, and every cell on which the two tapes agreed still agrees. -/
theorem next_shift {M : TM m n} {c c' : PConf m n} {d : Int} (hq : c'.q = c.q)
    (hp : c'.p = c.p + d) (hs : c'.f c'.p = c.f c.p) :
    (next M c').q = (next M c).q ∧ (next M c').p = (next M c).p + d ∧
      ∀ x, c'.f (x + d) = c.f x → (next M c').f (x + d) = (next M c).f x := by
  have e : M.trans c'.q (c'.f c'.p) = M.trans c.q (c.f c.p) := by rw [hq, hs]
  cases hM : M.trans c.q (c.f c.p) with
  | halt =>
    rw [next_of_halt hM, next_of_halt (e.trans hM)]
    exact ⟨hq, hp, fun x h => h⟩
  | step w dir q' =>
    rw [next_of_step hM, next_of_step (e.trans hM)]
    refine ⟨rfl, ?_, ?_⟩
    · show c'.p + dir.delta = c.p + dir.delta + d
      omega
    · intro x hx
      show (if x + d = c'.p then w else c'.f (x + d)) = (if x = c.p then w else c.f x)
      by_cases hxp : x = c.p
      · rw [if_pos hxp, if_pos (by omega)]
      · rw [if_neg hxp, if_neg (by omega)]
        exact hx

/-- The run from `c` is on a halting instruction at time `T` and not before. -/
structure HaltsAt (M : TM m n) (c : PConf m n) (T : Nat) : Prop where
  halt : halting M (iter M T c)
  before : ∀ t, t < T → ¬ halting M (iter M t c)

theorem iter_add (M : TM m n) (a b : Nat) (c : PConf m n) :
    iter M (a + b) c = iter M a (iter M b c) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show next M (iter M (a + b) c) = next M (iter M a (iter M b c))
    rw [ih]

/-- A run that halts at `T`, taken up at time `e`, halts `T - e` steps later. -/
theorem HaltsAt.shift {M : TM m n} {c : PConf m n} {T : Nat} (h : HaltsAt M c T) {e : Nat}
    (he : e ≤ T) : HaltsAt M (iter M e c) (T - e) where
  halt := by
    rw [← iter_add, Nat.sub_add_cancel he]
    exact h.halt
  before t ht := by
    rw [← iter_add]
    exact h.before (t + e) (by omega)

/-- A run that halts is never in the same configuration twice before it does. -/
theorem HaltsAt.no_repeat {M : TM m n} {c : PConf m n} {T : Nat} (h : HaltsAt M c T) {i j : Nat}
    (hij : i < j) (hj : j ≤ T) : iter M i c ≠ iter M j c := by
  intro e
  have h1 : iter M T c = iter M (T - j + i) c := by
    have e1 : T = T - j + j := by omega
    rw [e1, iter_add, ← e, ← iter_add]
    have e2 : T - j + j - j = T - j := by omega
    rw [e2]
  have h2 := h.halt
  rw [h1] at h2
  exact h.before (T - j + i) (by omega) h2

/-- The head passes every cell between two it has been on. -/
theorem exists_pos_eq (M : TM m n) (c : PConf m n) :
    ∀ (t : Nat) (x : Int), c.p ≤ x → x ≤ (iter M t c).p → ∃ s, s ≤ t ∧ (iter M s c).p = x := by
  intro t
  induction t with
  | zero =>
    intro x h1 h2
    exact ⟨0, Nat.le_refl 0, Int.le_antisymm h1 h2⟩
  | succ t ih =>
    intro x h1 h2
    by_cases hx : x ≤ (iter M t c).p
    · obtain ⟨s, hs, hp⟩ := ih x h1 hx
      exact ⟨s, Nat.le_succ_of_le hs, hp⟩
    · refine ⟨t + 1, Nat.le_refl _, ?_⟩
      have h3 := next_p M (iter M t c)
      have h4 : (iter M (t + 1) c).p = (next M (iter M t c)).p := rfl
      omega

/-! ## The mirror image -/

/-- The mirror image of a configuration about cell `0`. -/
def reflect (c : PConf m n) : PConf m n :=
  ⟨c.q, -c.p, fun x => c.f (-x)⟩

theorem reflect_reflect (c : PConf m n) : c.reflect.reflect = c :=
  ext' rfl (Int.neg_neg c.p) fun x => by
    show c.f (- -x) = c.f x
    rw [Int.neg_neg]

theorem reflect_trans (M : TM m n) (c : PConf m n) :
    M.reflect.trans c.reflect.q (c.reflect.f c.reflect.p) =
      match M.trans c.q (c.f c.p) with
      | .halt => Action.halt
      | .step w d q' => Action.step w d.flip q' := by
  show (match M.trans c.q (c.f (- -c.p)) with
    | .halt => Action.halt
    | .step w d q' => Action.step w d.flip q') = _
  rw [Int.neg_neg]

theorem halting_reflect (M : TM m n) (c : PConf m n) :
    halting M.reflect c.reflect ↔ halting M c := by
  unfold halting
  rw [reflect_trans]
  cases M.trans c.q (c.f c.p) with
  | halt => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | step w d q' => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem next_reflect (M : TM m n) (c : PConf m n) :
    next M.reflect c.reflect = (next M c).reflect := by
  have hR := reflect_trans M c
  cases hM : M.trans c.q (c.f c.p) with
  | halt =>
    rw [hM] at hR
    rw [next_of_halt hR, next_of_halt hM]
  | step w d q' =>
    rw [hM] at hR
    rw [next_of_step hR, next_of_step hM]
    refine ext' rfl ?_ ?_
    · show -c.p + d.flip.delta = -(c.p + d.delta)
      cases d with
      | L => show -c.p + 1 = -(c.p + -1); omega
      | R => show -c.p + -1 = -(c.p + 1); omega
    · intro x
      show (if x = -c.p then w else c.f (-x)) = (if -x = c.p then w else c.f (-x))
      by_cases hx : x = -c.p
      · rw [if_pos hx, if_pos (by omega)]
      · rw [if_neg hx, if_neg (by omega)]

theorem iter_reflect (M : TM m n) (c : PConf m n) :
    ∀ t, iter M.reflect t c.reflect = (iter M t c).reflect := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show next M.reflect (iter M.reflect t c.reflect) = (next M (iter M t c)).reflect
    rw [ih, next_reflect]

theorem HaltsAt.reflect {M : TM m n} {c : PConf m n} {T : Nat} (h : HaltsAt M c T) :
    HaltsAt M.reflect c.reflect T where
  halt := by
    rw [iter_reflect]
    exact (halting_reflect M _).2 h.halt
  before t ht := by
    rw [iter_reflect]
    exact fun hh => h.before t ht ((halting_reflect M _).1 hh)

end PConf

/-! ## Zippers with a position -/

section Zipper

variable {m n : Nat} [NeZero n]

/-- The symbol on cell `x` of a zipper whose head is on cell `p`. -/
def Tape.cell (t : Tape n) (p x : Int) : Fin n :=
  if x = p then t.head
  else if x < p then t.left.getD (p - x - 1).toNat (Utmost.blank n)
  else t.right.getD (x - p - 1).toNat (Utmost.blank n)

theorem Tape.cell_self (t : Tape n) (p : Int) : t.cell p p = t.head := by
  unfold Tape.cell
  rw [if_pos rfl]

theorem getD_of_length_le {α : Type} (d : α) :
    ∀ (l : List α) (k : Nat), l.length ≤ k → l.getD k d = d
  | [], _, _ => List.getD_nil
  | _ :: l, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, k + 1, h => by
    rw [List.getD_cons_succ]
    exact getD_of_length_le d l k (Nat.le_of_succ_le_succ h)

/-- Cells beyond the stored right half are blank. -/
theorem Tape.cell_right (t : Tape n) (p x : Int) (h : p + t.right.length < x) :
    t.cell p x = Utmost.blank n := by
  unfold Tape.cell
  rw [if_neg (by omega), if_neg (by omega)]
  exact getD_of_length_le _ _ _ (by omega)

/-- Cells beyond the stored left half are blank. -/
theorem Tape.cell_left (t : Tape n) (p x : Int) (h : x < p - t.left.length) :
    t.cell p x = Utmost.blank n := by
  unfold Tape.cell
  rw [if_neg (by omega), if_pos (by omega)]
  exact getD_of_length_le _ _ _ (by omega)

private theorem getD_cons_pos {α : Type} (a : α) (l : List α) (d : α) (k : Int) (hk : 0 < k) :
    (a :: l).getD k.toNat d = l.getD (k - 1).toNat d := by
  have h : k.toNat = (k - 1).toNat + 1 := by omega
  rw [h, List.getD_cons_succ]

private theorem getD_tail_pos {α : Type} (l : List α) (d : α) (k : Int) (hk : 0 < k) :
    l.tail.getD (k - 1).toNat d = l.getD k.toNat d := by
  cases l with
  | nil => rw [List.tail_nil, List.getD_nil, List.getD_nil]
  | cons a l => rw [List.tail_cons, getD_cons_pos a l d k hk]

private theorem headD_eq_getD {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

/-- Writing `w` under the head and moving is, cell by cell, changing the one
    cell. -/
theorem Tape.cell_move (d : Dir) (l : List (Fin n)) (s w : Fin n) (r : List (Fin n)) (p : Int) :
    (Tape.move d ⟨l, w, r⟩).cell (p + d.delta) =
      fun x => if x = p then w else (Tape.mk l s r).cell p x := by
  funext x
  cases d with
  | L =>
    have hm : Tape.move .L ⟨l, w, r⟩ = ⟨l.tail, l.headD (Utmost.blank n), w :: r⟩ := by cases l <;> rfl
    rw [hm]
    show (if x = p + -1 then l.headD (Utmost.blank n)
      else if x < p + -1 then l.tail.getD (p + -1 - x - 1).toNat (Utmost.blank n)
      else (w :: r).getD (x - (p + -1) - 1).toNat (Utmost.blank n)) =
      (if x = p then w else if x = p then s
        else if x < p then l.getD (p - x - 1).toNat (Utmost.blank n)
        else r.getD (x - p - 1).toNat (Utmost.blank n))
    by_cases h1 : x = p
    · have e : (x - (p + -1) - 1).toNat = 0 := by omega
      rw [if_neg (by omega), if_neg (by omega), if_pos h1, e, List.getD_cons_zero]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : x = p + -1
      · have e : (p - x - 1).toNat = 0 := by omega
        rw [if_pos h2, if_pos (by omega), e, headD_eq_getD]
      · rw [if_neg h2]
        by_cases h3 : x < p
        · have e : p + -1 - x - 1 = (p - x - 1) - 1 := by omega
          rw [if_pos (by omega), if_pos h3, e, getD_tail_pos _ _ _ (by omega)]
        · have e : x - (p + -1) - 1 = x - p := by omega
          rw [if_neg (by omega), if_neg h3, e, getD_cons_pos _ _ _ _ (by omega)]
  | R =>
    have hm : Tape.move .R ⟨l, w, r⟩ = ⟨w :: l, r.headD (Utmost.blank n), r.tail⟩ := by cases r <;> rfl
    rw [hm]
    show (if x = p + 1 then r.headD (Utmost.blank n)
      else if x < p + 1 then (w :: l).getD (p + 1 - x - 1).toNat (Utmost.blank n)
      else r.tail.getD (x - (p + 1) - 1).toNat (Utmost.blank n)) =
      (if x = p then w else if x = p then s
        else if x < p then l.getD (p - x - 1).toNat (Utmost.blank n)
        else r.getD (x - p - 1).toNat (Utmost.blank n))
    by_cases h1 : x = p
    · have e : (p + 1 - x - 1).toNat = 0 := by omega
      rw [if_neg (by omega), if_pos (by omega), if_pos h1, e, List.getD_cons_zero]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : x = p + 1
      · have e : (x - p - 1).toNat = 0 := by omega
        rw [if_pos h2, if_neg (by omega), e, headD_eq_getD]
      · rw [if_neg h2]
        by_cases h3 : x < p
        · have e : p + 1 - x - 1 = p - x := by omega
          rw [if_pos (by omega), if_pos h3, e, getD_cons_pos _ _ _ _ (by omega)]
        · have e : x - (p + 1) - 1 = (x - p - 1) - 1 := by omega
          rw [if_neg (by omega), if_neg h3, e, getD_tail_pos _ _ _ (by omega)]

/-- The zipper `t` in state `q` with its head on cell `p`. -/
def PConf.ofTape (q : Fin m) (p : Int) (t : Tape n) : PConf m n :=
  ⟨q, p, t.cell p⟩

theorem PConf.ofTape_trans (M : TM m n) (q : Fin m) (p : Int) (t : Tape n) :
    M.trans (PConf.ofTape q p t).q ((PConf.ofTape q p t).f (PConf.ofTape q p t).p) =
      M.trans q t.head := by
  show M.trans q (t.cell p p) = M.trans q t.head
  rw [Tape.cell_self]

theorem PConf.next_ofTape {M : TM m n} {q q' : Fin m} {p : Int} {t : Tape n} {w : Fin n}
    {d : Dir} (h : M.trans q t.head = .step w d q') :
    PConf.next M (PConf.ofTape q p t) =
      PConf.ofTape q' (p + d.delta) (Tape.move d { t with head := w }) := by
  rw [PConf.next_of_step ((PConf.ofTape_trans M q p t).trans h)]
  obtain ⟨l, s, r⟩ := t
  refine PConf.ext' rfl rfl fun x => ?_
  show (if x = p then w else (Tape.mk l s r).cell p x) =
    (Tape.move d ⟨l, w, r⟩).cell (p + d.delta) x
  rw [Tape.cell_move d l s w r p]

/-- A zipper run that halts is, with positions, a run that reaches a halting
    instruction. -/
theorem PConf.halting_of_run (M : TM m n) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n) (p : Int),
      (run M k (.running q t)).isHalted = true →
      ∃ j, PConf.halting M (PConf.iter M j (PConf.ofTape q p t)) := by
  intro k
  induction k with
  | zero =>
    intro q t p h
    exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro q t p h
    cases hM : M.trans q t.head with
    | halt => exact ⟨0, (PConf.ofTape_trans M q p t).trans hM⟩
    | step w d q' =>
      have h' : (run M k (step M (.running q t))).isHalted = true := h
      rw [show step M (.running q t) = .running q' (Tape.move d { t with head := w }) by
        simp only [step, hM]] at h'
      obtain ⟨j, hj⟩ := ih q' _ (p + d.delta) h'
      refine ⟨j + 1, ?_⟩
      rw [PConf.iter_succ', PConf.next_ofTape hM]
      exact hj

/-- A run with positions that reaches a halting instruction at time `k` is a
    zipper run that has halted after `k + 1` steps. -/
theorem PConf.run_of_halting (M : TM m n) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n) (p : Int),
      PConf.halting M (PConf.iter M k (PConf.ofTape q p t)) →
      (run M (k + 1) (.running q t)).isHalted = true := by
  intro k
  induction k with
  | zero =>
    intro q t p h
    have hM : M.trans q t.head = .halt := (PConf.ofTape_trans M q p t).symm.trans h
    show (step M (.running q t)).isHalted = true
    simp only [step, hM, Config.isHalted]
  | succ k ih =>
    intro q t p h
    show (run M (k + 1) (step M (.running q t))).isHalted = true
    cases hM : M.trans q t.head with
    | halt =>
      rw [show step M (.running q t) = .halted t by simp only [step, hM], run_halted]
      rfl
    | step w d q' =>
      rw [show step M (.running q t) = .running q' (Tape.move d { t with head := w }) by
        simp only [step, hM]]
      rw [PConf.iter_succ', PConf.next_ofTape hM] at h
      exact ih q' _ (p + d.delta) h

end Zipper

end Utmost
