import Utmost.OneSided

/-!
# Machines that cells already visited cannot carry left for ever

`Utmost/OneSided.lean` decides the machines no cycle of whose state graph
moves the head left on balance. This file asks less: no cycle that a run can
follow *over cells it has already visited* moves the head left on balance.
What a run can do over visited cells is read off the table from its last `d`
instructions, for a depth `d` fixed in advance. It is stated for any number of
states and symbols and any depth.

**Windows.** A *window* is a list of `d` instructions, as pairs of a state and
the symbol read, most recent first, that could be consecutive in a run:
each starts in the state the one before it leads to, and reads a symbol that
is possible (`allowed`). If the cell now under the head was written inside the
window, it holds what was written there (`known`, `known_sound`). If not, and
the head has just moved left onto a cell it had visited before, the cell was
last left by a move to the right, so it holds a symbol that some instruction
moving right writes (`wr`, `written`). Otherwise the symbol is free.
`windows M d` lists the windows, built up one instruction at a time, so a
window of length `k` has every tail a window.

**A potential.** `Pot M d pot B` says that `pot` gives every window a number
at most `B` that rises by at least one along an instruction moving left and
falls by at most one along one moving right. Such a function exists exactly
when the graph of windows has no cycle that moves left on balance; only the
easy half is used.

**The stretch.** Let `lo` be the leftmost cell visited so far. Over a stretch
of a run in which `lo` does not change, every move left lands on a visited
cell, so from `d` steps into the stretch the last `d` instructions form a
window (`hist_mem`) and the head position plus the potential never decreases
(`pot_step`). So the head ends the stretch at most `B + d` cells left of
where it began (`sustain_of_pot`; the `d` is for the first `d` steps, before
the history is all inside the stretch). That is `Sustain M (B + d)`.

**From stretches to crossings** (`lcross_le`). Put `C = B + d`. As long as the
head has never been more than `C` cells right of `lo`, it is within `C` cells
of it. The first time it is further, `lo` is fixed for good: a later new low
would end a stretch that travels more than `C` cells left. From then on the
head is never more than `C` cells left of a cell it was on, as in
`OneSided`. In either phase, between two crossings of a boundary from right
to left the head stays within `C` cells of the boundary, so
`OneSided.lcross_confined` bounds the crossings of each phase, and
`Utmost/Crossing.lean` turns the bound into a decider.

**The test** (`sustainB M d`). `table` relaxes a candidate potential over the
edges of the window graph, from zero, until a round changes nothing or
`N + 1` rounds are done, where `N` is the number of windows; `potB` checks
it. Only the check is proved to mean anything. It passes exactly when the
window graph has no cycle moving left on balance: without one, every value
is the gain of a walk without repeated windows, so at most `N - 1`, and the
relaxation is at its fixed point within `N` rounds; with one, no potential
exists and no table passes. This paragraph is argued and not proved. The
windows, the rule for the next instruction and the gains are those of
`sustained_cycle_toward` in `examples/structure.rs`, so at depth 3 the test
is the `Sustained` case of `decidability/targets/4x2-structure.md`. At depth
`0` there is one window and the test says that no instruction moves left;
`structure.rs` turns the case off there.

- `Sustained.family d` is the family: the test for the machine or for its
  mirror image, with the decider of `Crossing.decide`, which runs the machine
  for a number of steps that the crossing bound gives. That number is very
  large.
-/

namespace Utmost

namespace Sustained

open PConf Crossing

variable {m n : Nat}

/-! ## The leftmost cell visited -/

/-- The leftmost cell the head has been on in the first `t` steps. -/
def lo (M : TM m n) (c : PConf m n) : Nat → Int
  | 0 => c.p
  | t + 1 => if (iter M (t + 1) c).p < lo M c t then (iter M (t + 1) c).p else lo M c t

theorem lo_le_p (M : TM m n) (c : PConf m n) : ∀ t, lo M c t ≤ (iter M t c).p
  | 0 => Int.le_refl _
  | t + 1 => by
    show (if _ then _ else _) ≤ _
    by_cases h : (iter M (t + 1) c).p < lo M c t
    · rw [if_pos h]; exact Int.le_refl _
    · rw [if_neg h]; omega

/-- It moves by one cell at a time, and only when the head moves onto the
    cell before it. -/
theorem lo_succ (M : TM m n) (c : PConf m n) (t : Nat) :
    (lo M c (t + 1) = lo M c t ∧ lo M c t ≤ (iter M (t + 1) c).p) ∨
      (lo M c (t + 1) = lo M c t - 1 ∧ (iter M (t + 1) c).p = lo M c t - 1) := by
  have h1 := lo_le_p M c t
  have h2 : (iter M (t + 1) c).p = (iter M t c).p ∨ (iter M (t + 1) c).p = (iter M t c).p - 1 ∨
      (iter M (t + 1) c).p = (iter M t c).p + 1 := next_p M (iter M t c)
  show ((if _ then _ else _) = _ ∧ _) ∨ ((if _ then _ else _) = _ ∧ _)
  by_cases h : (iter M (t + 1) c).p < lo M c t
  · rw [if_pos h]; exact Or.inr ⟨by omega, by omega⟩
  · rw [if_neg h]; exact Or.inl ⟨rfl, by omega⟩

theorem lo_anti_add (M : TM m n) (c : PConf m n) (s : Nat) : ∀ k, lo M c (s + k) ≤ lo M c s
  | 0 => Int.le_refl _
  | k + 1 => by
    have h1 := lo_anti_add M c s k
    have h2 := lo_succ M c (s + k)
    show lo M c (s + k + 1) ≤ _
    omega

/-- The leftmost cell visited only moves left. -/
theorem lo_anti (M : TM m n) (c : PConf m n) {s t : Nat} (h : s ≤ t) : lo M c t ≤ lo M c s := by
  have := lo_anti_add M c s (t - s)
  rw [show s + (t - s) = t by omega] at this
  exact this

/-- In `k` steps the head moves at most `k` cells. -/
theorem p_le_add (M : TM m n) (c : PConf m n) (s : Nat) :
    ∀ k : Nat, (iter M s c).p ≤ (iter M (s + k) c).p + (k : Int)
  | 0 => by
    show (iter M s c).p ≤ (iter M s c).p + ((0 : Nat) : Int)
    omega
  | k + 1 => by
    have ih := p_le_add M c s k
    have h := next_p M (iter M (s + k) c)
    have e : (iter M (s + k + 1) c).p = (next M (iter M (s + k) c)).p := rfl
    show (iter M s c).p ≤ (iter M (s + k + 1) c).p + ((k + 1 : Nat) : Int)
    omega

/-! ## What the visited cells left of the head hold -/

/-- Some instruction moving right writes `w`. -/
def wr (M : TM m n) (w : Fin n) : Bool :=
  (List.finRange m).any fun q => (List.finRange n).any fun s =>
    match M.trans q s with
    | .step w' .R _ => decide (w' = w)
    | _ => false

theorem wr_of {M : TM m n} {q : Fin m} {s w : Fin n} {p : Fin m}
    (h : M.trans q s = .step w .R p) : wr M w = true := by
  refine List.any_eq_true.2 ⟨q, List.mem_finRange q, ?_⟩
  refine List.any_eq_true.2 ⟨s, List.mem_finRange s, ?_⟩
  simp only [h, decide_true]

/-- Cells left of the head and not beyond the leftmost visited hold a symbol
    that an instruction moving right writes: each was last left by a move to
    the right. -/
theorem written (M : TM m n) (c : PConf m n) :
    ∀ t x, lo M c t ≤ x → x < (iter M t c).p → wr M ((iter M t c).f x) = true
  | 0, x, h1, h2 => by
    have h3 : c.p ≤ x := h1
    have h4 : x < c.p := h2
    omega
  | t + 1, x, h1, h2 => by
    have hp := lo_le_p M c t
    have hs := lo_succ M c t
    cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
    | halt =>
      have e : iter M (t + 1) c = iter M t c := next_of_halt hM
      have hpe : (iter M (t + 1) c).p = (iter M t c).p := by rw [e]
      rw [e]
      exact written M c t x (by omega) (by omega)
    | step w d q' =>
      have hpn : (iter M (t + 1) c).p = (iter M t c).p + d.delta := next_p_of_step hM
      cases d with
      | R =>
        have hd : (iter M (t + 1) c).p = (iter M t c).p + 1 := hpn
        by_cases hx : x = (iter M t c).p
        · have e : (iter M (t + 1) c).f x = w := by
            rw [hx]; exact next_f_self_of_step hM
          rw [e]
          exact wr_of hM
        · have e : (iter M (t + 1) c).f x = (iter M t c).f x := next_f_of_ne M (iter M t c) hx
          rw [e]
          exact written M c t x (by omega) (by omega)
      | L =>
        have hd : (iter M (t + 1) c).p = (iter M t c).p - 1 := hpn
        have e : (iter M (t + 1) c).f x = (iter M t c).f x :=
          next_f_of_ne M (iter M t c) (by omega)
        rw [e]
        exact written M c t x (by omega) (by omega)

/-- A cell the head stays off keeps what it holds. -/
theorem f_untouched (M : TM m n) (c : PConf m n) (x : Int) (u : Nat) :
    ∀ k, (∀ v, u ≤ v → v < u + k → (iter M v c).p ≠ x) →
      (iter M (u + k) c).f x = (iter M u c).f x
  | 0, _ => rfl
  | k + 1, h => by
    have e : (iter M (u + k + 1) c).f x = (iter M (u + k) c).f x :=
      next_f_of_ne M (iter M (u + k) c) (fun hx => h (u + k) (by omega) (by omega) hx.symm)
    show (iter M (u + k + 1) c).f x = _
    rw [e]
    exact f_untouched M c x u k (fun v h1 h2 => h v h1 (by omega))

/-! ## The last instructions of a run -/

/-- The instruction taken at step `u`: the state and the symbol read. -/
def ins (M : TM m n) (c : PConf m n) (u : Nat) : Fin m × Fin n :=
  ((iter M u c).q, (iter M u c).f (iter M u c).p)

/-- The last `k` instructions before time `t`, most recent first. -/
def hist (M : TM m n) (c : PConf m n) : Nat → Nat → List (Fin m × Fin n)
  | 0, _ => []
  | _ + 1, 0 => []
  | t + 1, k + 1 => ins M c t :: hist M c t k

theorem hist_zero_right (M : TM m n) (c : PConf m n) (t : Nat) : hist M c t 0 = [] := by
  cases t <;> rfl

theorem hist_zero_left (M : TM m n) (c : PConf m n) (k : Nat) : hist M c 0 k = [] := by
  cases k <;> rfl

theorem hist_take (M : TM m n) (c : PConf m n) :
    ∀ t k, (hist M c t (k + 1)).take k = hist M c t k
  | 0, k => by
    rw [hist_zero_left, hist_zero_left]
    exact List.take_nil
  | t + 1, 0 => rfl
  | t + 1, k + 1 => by
    show (ins M c t :: hist M c t (k + 1)).take (k + 1) = ins M c t :: hist M c t k
    rw [List.take_succ_cons, hist_take M c t k]

/-- One more step: the new instruction in front, the oldest dropped. -/
theorem hist_shift (M : TM m n) (c : PConf m n) (t : Nat) :
    ∀ d, hist M c (t + 1) d = (ins M c t :: hist M c t d).take d
  | 0 => rfl
  | d + 1 => by
    show ins M c t :: hist M c t d = (ins M c t :: hist M c t (d + 1)).take (d + 1)
    rw [List.take_succ_cons, hist_take M c t d]

/-! ## The symbol a window knows -/

/-- Scan a window, most recent instruction first, for the last one that was
    on the cell now under the head. `pos` is where the head stood after the
    instruction about to be scanned, relative to that cell. The result is the
    symbol that instruction wrote. -/
def known (M : TM m n) : Int → List (Fin m × Fin n) → Option (Fin n)
  | _, [] => none
  | pos, x :: rest =>
    match M.trans x.1 x.2 with
    | .halt => none
    | .step w d _ => if pos - d.delta = 0 then some w else known M (pos - d.delta) rest

theorem known_nil (M : TM m n) (pos : Int) : known M pos [] = none := rfl

theorem known_cons_halt {M : TM m n} {x : Fin m × Fin n} (h : M.trans x.1 x.2 = .halt)
    (pos : Int) (rest : List (Fin m × Fin n)) : known M pos (x :: rest) = none := by
  simp only [known, h]

theorem known_cons_step {M : TM m n} {x : Fin m × Fin n} {w : Fin n} {d : Dir} {p : Fin m}
    (h : M.trans x.1 x.2 = .step w d p) (pos : Int) (rest : List (Fin m × Fin n)) :
    known M pos (x :: rest) =
      if pos - d.delta = 0 then some w else known M (pos - d.delta) rest := by
  simp only [known, h]

/-- What a window knows about the cell under the head is true. The scan has
    come to time `u`, and the head has been off the cell since. -/
theorem known_sound (M : TM m n) (c : PConf m n) (t : Nat) :
    ∀ (k u : Nat) (pos : Int) (w : Fin n), u ≤ t →
      pos = (iter M u c).p - (iter M t c).p →
      (∀ v, u ≤ v → v < t → (iter M v c).p ≠ (iter M t c).p) →
      known M pos (hist M c u k) = some w → (iter M t c).f (iter M t c).p = w := by
  intro k
  induction k with
  | zero =>
    intro u pos w _ _ _ hk
    rw [hist_zero_right, known_nil] at hk
    exact nomatch hk
  | succ k ih =>
    intro u pos w hu hpos hfree hk
    cases u with
    | zero =>
      rw [show hist M c 0 (k + 1) = [] from rfl, known_nil] at hk
      exact nomatch hk
    | succ u =>
      have hk' : known M pos (ins M c u :: hist M c u k) = some w := hk
      cases hM : M.trans (iter M u c).q ((iter M u c).f (iter M u c).p) with
      | halt =>
        rw [known_cons_halt (x := ins M c u) hM] at hk'
        exact nomatch hk'
      | step w' dir q' =>
        rw [known_cons_step (x := ins M c u) hM] at hk'
        have hp : (iter M (u + 1) c).p = (iter M u c).p + dir.delta := next_p_of_step hM
        by_cases hz : pos - dir.delta = 0
        · rw [if_pos hz] at hk'
          have ew : w' = w := Option.some.inj hk'
          have ex : (iter M u c).p = (iter M t c).p := by omega
          have e1 := f_untouched M c (iter M t c).p (u + 1) (t - (u + 1))
            (fun v h1 h2 => hfree v h1 (by omega))
          rw [show u + 1 + (t - (u + 1)) = t by omega] at e1
          rw [e1, ← ex, ← ew]
          exact next_f_self_of_step hM
        · rw [if_neg hz] at hk'
          refine ih u (pos - dir.delta) w (by omega) (by omega) ?_ hk'
          intro v h1 h2
          by_cases hv : v = u
          · rw [hv]; omega
          · exact hfree v (by omega) h2

/-! ## Which instruction may come next -/

/-- Whether a cell the window knows nothing about can hold `s`, after a move
    in direction `d` that did not reach a new leftmost cell. -/
def freeOk (M : TM m n) (d : Dir) (s : Fin n) : Bool :=
  match d with
  | .L => wr M s
  | .R => true

/-- Whether the cell under the head can hold `s` after the window `win`,
    whose last move was in direction `d`. -/
def symOk (M : TM m n) (win : List (Fin m × Fin n)) (d : Dir) (s : Fin n) : Bool :=
  match known M 0 win with
  | some w => decide (s = w)
  | none => freeOk M d s

/-- Whether the instruction `x` can follow the window `win` in a run whose
    last move, if it was to the left, landed on a visited cell. -/
def allowed (M : TM m n) (win : List (Fin m × Fin n)) (x : Fin m × Fin n) : Bool :=
  match win with
  | [] => true
  | y :: _ =>
    match M.trans y.1 y.2 with
    | .halt => false
    | .step _ d p => decide (p = x.1) && symOk M win d x.2

theorem allowed_cons {M : TM m n} {y x : Fin m × Fin n} {rest : List (Fin m × Fin n)}
    {v : Fin n} {d : Dir} {p : Fin m} (h : M.trans y.1 y.2 = .step v d p) :
    allowed M (y :: rest) x = (decide (p = x.1) && symOk M (y :: rest) d x.2) := by
  simp only [allowed, h]

/-- The instruction a run takes next is allowed after the instructions it
    took, when its last step did not reach a new leftmost cell. -/
theorem allowed_succ (M : TM m n) (c : PConf m n) (t k : Nat)
    (hnh : ¬ halting M (iter M t c)) (hlo : lo M c (t + 1) = lo M c t) :
    allowed M (hist M c (t + 1) (k + 1)) (ins M c (t + 1)) = true := by
  show allowed M (ins M c t :: hist M c t k) (ins M c (t + 1)) = true
  cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
  | halt => exact absurd hM hnh
  | step v d p =>
    rw [allowed_cons (y := ins M c t) hM, Bool.and_eq_true]
    refine ⟨decide_eq_true (next_q_of_step hM).symm, ?_⟩
    show (match known M 0 (ins M c t :: hist M c t k) with
      | some w => decide ((ins M c (t + 1)).2 = w)
      | none => freeOk M d (ins M c (t + 1)).2) = true
    cases hk : known M 0 (ins M c t :: hist M c t k) with
    | some w' =>
      show decide ((ins M c (t + 1)).2 = w') = true
      exact decide_eq_true (known_sound M c (t + 1) (k + 1) (t + 1) 0 w' (Nat.le_refl _)
        (by omega) (fun v h1 h2 => by omega) hk)
    | none =>
      cases d with
      | R => rfl
      | L =>
        show wr M ((iter M (t + 1) c).f (iter M (t + 1) c).p) = true
        have hp : (iter M (t + 1) c).p = (iter M t c).p - 1 := next_p_of_step hM
        have h1 := lo_le_p M c (t + 1)
        have e : (iter M (t + 1) c).f (iter M (t + 1) c).p =
            (iter M t c).f (iter M (t + 1) c).p := next_f_of_ne M (iter M t c) (by omega)
        rw [e]
        exact written M c t _ (by omega) (by omega)

/-! ## Windows -/

/-- Every pair of a state and a symbol. -/
def pairs (m n : Nat) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun q => (List.finRange n).map fun s => (q, s)

theorem mem_pairs (x : Fin m × Fin n) : x ∈ pairs m n := by
  obtain ⟨q, s⟩ := x
  refine List.mem_flatMap.2 ⟨q, List.mem_finRange q, ?_⟩
  exact List.mem_map.2 ⟨s, List.mem_finRange s, rfl⟩

/-- Whether the table has an instruction at `x`. -/
def isStep (M : TM m n) (x : Fin m × Fin n) : Bool :=
  match M.trans x.1 x.2 with
  | .halt => false
  | .step _ _ _ => true

theorem isStep_ins {M : TM m n} {c : PConf m n} {u : Nat} (h : ¬ halting M (iter M u c)) :
    isStep M (ins M c u) = true := by
  cases hM : M.trans (iter M u c).q ((iter M u c).f (iter M u c).p) with
  | halt => exact absurd hM h
  | step w d p =>
    show (match M.trans (iter M u c).q ((iter M u c).f (iter M u c).p) with
      | .halt => false
      | .step _ _ _ => true) = true
    rw [hM]

/-- The windows of `k` instructions, most recent first: every instruction is
    allowed after the ones before it. -/
def windows (M : TM m n) : Nat → List (List (Fin m × Fin n))
  | 0 => [[]]
  | k + 1 => (windows M k).flatMap fun w =>
      ((pairs m n).filter fun x => isStep M x && allowed M w x).map fun x => x :: w

theorem mem_windows_succ {M : TM m n} {k : Nat} {w : List (Fin m × Fin n)}
    {x : Fin m × Fin n} (hw : w ∈ windows M k) (hs : isStep M x = true)
    (ha : allowed M w x = true) : x :: w ∈ windows M (k + 1) := by
  show x :: w ∈ (windows M k).flatMap fun w =>
    ((pairs m n).filter fun x => isStep M x && allowed M w x).map fun x => x :: w
  refine List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mem_pairs x, ?_⟩, rfl⟩⟩
  rw [Bool.and_eq_true]
  exact ⟨hs, ha⟩

/-- On a stretch of a run in which the leftmost cell visited does not change,
    the next instruction is allowed after the last `k`, from `k` steps in. -/
theorem allowed_hist {M : TM m n} {c : PConf m n} {t0 t1 : Nat}
    (hnh : ∀ u, u < t1 → ¬ halting M (iter M u c)) (hlo : lo M c t0 = lo M c t1)
    (k t : Nat) (h1 : t0 + k ≤ t) (h2 : t ≤ t1) :
    allowed M (hist M c t k) (ins M c t) = true := by
  cases k with
  | zero =>
    rw [hist_zero_right]
    rfl
  | succ k =>
    cases t with
    | zero => omega
    | succ t =>
      refine allowed_succ M c t k (hnh t (by omega)) ?_
      have a1 := lo_anti M c (show t0 ≤ t by omega)
      have a2 := lo_anti M c (show t ≤ t + 1 by omega)
      have a3 := lo_anti M c (show t + 1 ≤ t1 by omega)
      omega

/-- On such a stretch the last `k` instructions form a window, from `k` steps
    in. -/
theorem hist_mem {M : TM m n} {c : PConf m n} {t0 t1 : Nat}
    (hnh : ∀ u, u < t1 → ¬ halting M (iter M u c)) (hlo : lo M c t0 = lo M c t1) :
    ∀ k t, t0 + k ≤ t → t ≤ t1 → hist M c t k ∈ windows M k := by
  intro k
  induction k with
  | zero =>
    intro t _ _
    rw [hist_zero_right]
    exact List.mem_singleton.2 rfl
  | succ k ih =>
    intro t h1 h2
    cases t with
    | zero => omega
    | succ t =>
      exact mem_windows_succ (ih t (by omega) (by omega)) (isStep_ins (hnh t (by omega)))
        (allowed_hist hnh hlo k t (by omega) (by omega))

/-! ## A potential on the windows -/

/-- `pot` is a potential on the windows of depth `d`, with values at most
    `B`: along an allowed instruction it rises by at least one if the
    instruction moves left and falls by at most one if it moves right. -/
def Pot (M : TM m n) (d : Nat) (pot : List (Fin m × Fin n) → Nat) (B : Nat) : Prop :=
  ∀ w, w ∈ windows M d → pot w ≤ B ∧
    ∀ (x : Fin m × Fin n) (v : Fin n) (dir : Dir) (p : Fin m),
      M.trans x.1 x.2 = .step v dir p → allowed M w x = true →
      (pot w : Int) ≤ (pot ((x :: w).take d) : Int) + dir.delta

/-- On a stretch in which the leftmost cell visited does not change, the head
    position plus the potential of the last `d` instructions does not
    decrease in a step, from `d` steps in. -/
theorem pot_step {M : TM m n} {c : PConf m n} {d B : Nat} {pot : List (Fin m × Fin n) → Nat}
    (hP : Pot M d pot B) {t0 t1 : Nat} (hnh : ∀ u, u < t1 → ¬ halting M (iter M u c))
    (hlo : lo M c t0 = lo M c t1) (t : Nat) (h1 : t0 + d ≤ t) (h2 : t < t1) :
    (iter M t c).p + (pot (hist M c t d) : Int) ≤
      (iter M (t + 1) c).p + (pot (hist M c (t + 1) d) : Int) := by
  have hw := hist_mem hnh hlo d t h1 (Nat.le_of_lt h2)
  have ha := allowed_hist hnh hlo d t h1 (Nat.le_of_lt h2)
  cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
  | halt => exact absurd hM (hnh t h2)
  | step v dir p =>
    have h3 := (hP _ hw).2 (ins M c t) v dir p hM ha
    have hp : (iter M (t + 1) c).p = (iter M t c).p + dir.delta := next_p_of_step hM
    rw [hist_shift M c t d]
    omega

theorem pot_mono {M : TM m n} {c : PConf m n} {d B : Nat} {pot : List (Fin m × Fin n) → Nat}
    (hP : Pot M d pot B) {t0 t1 : Nat} (hnh : ∀ u, u < t1 → ¬ halting M (iter M u c))
    (hlo : lo M c t0 = lo M c t1) :
    ∀ k, t0 + d + k ≤ t1 →
      (iter M (t0 + d) c).p + (pot (hist M c (t0 + d) d) : Int) ≤
        (iter M (t0 + d + k) c).p + (pot (hist M c (t0 + d + k) d) : Int)
  | 0, _ => Int.le_refl _
  | k + 1, h =>
    Int.le_trans (pot_mono hP hnh hlo k (by omega))
      (pot_step hP hnh hlo (t0 + d + k) (by omega) (by omega))

/-- Over a stretch of a run that has not halted and in which the leftmost
    cell visited does not change, the head ends at most `C` cells left of
    where it began. -/
def Sustain (M : TM m n) (C : Nat) : Prop :=
  ∀ (c : PConf m n) (T : Nat), HaltsAt M c T → ∀ s t, s ≤ t → t ≤ T →
    lo M c s = lo M c t → (iter M s c).p ≤ (iter M t c).p + (C : Int)

theorem sustain_of_pot {M : TM m n} {d B : Nat} {pot : List (Fin m × Fin n) → Nat}
    (hP : Pot M d pot B) : Sustain M (B + d) := by
  intro c T hT s t hst htT hlo
  have hnh : ∀ u, u < t → ¬ halting M (iter M u c) := fun u hu => hT.before u (by omega)
  by_cases hd : s + d ≤ t
  · have h1 := p_le_add M c s d
    have h2 := pot_mono hP hnh hlo (t - (s + d)) (by omega)
    rw [show s + d + (t - (s + d)) = t by omega] at h2
    have h3 := (hP _ (hist_mem hnh hlo d t hd (Nat.le_refl t))).1
    omega
  · have h1 := p_le_add M c s (t - s)
    rw [show s + (t - s) = t by omega] at h1
    omega

/-! ## From stretches to crossings -/

/-- The crossings of a boundary from right to left in a halting run. -/
theorem lcross_le {M : TM m n} {C : Nat} (H : Sustain M C) {c : PConf m n} {T : Nat}
    (hT : HaltsAt M c T) (β : Int) :
    lcross M c β T ≤ 2 * (m * (2 * C + 1) * n ^ (2 * C + 1)) := by
  have e0 : lcross M c β 0 = 0 := rfl
  -- As long as the head has not been more than `C` cells right of the
  -- leftmost cell visited.
  have near : ∀ b, b ≤ T → (∀ t, t < b → (iter M t c).p ≤ lo M c t + (C : Int)) →
      lcross M c β b ≤ m * (2 * C + 1) * n ^ (2 * C + 1) := by
    intro b hb hnear
    have key := OneSided.lcross_confined hT β (β + 1 - C) (2 * C + 1) 0 b (Nat.zero_le b) hb
      (fun t1 t2 _ _ h2 hd1 hd2 s hs1 hs2 => by
        have e1 := hd1.pos
        have e2 := hd2.pos
        have a1 := hnear s (by omega)
        have a2 := hnear t2 h2
        have a3 := lo_anti M c hs1
        have a4 := lo_anti M c hs2
        have a5 := lo_le_p M c t1
        have a6 := lo_le_p M c s
        constructor <;> omega)
    omega
  by_cases hex : ∃ t, t ≤ T ∧ lo M c t + (C : Int) < (iter M t c).p
  · obtain ⟨T0, ⟨hT0, hfar⟩, hfirst⟩ := exists_first hex
    clear hex
    have h1 := near T0 hT0 (fun t ht => by
      have := hfirst t ht
      by_cases h : lo M c t + (C : Int) < (iter M t c).p
      · exact absurd ⟨by omega, h⟩ this
      · omega)
    -- From then on no new leftmost cell.
    have hfix : ∀ k, T0 + k ≤ T → lo M c (T0 + k) = lo M c T0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have e := ih (by omega)
        have hs := lo_succ M c (T0 + k)
        have hp := next_p M (iter M (T0 + k) c)
        have ep : (iter M (T0 + k + 1) c).p = (next M (iter M (T0 + k) c)).p := rfl
        have h3 := H c T hT T0 (T0 + k) (by omega) (by omega) e.symm
        show lo M c (T0 + k + 1) = lo M c T0
        omega
    have hfix' : ∀ t, T0 ≤ t → t ≤ T → lo M c t = lo M c T0 := fun t h1 h2 => by
      have := hfix (t - T0) (by omega)
      rw [show T0 + (t - T0) = t by omega] at this
      exact this
    have key := OneSided.lcross_confined hT β (β + 1 - C) (2 * C + 1) T0 T hT0 (Nat.le_refl T)
      (fun t1 t2 h1 _ h2 hd1 hd2 s hs1 hs2 => by
        have e1 := hd1.pos
        have e2 := hd2.pos
        have b1 := H c T hT t1 s hs1 (by omega)
          ((hfix' t1 h1 (by omega)).trans (hfix' s (by omega) (by omega)).symm)
        have b2 := H c T hT s t2 hs2 (by omega)
          ((hfix' s (by omega) (by omega)).trans (hfix' t2 (by omega) (by omega)).symm)
        constructor <;> omega)
    omega
  · have h1 := near T (Nat.le_refl T) (fun t ht => by
      by_cases h : lo M c t + (C : Int) < (iter M t c).p
      · exact absurd ⟨t, by omega, h⟩ hex
      · omega)
    omega

/-- The crossing bound for stretches that travel at most `C` cells left. -/
def bound (m n C : Nat) : Nat :=
  2 * (2 * (m * (2 * C + 1) * n ^ (2 * C + 1))) + 1

/-- A machine whose stretches travel a bounded distance left crosses every
    boundary a bounded number of times before it halts. -/
theorem bounded {M : TM m n} {C : Nat} (H : Sustain M C) : Bounded M (bound m n C) :=
  bounded_of_lcross M _ fun _ _ hT β => lcross_le H hT β

/-! ## Checking a potential -/

/-- Whether `pot`, with values at most `B`, is a potential on the windows of
    depth `d`. -/
def potB (M : TM m n) (d : Nat) (pot : List (Fin m × Fin n) → Nat) (B : Nat) : Bool :=
  (windows M d).all fun w =>
    decide (pot w ≤ B) && (pairs m n).all fun x =>
      match M.trans x.1 x.2 with
      | .halt => true
      | .step _ .L _ => !allowed M w x || decide (pot w + 1 ≤ pot ((x :: w).take d))
      | .step _ .R _ => !allowed M w x || decide (pot w ≤ pot ((x :: w).take d) + 1)

theorem pot_of_check {M : TM m n} {d : Nat} {pot : List (Fin m × Fin n) → Nat} {B : Nat}
    (h : potB M d pot B = true) : Pot M d pot B := by
  intro w hw
  have h1 := List.all_eq_true.1 h w hw
  rw [Bool.and_eq_true] at h1
  refine ⟨of_decide_eq_true h1.1, ?_⟩
  intro x v dir p hM ha
  have h2 := List.all_eq_true.1 h1.2 x (mem_pairs x)
  cases dir with
  | L =>
    simp only [hM, ha, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
    show (pot w : Int) ≤ (pot ((x :: w).take d) : Int) + -1
    omega
  | R =>
    simp only [hM, ha, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
    show (pot w : Int) ≤ (pot ((x :: w).take d) : Int) + 1
    omega

/-! ## Finding a potential

Nothing below is proved to find one; `potB` decides whether what was found is
one. The table is one number, a digit for each window, so that the kernel
works on it with its own arithmetic. -/

/-- A window as a number: its oldest instruction, then the symbols the later
    ones read. The table gives the states of the later ones, so windows of one
    length get different numbers, all below `m · n ^ length`. -/
def code : List (Fin m × Fin n) → Nat
  | [] => 0
  | [x] => x.1.val * n + x.2.val
  | x :: y :: rest => code (y :: rest) * n + x.2.val

/-- Digit `i` of `tbl` in base `K`. -/
def digit (K tbl i : Nat) : Nat :=
  tbl / K ^ i % K

/-- `tbl` with digit `i` raised to `v`. -/
def raise (K tbl i v : Nat) : Nat :=
  tbl + (v - digit K tbl i) * K ^ i

/-- The edges of the graph of windows: the codes of the two windows, and
    whether the instruction between them moves left. -/
def edges (M : TM m n) (d : Nat) : List (Nat × Nat × Bool) :=
  (windows M d).flatMap fun w =>
    (pairs m n).filterMap fun x =>
      match M.trans x.1 x.2 with
      | .halt => none
      | .step _ dir _ =>
        if allowed M w x then
          some (code w, code ((x :: w).take d),
            match dir with
            | .L => true
            | .R => false)
        else none

/-- Relax one edge: raise the value at its end to what its start allows, as
    long as that fits a digit. -/
def relax (K tbl : Nat) (e : Nat × Nat × Bool) : Nat :=
  let v := digit K tbl e.1
  let cand := if e.2.2 then v + 1 else v - 1
  if digit K tbl e.2.1 < cand ∧ cand < K then raise K tbl e.2.1 cand else tbl

/-- Rounds of relaxation over all edges, until one changes nothing. -/
def settle (K : Nat) (es : List (Nat × Nat × Bool)) : Nat → Nat → Nat
  | 0, tbl => tbl
  | k + 1, tbl =>
    let tbl' := es.foldl (relax K) tbl
    if tbl' = tbl then tbl else settle K es k tbl'

/-- The candidate potential as a table: from zero, at most one round more
    than there are windows. -/
def table (M : TM m n) (d : Nat) : Nat :=
  settle ((windows M d).length + 2) (edges M d) ((windows M d).length + 1) 0

/-- The function a table stands for. For the table of `table`, if the graph
    of windows has no cycle that moves left on balance, the value at a window
    is the most any walk into it moves left. -/
def potOf (K tbl : Nat) (w : List (Fin m × Fin n)) : Nat :=
  digit K tbl (code w)

/-- The test at depth `d`: the candidate potential is one. -/
def sustainB (M : TM m n) (d : Nat) : Bool :=
  potB M d (potOf ((windows M d).length + 2) (table M d)) (windows M d).length

/-- The distance a stretch can travel left in a machine that passes. -/
def reach (M : TM m n) (d : Nat) : Nat :=
  (windows M d).length + d

theorem sustain_of_check (M : TM m n) (d : Nat) (h : sustainB M d = true) :
    Sustain M (reach M d) :=
  sustain_of_pot (pot_of_check h)

/-! ## The decider and the family -/

variable [NeZero n]

/-- The decider for a machine that passes the test at depth `d` or whose
    mirror image does. -/
def decide (d : Nat) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  if sustainB M d then Crossing.decide (bound m n (reach M d)) M q t
  else Crossing.decide (bound m n (reach M.reflect d)) M.reflect q t.reflect

/-- Halting is decidable, from every state and every finite-support tape, for
    every machine that cells already visited cannot carry left for ever, and
    for every machine that they cannot carry right for ever, as read off the
    last `d` instructions. -/
theorem machineDecidedBy (d : Nat) (M : TM m n)
    (h : (sustainB M d || sustainB M.reflect d) = true) : MachineDecidedBy M (decide d M) := by
  intro q t
  unfold decide
  cases hL : sustainB M d with
  | true =>
    simp only [if_true]
    exact Crossing.machineDecidedBy M _ (bounded (sustain_of_check M d hL)) q t
  | false =>
    rw [hL, Bool.false_or] at h
    simp only [Bool.false_eq_true, if_false]
    exact (Crossing.machineDecidedBy M.reflect _ (bounded (sustain_of_check M.reflect d h)) q
      t.reflect).trans (haltsFrom_reflect M q t)

/-- The machines that visited cells cannot carry left for ever, or not right,
    at depth `d`, as a family. -/
def family (d : Nat) : Family m n where
  test M := sustainB M d || sustainB M.reflect d
  decide := decide d
  sound := machineDecidedBy d

end Sustained

end Utmost
