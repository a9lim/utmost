import Utmost.Position
import Utmost.Pigeonhole
import Utmost.Family
import Utmost.Symmetry
import Utmost.Frontier

/-!
# Machines every left move of which writes a blank

If every instruction that moves left writes a blank, every cell the head has
visited and that now lies right of it is blank: it was last left by a move to
the left. The tape left of the head is then a stack. A move to the right
pushes the symbol it writes, a move to the left pops, and the cell the head
comes back to is the one it pushed. This file decides halting for these
machines and, by reflection, for those every right move of which writes a
blank. It is stated for any number of states and symbols.

**What is right of the head.** At every moment there are `a` blank cells
right of the head, then the last `j` cells of the right half `S0` the tape
started with, then blanks (`RightIs`). A move to the right uses up one blank
cell, or reads the next cell of `S0` if there is none; a move to the left
leaves one more blank cell behind.

**One cell of the stack.** `ex M S0 k q s a j` follows the machine from state
`q` on a cell holding `s` until the head moves left of that cell, with fuel
`k`: it halts first (`.halt`), or the head pops the cell in a state with a
new right side (`.pop q' a' j'`), or the fuel runs out (`.out`). A move to
the right is a call of `ex` for the cell above and, when that pops, a call
for the same cell with the symbol that was pushed. What is below the cell is
never looked at, which is why the state, the symbol and the right side are
all `ex` needs.

- `ex_sound`: a result `.halt` or `.pop` is what the machine does.
- `ex_complete`: a run that halts gives a result with some fuel.
- `ex_fuel`: if any fuel gives a result, `fuel m n (a + j)` does. A call
  that needs fuel `k + 1` makes a call that needs exactly `k` (`ex_dep`),
  so there are calls needing `k + 1, k, …, 1`, all different, and all with
  `a' + j' ≤ a + j` (`chain`); there are `m · n · (a + j + 1)²` such calls.

So `ex` with that fuel says of a cell whether the run halts above it, never
halts and never leaves it, or pops it.

**The whole tape.** `down` pops the left half of the tape cell by cell.
Below it the cells are blank, and `bottom` goes on popping them. A halting
run pops at most `m · (|S0| + 1)` of those: if the state and `j` come back
with `j = 0` the run is in a loop, and with `j > 0` the run between the two
never read the input, so it does the same again with more blank cells above
it, for ever (`ex_shift`, `orbit_shift`, `bottom_bound`).

**A gap in the hand argument** (`decidability/targets/4x2-structure.md`,
3.4). It summarises a control by "halts, goes on for ever, or pops". With
cells of the input still to the right, that does not say whether the run on
blanks ever climbs as far as the next input cell, where it stops being a run
on blanks. Carrying the headroom `a` in the summary is what closes it.

- `Pushdown.Pops M` is the hypothesis and `popsB` the test.
- `Pushdown.decideLeft` is the decider and `machineDecidedBy_left` its
  correctness; `Pushdown.family` adds the mirror image.
-/

namespace Utmost

namespace Pushdown

open PConf

variable {m n : Nat} [NeZero n]

/-! ## The condition -/

/-- Every instruction that moves left writes a blank. -/
def Pops (M : TM m n) : Prop :=
  ∀ (q : Fin m) (s w : Fin n) (p : Fin m), M.trans q s = .step w .L p → w = blank n

/-- Boolean test for `Pops`. -/
def popsB (M : TM m n) : Bool :=
  (List.finRange m).all fun q => (List.finRange n).all fun s =>
    match M.trans q s with
    | .step w .L _ => decide (w = blank n)
    | _ => true

theorem pops_of_check (M : TM m n) (h : popsB M = true) : Pops M := by
  intro q s w p hM
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h q (List.mem_finRange q)) s
    (List.mem_finRange s)
  simp only [hM] at h1
  exact of_decide_eq_true h1

/-! ## One cell of the stack -/

/-- What happens above a cell of the stack. -/
inductive Res (m : Nat) where
  /-- The machine halts. -/
  | halt
  /-- The fuel ran out. -/
  | out
  /-- The head moves left of the cell: new state and new right side. -/
  | pop (q : Fin m) (a j : Nat)
  deriving DecidableEq

/-- The symbol on the cell right of the head, when `a` blank cells and then
    the last `j` cells of `S0` are right of it. -/
def sym (S0 : List (Fin n)) (a j : Nat) : Fin n :=
  if 0 < a then blank n else S0.getD (S0.length - j) (blank n)

/-- The cells of `S0` still ahead after a move to the right. -/
def rj (a j : Nat) : Nat :=
  if 0 < a then j else j - 1

/-- Follow the machine from state `q` on a cell holding `s`, with `a` blank
    cells and then the last `j` cells of `S0` to its right, until the head
    moves left of the cell. -/
def ex (M : TM m n) (S0 : List (Fin n)) : Nat → Fin m → Fin n → Nat → Nat → Res m
  | 0, _, _, _, _ => .out
  | k + 1, q, s, a, j =>
    match M.trans q s with
    | .halt => .halt
    | .step _ .L q' => .pop q' (if j = 0 then 0 else a + 1) j
    | .step w .R q' =>
      match ex M S0 k q' (sym S0 a j) (a - 1) (rj a j) with
      | .halt => .halt
      | .out => .out
      | .pop q'' a1 j1 => ex M S0 k q'' w a1 j1

theorem ex_zero (M : TM m n) (S0 : List (Fin n)) (q : Fin m) (s : Fin n) (a j : Nat) :
    ex M S0 0 q s a j = .out := rfl

theorem ex_halt {M : TM m n} {q : Fin m} {s : Fin n} (hM : M.trans q s = .halt)
    {S0 : List (Fin n)} {k a j : Nat} : ex M S0 (k + 1) q s a j = .halt := by
  simp only [ex, hM]

theorem ex_left {M : TM m n} {q q' : Fin m} {s w : Fin n} (hM : M.trans q s = .step w .L q')
    {S0 : List (Fin n)} {k a j : Nat} :
    ex M S0 (k + 1) q s a j = .pop q' (if j = 0 then 0 else a + 1) j := by
  simp only [ex, hM]

theorem ex_right_halt {M : TM m n} {q q' : Fin m} {s w : Fin n}
    (hM : M.trans q s = .step w .R q') {S0 : List (Fin n)} {k a j : Nat}
    (hin : ex M S0 k q' (sym S0 a j) (a - 1) (rj a j) = .halt) :
    ex M S0 (k + 1) q s a j = .halt := by
  simp only [ex, hM, hin]

theorem ex_right_out {M : TM m n} {q q' : Fin m} {s w : Fin n}
    (hM : M.trans q s = .step w .R q') {S0 : List (Fin n)} {k a j : Nat}
    (hin : ex M S0 k q' (sym S0 a j) (a - 1) (rj a j) = .out) :
    ex M S0 (k + 1) q s a j = .out := by
  simp only [ex, hM, hin]

theorem ex_right_pop {M : TM m n} {q q' : Fin m} {s w : Fin n}
    (hM : M.trans q s = .step w .R q') {S0 : List (Fin n)} {k a j : Nat} {q'' : Fin m}
    {a1 j1 : Nat} (hin : ex M S0 k q' (sym S0 a j) (a - 1) (rj a j) = .pop q'' a1 j1) :
    ex M S0 (k + 1) q s a j = ex M S0 k q'' w a1 j1 := by
  simp only [ex, hM, hin]

theorem Res.pop_ne_out {q : Fin m} {a j : Nat} : Res.pop q a j ≠ Res.out :=
  fun e => nomatch e

theorem Res.halt_ne_out : (Res.halt : Res m) ≠ Res.out :=
  fun e => nomatch e

/-- What the cell above gives back: no more input than it was given, and a
    right side no longer than the caller's. -/
theorem inner_total {a j a1 j1 : Nat} (i1 : j1 ≤ rj a j) (i2 : j1 = 0 → a1 = 0)
    (i3 : a1 + j1 ≤ a - 1 + rj a j + 1) : a1 + j1 ≤ a + j ∧ j1 ≤ j := by
  unfold rj at i1 i3
  by_cases ha : 0 < a
  · rw [if_pos ha] at i1 i3
    constructor <;> omega
  · rw [if_neg ha] at i1 i3
    by_cases hj : j1 = 0
    · have := i2 hj
      clear i2
      constructor <;> omega
    · clear i2
      constructor <;> omega

/-- A pop gives back no more input than there was, a right side at most one
    cell longer, and no blank cells in front of an input that is used up. -/
theorem ex_pop_inv (M : TM m n) (S0 : List (Fin n)) :
    ∀ (k : Nat) (q : Fin m) (s : Fin n) (a j : Nat) (q' : Fin m) (a' j' : Nat),
      ex M S0 k q s a j = .pop q' a' j' →
      j' ≤ j ∧ (j' = 0 → a' = 0) ∧ a' + j' ≤ a + j + 1 := by
  intro k
  induction k with
  | zero =>
    intro q s a j q' a' j' h
    rw [ex_zero] at h
    cases h
  | succ k ih =>
    intro q s a j q' a' j' h
    cases hM : M.trans q s with
    | halt =>
      rw [ex_halt hM] at h
      cases h
    | step w d q1 =>
      cases d with
      | L =>
        rw [ex_left hM] at h
        injection h with e1 e2 e3
        subst e1 e2 e3
        refine ⟨Nat.le_refl _, fun h0 => by rw [if_pos h0], ?_⟩
        split <;> omega
      | R =>
        cases hin : ex M S0 k q1 (sym S0 a j) (a - 1) (rj a j) with
        | halt =>
          rw [ex_right_halt hM hin] at h
          cases h
        | out =>
          rw [ex_right_out hM hin] at h
          cases h
        | pop q2 a1 j1 =>
          rw [ex_right_pop hM hin] at h
          obtain ⟨i1, i2, i3⟩ := ih _ _ _ _ _ _ _ hin
          obtain ⟨c1, c2, c3⟩ := ih _ _ _ _ _ _ _ h
          obtain ⟨t1, t2⟩ := inner_total i1 i2 i3
          exact ⟨by omega, c2, by omega⟩

/-- A result does not change with more fuel. -/
theorem ex_mono (M : TM m n) (S0 : List (Fin n)) :
    ∀ (k : Nat) (q : Fin m) (s : Fin n) (a j : Nat), ex M S0 k q s a j ≠ .out →
      ex M S0 (k + 1) q s a j = ex M S0 k q s a j := by
  intro k
  induction k with
  | zero =>
    intro q s a j h
    exact absurd (ex_zero M S0 q s a j) h
  | succ k ih =>
    intro q s a j h
    cases hM : M.trans q s with
    | halt => rw [ex_halt hM, ex_halt hM]
    | step w d q1 =>
      cases d with
      | L => rw [ex_left hM, ex_left hM]
      | R =>
        cases hin : ex M S0 k q1 (sym S0 a j) (a - 1) (rj a j) with
        | out => exact absurd (ex_right_out hM hin) h
        | halt =>
          have h1 := ih q1 (sym S0 a j) (a - 1) (rj a j) (by rw [hin]; exact Res.halt_ne_out)
          rw [ex_right_halt hM (h1.trans hin), ex_right_halt hM hin]
        | pop q2 a1 j1 =>
          have h1 := ih q1 (sym S0 a j) (a - 1) (rj a j) (by rw [hin]; exact Res.pop_ne_out)
          rw [ex_right_pop hM hin] at h
          rw [ex_right_pop hM (h1.trans hin), ex_right_pop hM hin]
          exact ih _ _ _ _ h

theorem ex_mono_le (M : TM m n) (S0 : List (Fin n)) {k k' : Nat} (hk : k ≤ k') {q : Fin m}
    {s : Fin n} {a j : Nat} (h : ex M S0 k q s a j ≠ .out) :
    ex M S0 k' q s a j = ex M S0 k q s a j := by
  induction hk with
  | refl => rfl
  | @step k' _ ih => rw [ex_mono M S0 k' q s a j (by rw [ih]; exact h), ih]

/-- Two fuels that both give a result give the same. -/
theorem ex_agree (M : TM m n) (S0 : List (Fin n)) {k1 k2 : Nat} {q : Fin m} {s : Fin n}
    {a j : Nat} (h1 : ex M S0 k1 q s a j ≠ .out) (h2 : ex M S0 k2 q s a j ≠ .out) :
    ex M S0 k1 q s a j = ex M S0 k2 q s a j := by
  rcases Nat.le_total k1 k2 with h | h
  · exact (ex_mono_le M S0 h h1).symm
  · exact ex_mono_le M S0 h h2

/-- A pop that gives back all the input it was given never read any of it:
    it leaves one more blank cell, and does the same with more blank cells
    above. -/
theorem ex_shift (M : TM m n) (S0 : List (Fin n)) :
    ∀ (k : Nat) (q : Fin m) (s : Fin n) (a j : Nat) (q' : Fin m) (a' : Nat), 0 < j →
      ex M S0 k q s a j = .pop q' a' j →
      a' = a + 1 ∧ ∀ δ, ex M S0 k q s (a + δ) j = .pop q' (a' + δ) j := by
  intro k
  induction k with
  | zero =>
    intro q s a j q' a' _ h
    rw [ex_zero] at h
    cases h
  | succ k ih =>
    intro q s a j q' a' hj h
    cases hM : M.trans q s with
    | halt =>
      rw [ex_halt hM] at h
      cases h
    | step w d q1 =>
      cases d with
      | L =>
        rw [ex_left hM, if_neg (by omega)] at h
        injection h with e1 e2 e3
        subst e1 e2
        refine ⟨rfl, fun δ => ?_⟩
        rw [ex_left hM, if_neg (by omega)]
        have e : a + δ + 1 = a + 1 + δ := by omega
        rw [e]
      | R =>
        cases hin : ex M S0 k q1 (sym S0 a j) (a - 1) (rj a j) with
        | halt =>
          rw [ex_right_halt hM hin] at h
          cases h
        | out =>
          rw [ex_right_out hM hin] at h
          cases h
        | pop q2 a1 j1 =>
          rw [ex_right_pop hM hin] at h
          obtain ⟨i1, -, -⟩ := ex_pop_inv M S0 _ _ _ _ _ _ _ _ hin
          obtain ⟨c1, -, -⟩ := ex_pop_inv M S0 _ _ _ _ _ _ _ _ h
          have hr : rj a j ≤ j := by unfold rj; split <;> omega
          have ej : j1 = j := by omega
          have ha : 0 < a := by
            refine Nat.pos_of_ne_zero fun ha0 => ?_
            have : rj a j = j - 1 := by unfold rj; rw [if_neg (by omega)]
            omega
          have es : ∀ b, 0 < b → sym S0 b j = blank n := fun b hb => by
            unfold sym
            rw [if_pos hb]
          have er : ∀ b, 0 < b → rj b j = j := fun b hb => by
            unfold rj
            rw [if_pos hb]
          rw [ej] at hin h
          rw [es a ha, er a ha] at hin
          obtain ⟨f1, f2⟩ := ih _ _ _ _ _ _ hj hin
          obtain ⟨g1, g2⟩ := ih _ _ _ _ _ _ hj h
          refine ⟨by omega, fun δ => ?_⟩
          have hin' : ex M S0 k q1 (sym S0 (a + δ) j) (a + δ - 1) (rj (a + δ) j) =
              .pop q2 (a1 + δ) j := by
            rw [es (a + δ) (by omega), er (a + δ) (by omega)]
            have e : a + δ - 1 = a - 1 + δ := by omega
            rw [e]
            exact f2 δ
          rw [ex_right_pop hM hin']
          exact g2 δ

/-! ## How much fuel is enough -/

/-- A call of `ex`: state, symbol, blank cells ahead, input cells ahead. -/
abbrev Call (m n : Nat) : Type := Fin m × Fin n × Nat × Nat

/-- `ex` on a call. -/
def exc (M : TM m n) (S0 : List (Fin n)) (k : Nat) (x : Call m n) : Res m :=
  ex M S0 k x.1 x.2.1 x.2.2.1 x.2.2.2

/-- A call that needs fuel `k + 2` makes a call that needs exactly `k + 1`,
    with a right side no longer than its own. -/
theorem ex_dep (M : TM m n) (S0 : List (Fin n)) {k : Nat} {q : Fin m} {s : Fin n} {a j : Nat}
    (h1 : ex M S0 (k + 1 + 1) q s a j ≠ .out) (h0 : ex M S0 (k + 1) q s a j = .out) :
    ∃ (q' : Fin m) (s' : Fin n) (a' j' : Nat), a' + j' ≤ a + j ∧
      ex M S0 (k + 1) q' s' a' j' ≠ .out ∧ ex M S0 k q' s' a' j' = .out := by
  cases hM : M.trans q s with
  | halt =>
    rw [ex_halt hM] at h0
    cases h0
  | step w d q1 =>
    cases d with
    | L =>
      rw [ex_left hM] at h0
      cases h0
    | R =>
      cases hin : ex M S0 k q1 (sym S0 a j) (a - 1) (rj a j) with
      | halt =>
        rw [ex_right_halt hM hin] at h0
        cases h0
      | out =>
        refine ⟨q1, sym S0 a j, a - 1, rj a j, ?_, fun e => h1 (ex_right_out hM e), hin⟩
        unfold rj
        split <;> omega
      | pop q2 a1 j1 =>
        rw [ex_right_pop hM hin] at h0
        have hin' : ex M S0 (k + 1) q1 (sym S0 a j) (a - 1) (rj a j) = .pop q2 a1 j1 :=
          (ex_mono M S0 k _ _ _ _ (by rw [hin]; exact Res.pop_ne_out)).trans hin
        rw [ex_right_pop hM hin'] at h1
        obtain ⟨i1, i2, i3⟩ := ex_pop_inv M S0 _ _ _ _ _ _ _ _ hin
        exact ⟨q2, w, a1, j1, (inner_total i1 i2 i3).1, h1, h0⟩

/-- A call that needs fuel `k + 1` comes with `k + 1` different calls, each
    with a right side no longer than `τ`. -/
theorem chain (M : TM m n) (S0 : List (Fin n)) (τ : Nat) :
    ∀ (k : Nat) (x : Call m n), x.2.2.1 + x.2.2.2 ≤ τ → exc M S0 (k + 1) x ≠ .out →
      exc M S0 k x = .out →
      ∃ l : List (Call m n), l.length = k + 1 ∧ l.Nodup ∧
        ∀ y, y ∈ l → y.2.2.1 + y.2.2.2 ≤ τ ∧ ∃ r, r ≤ k ∧ exc M S0 (r + 1) y ≠ .out := by
  intro k
  induction k with
  | zero =>
    intro x hτ h1 _
    refine ⟨[x], rfl, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro y hy
    rw [List.mem_singleton.1 hy]
    exact ⟨hτ, 0, Nat.le_refl 0, h1⟩
  | succ k ih =>
    intro x hτ h1 h0
    obtain ⟨q, s, a, j⟩ := x
    obtain ⟨q', s', a', j', htot, hne, hout⟩ := ex_dep M S0 h1 h0
    obtain ⟨l, hlen, hnd, hmem⟩ :=
      ih (q', s', a', j') (Nat.le_trans htot hτ) hne hout
    refine ⟨(q, s, a, j) :: l, by rw [List.length_cons, hlen], List.nodup_cons.2 ⟨?_, hnd⟩, ?_⟩
    · intro hx
      obtain ⟨_, r, hr, hne'⟩ := hmem _ hx
      have := ex_mono_le M S0 (show r + 1 ≤ k + 1 by omega) hne'
      exact hne' (this.symm.trans h0)
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hτ, k + 1, Nat.le_refl _, h1⟩
      · obtain ⟨hy1, r, hr, hne'⟩ := hmem y hy
        exact ⟨hy1, r, by omega, hne'⟩

/-- Every call with at most `τ` blank cells and `τ` input cells ahead. -/
def univ (m n τ : Nat) : List (Call m n) :=
  (List.finRange m).flatMap fun q => (List.finRange n).flatMap fun s =>
    (List.range (τ + 1)).flatMap fun a => (List.range (τ + 1)).map fun j => (q, s, a, j)

omit [NeZero n] in
theorem mem_univ {τ : Nat} (x : Call m n) (ha : x.2.2.1 ≤ τ) (hj : x.2.2.2 ≤ τ) :
    x ∈ univ m n τ := by
  obtain ⟨q, s, a, j⟩ := x
  have ha : a ≤ τ := ha
  have hj : j ≤ τ := hj
  refine List.mem_flatMap.2 ⟨q, List.mem_finRange q, ?_⟩
  refine List.mem_flatMap.2 ⟨s, List.mem_finRange s, ?_⟩
  refine List.mem_flatMap.2 ⟨a, List.mem_range.2 (by omega), ?_⟩
  exact List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩

/-- The fuel that is enough for a call with a right side of `τ` cells: the
    number of calls with a right side no longer. -/
def fuel (m n τ : Nat) : Nat :=
  m * (n * ((τ + 1) * (τ + 1)))

omit [NeZero n] in
theorem length_flatMap_const {α β : Type} (f : α → List β) (c : Nat)
    (h : ∀ x, (f x).length = c) : ∀ l : List α, (l.flatMap f).length = l.length * c
  | [] => by rw [List.flatMap_nil, List.length_nil, List.length_nil, Nat.zero_mul]
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, h, length_flatMap_const f c h l,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

omit [NeZero n] in
theorem length_univ (m n τ : Nat) : (univ m n τ).length = fuel m n τ := by
  unfold univ fuel
  rw [length_flatMap_const _ (n * ((τ + 1) * (τ + 1))), List.length_finRange]
  intro q
  rw [length_flatMap_const _ ((τ + 1) * (τ + 1)), List.length_finRange]
  intro s
  rw [length_flatMap_const _ (τ + 1), List.length_range]
  intro a
  rw [List.length_map, List.length_range]

/-- If any fuel gives a result, `fuel m n (a + j)` does. -/
theorem ex_fuel (M : TM m n) (S0 : List (Fin n)) {q : Fin m} {s : Fin n} {a j : Nat}
    (h : ∃ k, ex M S0 k q s a j ≠ .out) : ex M S0 (fuel m n (a + j)) q s a j ≠ .out := by
  obtain ⟨k, hk, hfirst⟩ := exists_first h
  cases k with
  | zero => exact absurd (ex_zero M S0 q s a j) hk
  | succ k =>
    have h0 : ex M S0 k q s a j = .out :=
      Decidable.byContradiction fun hne => hfirst k (Nat.lt_succ_self k) hne
    obtain ⟨l, hlen, hnd, hmem⟩ := chain M S0 (a + j) k (q, s, a, j) (Nat.le_refl _) hk h0
    have hle := Orbit.length_le_of_nodup l (univ m n (a + j)) hnd (fun y hy =>
      mem_univ y (by have := (hmem y hy).1; omega) (by have := (hmem y hy).1; omega))
    rw [hlen, length_univ] at hle
    rw [ex_mono_le M S0 hle hk]
    exact hk

/-! ## What `ex` says about the machine -/

/-- `c` runs to `c'` in `t` steps and is on no halting instruction before. -/
def Runs (M : TM m n) (c : PConf m n) (t : Nat) (c' : PConf m n) : Prop :=
  iter M t c = c' ∧ ∀ u, u < t → ¬ halting M (iter M u c)

omit [NeZero n] in
theorem Runs.one {M : TM m n} {c : PConf m n} (h : ¬ halting M c) : Runs M c 1 (next M c) :=
  ⟨rfl, fun u hu => by
    have e : u = 0 := by omega
    rw [e]
    exact h⟩

omit [NeZero n] in
theorem Runs.trans {M : TM m n} {c c1 c2 : PConf m n} {t1 t2 : Nat} (h1 : Runs M c t1 c1)
    (h2 : Runs M c1 t2 c2) : Runs M c (t2 + t1) c2 := by
  refine ⟨by rw [iter_add, h1.1, h2.1], fun u hu => ?_⟩
  by_cases h : u < t1
  · exact h1.2 u h
  · have e : u = (u - t1) + t1 := by omega
    rw [e, iter_add, h1.1]
    exact h2.2 (u - t1) (by omega)

/-- The run from `c` reaches a halting instruction. -/
def HaltsP (M : TM m n) (c : PConf m n) : Prop :=
  ∃ t, halting M (iter M t c)

omit [NeZero n] in
theorem haltsAt_of_runs {M : TM m n} {c c' : PConf m n} {t T : Nat} (hr : Runs M c t c')
    (hT : HaltsAt M c T) : t ≤ T ∧ HaltsAt M c' (T - t) := by
  have hle : t ≤ T := Nat.le_of_not_lt fun h => hr.2 T h hT.halt
  refine ⟨hle, ?_⟩
  have h := hT.shift hle
  rw [hr.1] at h
  exact h

omit [NeZero n] in
theorem haltsP_of_runs {M : TM m n} {c c' : PConf m n} {t : Nat} (hr : Runs M c t c') :
    HaltsP M c ↔ HaltsP M c' := by
  constructor
  · intro h
    obtain ⟨T, hT1, hT2⟩ := exists_first h
    obtain ⟨_, hT'⟩ := haltsAt_of_runs hr (⟨hT1, hT2⟩ : HaltsAt M c T)
    exact ⟨T - t, hT'.halt⟩
  · rintro ⟨u, hu⟩
    refine ⟨u + t, ?_⟩
    rw [iter_add, hr.1]
    exact hu

/-- Right of cell `p` the tape `f` holds `a` blank cells, then the last `j`
    cells of `S0`, then blanks. -/
def RightIs (S0 : List (Fin n)) (f : Int → Fin n) (p : Int) (a j : Nat) : Prop :=
  (∀ x : Int, p < x → x ≤ p + a → f x = blank n) ∧
    ∀ x : Int, p + a < x →
      f x = S0.getD (S0.length - j + (x - p - a - 1).toNat) (blank n)

/-- The right side after a move to the left that leaves a blank. -/
theorem rightIs_pop {S0 : List (Fin n)} {f f' : Int → Fin n} {p : Int} {a j : Nat}
    (hR : RightIs S0 f p a j) (hp : f' p = blank n) (hf : ∀ x, p < x → f' x = f x) :
    RightIs S0 f' (p - 1) (if j = 0 then 0 else a + 1) j := by
  obtain ⟨h1, h2⟩ := hR
  by_cases hj0 : j = 0
  · rw [if_pos hj0]
    refine ⟨fun x hx1 hx2 => by omega, fun x hx => ?_⟩
    rw [getD_of_length_le _ _ _ (by omega)]
    by_cases hxp : x = p
    · rw [hxp]
      exact hp
    · rw [hf x (by omega)]
      by_cases hxa : x ≤ p + a
      · exact h1 x (by omega) hxa
      · rw [h2 x (by omega)]
        exact getD_of_length_le _ _ _ (by omega)
  · rw [if_neg hj0]
    refine ⟨fun x hx1 hx2 => ?_, fun x hx => ?_⟩
    · by_cases hxp : x = p
      · rw [hxp]
        exact hp
      · rw [hf x (by omega)]
        exact h1 x (by omega) (by omega)
    · rw [hf x (by omega), h2 x (by omega)]
      exact congrArg (fun i => S0.getD i (blank n)) (by omega)

/-- The cell a move to the right lands on, and the right side from there. -/
theorem rightIs_push {S0 : List (Fin n)} {f f' : Int → Fin n} {p : Int} {a j : Nat}
    (hR : RightIs S0 f p a j) (hj : j ≤ S0.length) (hf : ∀ x, p < x → f' x = f x) :
    f (p + 1) = sym S0 a j ∧ RightIs S0 f' (p + 1) (a - 1) (rj a j) := by
  obtain ⟨h1, h2⟩ := hR
  by_cases ha : 0 < a
  · have es : sym S0 a j = blank n := by
      unfold sym
      rw [if_pos ha]
    have er : rj a j = j := by
      unfold rj
      rw [if_pos ha]
    rw [es, er]
    refine ⟨h1 (p + 1) (by omega) (by omega), fun x hx1 hx2 => ?_, fun x hx => ?_⟩
    · rw [hf x (by omega)]
      exact h1 x (by omega) (by omega)
    · rw [hf x (by omega), h2 x (by omega)]
      exact congrArg (fun i => S0.getD i (blank n)) (by omega)
  · have ha0 : a = 0 := by omega
    subst ha0
    have es : sym S0 0 j = S0.getD (S0.length - j) (blank n) := by
      unfold sym
      rw [if_neg (Nat.lt_irrefl 0)]
    have er : rj 0 j = j - 1 := by
      unfold rj
      rw [if_neg (Nat.lt_irrefl 0)]
    rw [es, er]
    refine ⟨?_, fun x hx1 hx2 => by omega, fun x hx => ?_⟩
    · rw [h2 (p + 1) (by omega)]
      exact congrArg (fun i => S0.getD i (blank n)) (by omega)
    · rw [hf x (by omega), h2 x (by omega)]
      by_cases hj0 : j = 0
      · rw [getD_of_length_le _ _ _ (by omega), getD_of_length_le _ _ _ (by omega)]
      · exact congrArg (fun i => S0.getD i (blank n)) (by omega)

/-- After a move to the right: the state, the cell the head is on, and the
    right side from there. -/
theorem push_facts {M : TM m n} {c : PConf m n} {w : Fin n} {q1 : Fin m}
    (hM : M.trans c.q (c.f c.p) = .step w .R q1) {S0 : List (Fin n)} {a j : Nat}
    (hR : RightIs S0 c.f c.p a j) (hj : j ≤ S0.length) :
    (next M c).q = q1 ∧ (next M c).p = c.p + 1 ∧ (next M c).f (next M c).p = sym S0 a j ∧
      RightIs S0 (next M c).f (next M c).p (a - 1) (rj a j) ∧ rj a j ≤ S0.length := by
  have hp : (next M c).p = c.p + 1 := next_p_of_step hM
  obtain ⟨e1, e2⟩ := rightIs_push (f' := (next M c).f) hR hj
    (fun x hx => next_f_of_ne M c (by omega))
  refine ⟨next_q_of_step hM, hp, ?_, ?_, ?_⟩
  · rw [hp, next_f_of_ne M c (by omega)]
    exact e1
  · rw [hp]
    exact e2
  · unfold rj
    split <;> omega

/-- After the cell above has been popped: the head is back, on the symbol it
    pushed. -/
theorem cont_facts {M : TM m n} {c c2 : PConf m n} {w : Fin n} {q1 : Fin m}
    (hM : M.trans c.q (c.f c.p) = .step w .R q1) {S0 : List (Fin n)} {a1 j1 : Nat}
    (hp2 : c2.p = (next M c).p - 1) (hR2 : RightIs S0 c2.f ((next M c).p - 1) a1 j1)
    (hf2 : ∀ x, x < (next M c).p → c2.f x = (next M c).f x) :
    c2.p = c.p ∧ c2.f c2.p = w ∧ RightIs S0 c2.f c2.p a1 j1 ∧
      ∀ x, x < c.p → c2.f x = c.f x := by
  have hp : (next M c).p = c.p + 1 := next_p_of_step hM
  have hp2' : c2.p = c.p := by omega
  refine ⟨hp2', ?_, ?_, fun x hx => ?_⟩
  · rw [hp2', hf2 c.p (by omega)]
    exact next_f_self_of_step hM
  · rw [← hp2] at hR2
    exact hR2
  · rw [hf2 x (by omega)]
    exact next_f_of_ne M c (by omega)

/-- A result of `ex` is what the machine does: it halts, or the head moves
    left of the cell it was on, in the state and with the right side given,
    and nothing left of that cell has changed. -/
theorem ex_sound {M : TM m n} (hP : Pops M) (S0 : List (Fin n)) :
    ∀ (k : Nat) (q : Fin m) (s : Fin n) (a j : Nat) (c : PConf m n),
      c.q = q → c.f c.p = s → RightIs S0 c.f c.p a j → j ≤ S0.length →
      (ex M S0 k q s a j = .halt → HaltsP M c) ∧
      ∀ (q' : Fin m) (a' j' : Nat), ex M S0 k q s a j = .pop q' a' j' →
        ∃ (t : Nat) (c' : PConf m n), 0 < t ∧ Runs M c t c' ∧ c'.q = q' ∧ c'.p = c.p - 1 ∧
          RightIs S0 c'.f (c.p - 1) a' j' ∧ ∀ x, x < c.p → c'.f x = c.f x := by
  intro k
  induction k with
  | zero =>
    intro q s a j c _ _ _ _
    refine ⟨fun h => ?_, fun q' a' j' h => ?_⟩
    · rw [ex_zero] at h
      cases h
    · rw [ex_zero] at h
      cases h
  | succ k ih =>
    intro q s a j c hq hs hR hj
    have hc : M.trans c.q (c.f c.p) = M.trans q s := by rw [hq, hs]
    cases hM : M.trans q s with
    | halt =>
      refine ⟨fun _ => ⟨0, hc.trans hM⟩, fun q' a' j' h => ?_⟩
      rw [ex_halt hM] at h
      cases h
    | step w d q1 =>
      have hnh : ¬ halting M c := fun hh => by
        have h' : M.trans c.q (c.f c.p) = .halt := hh
        rw [hc, hM] at h'
        cases h'
      cases d with
      | L =>
        have hM' : M.trans c.q (c.f c.p) = .step w .L q1 := hc.trans hM
        refine ⟨fun h => ?_, fun q' a' j' h => ?_⟩
        · rw [ex_left hM] at h
          cases h
        · rw [ex_left hM] at h
          injection h with e1 e2 e3
          subst e1 e2 e3
          have hp : (next M c).p = c.p - 1 := by
            have h1 : (next M c).p = c.p + Dir.L.delta := next_p_of_step hM'
            have h2 : Dir.L.delta = -1 := rfl
            omega
          refine ⟨1, next M c, Nat.one_pos, Runs.one hnh, next_q_of_step hM', hp, ?_, ?_⟩
          · refine rightIs_pop hR ?_ (fun x hx => next_f_of_ne M c (by omega))
            rw [next_f_self_of_step hM']
            exact hP q s w q1 hM
          · intro x hx
            exact next_f_of_ne M c (by omega)
      | R =>
        have hM' : M.trans c.q (c.f c.p) = .step w .R q1 := hc.trans hM
        obtain ⟨hq1, hp1, hs1, hR1, hj1⟩ := push_facts hM' hR hj
        obtain ⟨ihH, ihP⟩ := ih q1 (sym S0 a j) (a - 1) (rj a j) (next M c) hq1 hs1 hR1 hj1
        cases hin : ex M S0 k q1 (sym S0 a j) (a - 1) (rj a j) with
        | out =>
          refine ⟨fun h => ?_, fun q' a' j' h => ?_⟩
          · rw [ex_right_out hM hin] at h
            cases h
          · rw [ex_right_out hM hin] at h
            cases h
        | halt =>
          refine ⟨fun _ => (haltsP_of_runs (Runs.one hnh)).2 (ihH hin), fun q' a' j' h => ?_⟩
          rw [ex_right_halt hM hin] at h
          cases h
        | pop q2 a1 j1 =>
          obtain ⟨t1, c2, _, hr1, hq2, hp2, hR2, hf2⟩ := ihP q2 a1 j1 hin
          rw [hp1] at hR2
          have hp1' : c.p + 1 - 1 = (next M c).p - 1 := by omega
          rw [hp1'] at hR2
          obtain ⟨hp2', hs2, hR2', hf2'⟩ := cont_facts hM' hp2 hR2 hf2
          have hj2 : j1 ≤ S0.length := by
            have := (ex_pop_inv M S0 _ _ _ _ _ _ _ _ hin).1
            omega
          obtain ⟨ihH2, ihP2⟩ := ih q2 w a1 j1 c2 hq2 hs2 hR2' hj2
          have hrun : Runs M c (t1 + 1) c2 := (Runs.one hnh).trans hr1
          refine ⟨fun h => ?_, fun q' a' j' h => ?_⟩
          · rw [ex_right_pop hM hin] at h
            exact (haltsP_of_runs hrun).2 (ihH2 h)
          · rw [ex_right_pop hM hin] at h
            obtain ⟨t2, c3, _, hr2, hq3, hp3, hR3, hf3⟩ := ihP2 q' a' j' h
            rw [hp2'] at hR3
            refine ⟨t2 + (t1 + 1), c3, by omega, hrun.trans hr2, hq3, by omega, hR3, ?_⟩
            intro x hx
            rw [hf3 x (by omega)]
            exact hf2' x hx

/-- A run that halts gives a result with some fuel. -/
theorem ex_complete {M : TM m n} (hP : Pops M) (S0 : List (Fin n)) :
    ∀ (T : Nat) (q : Fin m) (s : Fin n) (a j : Nat) (c : PConf m n),
      c.q = q → c.f c.p = s → RightIs S0 c.f c.p a j → j ≤ S0.length → HaltsAt M c T →
      ∃ k, ex M S0 k q s a j ≠ .out := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro q s a j c hq hs hR hj hT
    have hc : M.trans c.q (c.f c.p) = M.trans q s := by rw [hq, hs]
    cases hM : M.trans q s with
    | halt =>
      refine ⟨1, ?_⟩
      rw [ex_halt hM]
      exact Res.halt_ne_out
    | step w d q1 =>
      have hnh : ¬ halting M c := fun hh => by
        have h' : M.trans c.q (c.f c.p) = .halt := hh
        rw [hc, hM] at h'
        cases h'
      cases d with
      | L =>
        refine ⟨1, ?_⟩
        rw [ex_left hM]
        exact Res.pop_ne_out
      | R =>
        have hM' : M.trans c.q (c.f c.p) = .step w .R q1 := hc.trans hM
        obtain ⟨hq1, hp1, hs1, hR1, hj1⟩ := push_facts hM' hR hj
        obtain ⟨hle, hT1⟩ := haltsAt_of_runs (Runs.one hnh) hT
        obtain ⟨k1, hk1⟩ := ih (T - 1) (by omega) q1 (sym S0 a j) (a - 1) (rj a j) (next M c)
          hq1 hs1 hR1 hj1 hT1
        cases hin : ex M S0 k1 q1 (sym S0 a j) (a - 1) (rj a j) with
        | out => exact absurd hin hk1
        | halt =>
          refine ⟨k1 + 1, ?_⟩
          rw [ex_right_halt hM hin]
          exact Res.halt_ne_out
        | pop q2 a1 j1 =>
          obtain ⟨t1, c2, ht1, hr1, hq2, hp2, hR2, hf2⟩ :=
            (ex_sound hP S0 k1 q1 (sym S0 a j) (a - 1) (rj a j) (next M c) hq1 hs1 hR1 hj1).2
              q2 a1 j1 hin
          rw [hp1] at hR2
          have hp1' : c.p + 1 - 1 = (next M c).p - 1 := by omega
          rw [hp1'] at hR2
          obtain ⟨_, hs2, hR2', _⟩ := cont_facts hM' hp2 hR2 hf2
          have hj2 : j1 ≤ S0.length := by
            have := (ex_pop_inv M S0 _ _ _ _ _ _ _ _ hin).1
            omega
          obtain ⟨hle2, hT2⟩ := haltsAt_of_runs hr1 hT1
          obtain ⟨k2, hk2⟩ := ih (T - 1 - t1) (by omega) q2 w a1 j1 c2 hq2 hs2 hR2' hj2 hT2
          refine ⟨max k1 k2 + 1, ?_⟩
          have e1 : ex M S0 (max k1 k2) q1 (sym S0 a j) (a - 1) (rj a j) = .pop q2 a1 j1 :=
            (ex_mono_le M S0 (Nat.le_max_left k1 k2)
              (by rw [hin]; exact Res.pop_ne_out)).trans hin
          rw [ex_right_pop hM e1, ex_mono_le M S0 (Nat.le_max_right k1 k2) hk2]
          exact hk2

/-- With the fuel that is enough, `.halt` means the run halts. -/
theorem spec_halt {M : TM m n} (hP : Pops M) {S0 : List (Fin n)} {c : PConf m n} {q : Fin m}
    {s : Fin n} {a j : Nat} (hq : c.q = q) (hs : c.f c.p = s) (hR : RightIs S0 c.f c.p a j)
    (hj : j ≤ S0.length) (he : ex M S0 (fuel m n (a + j)) q s a j = .halt) : HaltsP M c :=
  (ex_sound hP S0 _ q s a j c hq hs hR hj).1 he

/-- With the fuel that is enough, `.out` means the run never halts. -/
theorem spec_out {M : TM m n} (hP : Pops M) {S0 : List (Fin n)} {c : PConf m n} {q : Fin m}
    {s : Fin n} {a j : Nat} (hq : c.q = q) (hs : c.f c.p = s) (hR : RightIs S0 c.f c.p a j)
    (hj : j ≤ S0.length) (he : ex M S0 (fuel m n (a + j)) q s a j = .out) : ¬ HaltsP M c := by
  intro hh
  obtain ⟨T, hT1, hT2⟩ := exists_first hh
  exact ex_fuel M S0 (ex_complete hP S0 T q s a j c hq hs hR hj ⟨hT1, hT2⟩) he

/-- With the fuel that is enough, `.pop` means the head moves left of the
    cell, with everything left of it as it was. -/
theorem spec_pop {M : TM m n} (hP : Pops M) {S0 : List (Fin n)} {c : PConf m n} {q : Fin m}
    {s : Fin n} {a j : Nat} (hq : c.q = q) (hs : c.f c.p = s) (hR : RightIs S0 c.f c.p a j)
    (hj : j ≤ S0.length) {q' : Fin m} {a' j' : Nat}
    (he : ex M S0 (fuel m n (a + j)) q s a j = .pop q' a' j') :
    ∃ (t : Nat) (c' : PConf m n), 0 < t ∧ Runs M c t c' ∧ c'.q = q' ∧ c'.p = c.p - 1 ∧
      RightIs S0 c'.f c'.p a' j' ∧ (∀ x, x < c.p → c'.f x = c.f x) ∧ j' ≤ S0.length ∧
      (j' = 0 → a' = 0) := by
  obtain ⟨t, c', ht, hr, hq', hp', hR', hf'⟩ :=
    (ex_sound hP S0 _ q s a j c hq hs hR hj).2 q' a' j' he
  obtain ⟨i1, i2, _⟩ := ex_pop_inv M S0 _ _ _ _ _ _ _ _ he
  rw [← hp'] at hR'
  exact ⟨t, c', ht, hr, hq', hp', hR', hf', by omega, i2⟩

/-! ## The blank tape below the input -/

/-- Pop up to `g` blank cells below the tape, from state `q`. -/
def bottom (M : TM m n) (S0 : List (Fin n)) : Nat → Fin m → Nat → Nat → Bool
  | 0, _, _, _ => false
  | g + 1, q, a, j =>
    match ex M S0 (fuel m n (a + j)) q (blank n) a j with
    | .halt => true
    | .out => false
    | .pop q' a' j' => bottom M S0 g q' a' j'

theorem bottom_halt {M : TM m n} {S0 : List (Fin n)} {q : Fin m} {a j : Nat}
    (he : ex M S0 (fuel m n (a + j)) q (blank n) a j = .halt) (g : Nat) :
    bottom M S0 (g + 1) q a j = true := by
  simp only [bottom, he]

theorem bottom_out {M : TM m n} {S0 : List (Fin n)} {q : Fin m} {a j : Nat}
    (he : ex M S0 (fuel m n (a + j)) q (blank n) a j = .out) (g : Nat) :
    bottom M S0 (g + 1) q a j = false := by
  simp only [bottom, he]

theorem bottom_pop {M : TM m n} {S0 : List (Fin n)} {q q' : Fin m} {a j a' j' : Nat}
    (he : ex M S0 (fuel m n (a + j)) q (blank n) a j = .pop q' a' j') (g : Nat) :
    bottom M S0 (g + 1) q a j = bottom M S0 g q' a' j' := by
  simp only [bottom, he]

theorem bottom_mono (M : TM m n) (S0 : List (Fin n)) :
    ∀ (g : Nat) (q : Fin m) (a j : Nat), bottom M S0 g q a j = true →
      bottom M S0 (g + 1) q a j = true := by
  intro g
  induction g with
  | zero =>
    intro q a j h
    exact absurd h Bool.false_ne_true
  | succ g ih =>
    intro q a j h
    cases he : ex M S0 (fuel m n (a + j)) q (blank n) a j with
    | halt => exact bottom_halt he _
    | out =>
      rw [bottom_out he] at h
      exact absurd h Bool.false_ne_true
    | pop q' a' j' =>
      rw [bottom_pop he] at h ⊢
      exact ih q' a' j' h

theorem bottom_mono_le (M : TM m n) (S0 : List (Fin n)) {g g' : Nat} (hg : g ≤ g') {q : Fin m}
    {a j : Nat} (h : bottom M S0 g q a j = true) : bottom M S0 g' q a j = true := by
  induction hg with
  | refl => exact h
  | step _ ih => exact bottom_mono M S0 _ q a j ih

/-- The head is in state `q` on a blank cell with blank cells all the way to
    the left. -/
def Below (S0 : List (Fin n)) (c : PConf m n) (q : Fin m) (a j : Nat) : Prop :=
  c.q = q ∧ (∀ x, x ≤ c.p → c.f x = blank n) ∧ RightIs S0 c.f c.p a j ∧ j ≤ S0.length

/-- A pop on the blank tape leaves the head on the blank tape. -/
theorem below_pop {M : TM m n} (hP : Pops M) {S0 : List (Fin n)} {c : PConf m n} {q : Fin m}
    {a j : Nat} (hB : Below S0 c q a j) {q' : Fin m} {a' j' : Nat}
    (he : ex M S0 (fuel m n (a + j)) q (blank n) a j = .pop q' a' j') :
    ∃ (t : Nat) (c' : PConf m n), 0 < t ∧ Runs M c t c' ∧ Below S0 c' q' a' j' := by
  obtain ⟨hq, hb, hR, hj⟩ := hB
  obtain ⟨t, c', ht, hr, hq', hp', hR', hf', hj', _⟩ :=
    spec_pop hP hq (hb c.p (Int.le_refl _)) hR hj he
  refine ⟨t, c', ht, hr, hq', fun x hx => ?_, hR', hj'⟩
  rw [hf' x (by omega)]
  exact hb x (by omega)

theorem bottom_sound {M : TM m n} (hP : Pops M) (S0 : List (Fin n)) :
    ∀ (g : Nat) (q : Fin m) (a j : Nat) (c : PConf m n), Below S0 c q a j →
      bottom M S0 g q a j = true → HaltsP M c := by
  intro g
  induction g with
  | zero =>
    intro q a j c _ h
    exact absurd h Bool.false_ne_true
  | succ g ih =>
    intro q a j c hB h
    cases he : ex M S0 (fuel m n (a + j)) q (blank n) a j with
    | halt => exact spec_halt hP hB.1 (hB.2.1 c.p (Int.le_refl _)) hB.2.2.1 hB.2.2.2 he
    | out =>
      rw [bottom_out he] at h
      exact absurd h Bool.false_ne_true
    | pop q' a' j' =>
      rw [bottom_pop he] at h
      obtain ⟨t, c', _, hr, hB'⟩ := below_pop hP hB he
      exact (haltsP_of_runs hr).2 (ih q' a' j' c' hB' h)

/-- A run that halts on the blank tape does so after some number of pops. -/
theorem bottom_some {M : TM m n} (hP : Pops M) (S0 : List (Fin n)) :
    ∀ (T : Nat) (q : Fin m) (a j : Nat) (c : PConf m n), Below S0 c q a j → HaltsAt M c T →
      ∃ g, bottom M S0 g q a j = true := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro q a j c hB hT
    cases he : ex M S0 (fuel m n (a + j)) q (blank n) a j with
    | halt => exact ⟨1, bottom_halt he 0⟩
    | out =>
      exact absurd ⟨T, hT.halt⟩
        (spec_out hP hB.1 (hB.2.1 c.p (Int.le_refl _)) hB.2.2.1 hB.2.2.2 he)
    | pop q' a' j' =>
      obtain ⟨t, c', ht, hr, hB'⟩ := below_pop hP hB he
      obtain ⟨_, hT'⟩ := haltsAt_of_runs hr hT
      obtain ⟨g, hg⟩ := ih (T - t) (by omega) q' a' j' c' hB' hT'
      exact ⟨g + 1, by rw [bottom_pop he]; exact hg⟩

/-! ## A halting run pops few blank cells -/

/-- One pop on the blank tape as a partial map on (state, blank cells ahead,
    input cells ahead). -/
def bstep (M : TM m n) (S0 : List (Fin n)) (x : Fin m × Nat × Nat) :
    Option (Fin m × Nat × Nat) :=
  match ex M S0 (fuel m n (x.2.1 + x.2.2)) x.1 (blank n) x.2.1 x.2.2 with
  | .pop q' a' j' => some (q', a', j')
  | _ => none

theorem bstep_pop {M : TM m n} {S0 : List (Fin n)} {q q' : Fin m} {a j a' j' : Nat}
    (he : ex M S0 (fuel m n (a + j)) q (blank n) a j = .pop q' a' j') :
    bstep M S0 (q, a, j) = some (q', a', j') := by
  show (match ex M S0 (fuel m n (a + j)) q (blank n) a j with
    | .pop q' a' j' => some (q', a', j')
    | _ => none) = _
  rw [he]

theorem bstep_halt {M : TM m n} {S0 : List (Fin n)} {q : Fin m} {a j : Nat}
    (he : ex M S0 (fuel m n (a + j)) q (blank n) a j = .halt) :
    bstep M S0 (q, a, j) = none := by
  show (match ex M S0 (fuel m n (a + j)) q (blank n) a j with
    | .pop q' a' j' => some (q', a', j')
    | _ => none) = _
  rw [he]

theorem bstep_out {M : TM m n} {S0 : List (Fin n)} {q : Fin m} {a j : Nat}
    (he : ex M S0 (fuel m n (a + j)) q (blank n) a j = .out) :
    bstep M S0 (q, a, j) = none := by
  show (match ex M S0 (fuel m n (a + j)) q (blank n) a j with
    | .pop q' a' j' => some (q', a', j')
    | _ => none) = _
  rw [he]

theorem bstep_inv {M : TM m n} {S0 : List (Fin n)} {q q' : Fin m} {a j a' j' : Nat}
    (h : bstep M S0 (q, a, j) = some (q', a', j')) :
    ex M S0 (fuel m n (a + j)) q (blank n) a j = .pop q' a' j' := by
  cases he : ex M S0 (fuel m n (a + j)) q (blank n) a j with
  | halt =>
    rw [bstep_halt he] at h
    cases h
  | out =>
    rw [bstep_out he] at h
    cases h
  | pop q2 a2 j2 =>
    rw [bstep_pop he] at h
    injection h with h
    injection h with e1 h
    injection h with e2 e3
    rw [e1, e2, e3]

theorem iter_succ_some {α : Type} {g : α → Option α} {s s' : α} (h : g s = some s') (k : Nat) :
    Orbit.iter g (k + 1) s = Orbit.iter g k s' := by
  simp only [Orbit.iter, h]

theorem iter_succ_none {α : Type} {g : α → Option α} {s : α} (h : g s = none) (k : Nat) :
    Orbit.iter g (k + 1) s = none := by
  simp only [Orbit.iter, h]

/-- The first number of pops at which `bottom` succeeds is one more than the
    length of the chain of pops, which ends there. -/
theorem bottom_first (M : TM m n) (S0 : List (Fin n)) :
    ∀ (i : Nat) (q : Fin m) (a j : Nat), bottom M S0 (i + 1) q a j = true →
      (∀ g, g < i + 1 → bottom M S0 g q a j = false) →
      ∃ y, Orbit.iter (bstep M S0) i (q, a, j) = some y ∧ bstep M S0 y = none := by
  intro i
  induction i with
  | zero =>
    intro q a j h _
    cases he : ex M S0 (fuel m n (a + j)) q (blank n) a j with
    | halt => exact ⟨(q, a, j), rfl, bstep_halt he⟩
    | out =>
      rw [bottom_out he] at h
      exact absurd h Bool.false_ne_true
    | pop q' a' j' =>
      rw [bottom_pop he] at h
      exact absurd h Bool.false_ne_true
  | succ i ih =>
    intro q a j h hmin
    cases he : ex M S0 (fuel m n (a + j)) q (blank n) a j with
    | halt =>
      have := hmin (i + 1) (by omega)
      rw [bottom_halt he] at this
      exact absurd this.symm Bool.false_ne_true
    | out =>
      rw [bottom_out he] at h
      exact absurd h Bool.false_ne_true
    | pop q' a' j' =>
      rw [bottom_pop he] at h
      obtain ⟨y, hy, hyn⟩ := ih q' a' j' h (fun g hg => by
        have := hmin (g + 1) (by omega)
        rw [bottom_pop he] at this
        exact this)
      exact ⟨y, by rw [iter_succ_some (bstep_pop he)]; exact hy, hyn⟩

/-- Along a chain of pops the input ahead does not grow, and once it is used
    up no blank cells are counted. -/
theorem orbit_inv (M : TM m n) (S0 : List (Fin n)) :
    ∀ (r : Nat) (q : Fin m) (a j : Nat) (z : Fin m × Nat × Nat),
      Orbit.iter (bstep M S0) r (q, a, j) = some z →
      z.2.2 ≤ j ∧ ((j = 0 → a = 0) → z.2.2 = 0 → z.2.1 = 0) := by
  intro r
  induction r with
  | zero =>
    intro q a j z h
    have e : (q, a, j) = z := Option.some.inj h
    rw [← e]
    exact ⟨Nat.le_refl _, fun h0 => h0⟩
  | succ r ih =>
    intro q a j z h
    cases hb : bstep M S0 (q, a, j) with
    | none =>
      rw [iter_succ_none hb] at h
      cases h
    | some x' =>
      obtain ⟨q', a', j'⟩ := x'
      rw [iter_succ_some hb] at h
      obtain ⟨i1, i2, _⟩ := ex_pop_inv M S0 _ _ _ _ _ _ _ _ (bstep_inv hb)
      obtain ⟨c1, c2⟩ := ih q' a' j' z h
      exact ⟨by omega, fun _ => c2 i2⟩

/-- A pop that gives back all the input does the same with more blank cells
    above. -/
theorem bstep_shift (M : TM m n) (S0 : List (Fin n)) {q q' : Fin m} {a a' j : Nat} (hj : 0 < j)
    (h : bstep M S0 (q, a, j) = some (q', a', j)) :
    a' = a + 1 ∧ ∀ δ, bstep M S0 (q, a + δ, j) = some (q', a' + δ, j) := by
  obtain ⟨e1, e2⟩ := ex_shift M S0 _ _ _ _ _ _ _ hj (bstep_inv h)
  refine ⟨e1, fun δ => bstep_pop ?_⟩
  have hne : ex M S0 (fuel m n (a + j)) q (blank n) (a + δ) j ≠ .out := by
    rw [e2 δ]
    exact Res.pop_ne_out
  rw [ex_agree M S0 (ex_fuel M S0 ⟨_, hne⟩) hne]
  exact e2 δ

/-- A chain of pops that gives back all the input does the same with more
    blank cells above. -/
theorem orbit_shift (M : TM m n) (S0 : List (Fin n)) {j : Nat} (hj : 0 < j) :
    ∀ (d : Nat) (q : Fin m) (a : Nat) (q' : Fin m) (a' : Nat),
      Orbit.iter (bstep M S0) d (q, a, j) = some (q', a', j) →
      a' = a + d ∧ ∀ δ, Orbit.iter (bstep M S0) d (q, a + δ, j) = some (q', a' + δ, j) := by
  intro d
  induction d with
  | zero =>
    intro q a q' a' h
    have e : (q, a, j) = (q', a', j) := Option.some.inj h
    injection e with e1 e
    injection e with e2 _
    subst e1 e2
    exact ⟨rfl, fun δ => rfl⟩
  | succ d ih =>
    intro q a q' a' h
    cases hb : bstep M S0 (q, a, j) with
    | none =>
      rw [iter_succ_none hb] at h
      cases h
    | some x' =>
      obtain ⟨q1, a1, j1⟩ := x'
      rw [iter_succ_some hb] at h
      obtain ⟨i1, _, _⟩ := ex_pop_inv M S0 _ _ _ _ _ _ _ _ (bstep_inv hb)
      have c1 : j ≤ j1 := (orbit_inv M S0 d q1 a1 j1 _ h).1
      have ej : j1 = j := by omega
      subst ej
      obtain ⟨f1, f2⟩ := bstep_shift M S0 hj hb
      obtain ⟨g1, g2⟩ := ih q1 a1 q' a' h
      refine ⟨by omega, fun δ => ?_⟩
      rw [iter_succ_some (f2 δ)]
      exact g2 δ

/-- A chain of pops that comes back to its state with all the input ahead
    goes round for ever. -/
theorem orbit_period (M : TM m n) (S0 : List (Fin n)) {j d : Nat} {q : Fin m} {a : Nat}
    (h : ∀ δ, Orbit.iter (bstep M S0) d (q, a + δ, j) = some (q, a + d + δ, j)) :
    ∀ r, Orbit.iter (bstep M S0) (r * d) (q, a, j) = some (q, a + r * d, j) := by
  intro r
  induction r with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ r ih =>
    have e : (r + 1) * d = r * d + d := Nat.succ_mul r d
    rw [e, Orbit.iter_add, ih]
    show Orbit.iter (bstep M S0) d (q, a + r * d, j) = _
    rw [h (r * d)]
    have e' : a + d + r * d = a + (r * d + d) := by omega
    rw [e']

/-- A state and a number of input cells as one number. -/
def code (L : Nat) : Option (Fin m × Nat × Nat) → Nat
  | some z => z.2.2 + (L + 1) * z.1.val
  | none => 0

omit [NeZero n] in
theorem code_lt (L : Nat) (z : Fin m × Nat × Nat) (h : z.2.2 ≤ L) :
    code L (some z) < m * (L + 1) := by
  have h1 : (L + 1) * (z.1.val + 1) ≤ (L + 1) * m := Nat.mul_le_mul_left (L + 1) z.1.isLt
  rw [Nat.mul_succ] at h1
  have h2 : m * (L + 1) = (L + 1) * m := Nat.mul_comm _ _
  show z.2.2 + (L + 1) * z.1.val < m * (L + 1)
  omega

omit [NeZero n] in
theorem code_inj (L : Nat) (z z' : Fin m × Nat × Nat) (h : z.2.2 ≤ L) (h' : z'.2.2 ≤ L)
    (e : code L (some z) = code L (some z')) : z.1 = z'.1 ∧ z.2.2 = z'.2.2 := by
  have e' : z.2.2 + (L + 1) * z.1.val = z'.2.2 + (L + 1) * z'.1.val := e
  have ej : z.2.2 = z'.2.2 := by
    have := congrArg (· % (L + 1)) e'
    simp only [Nat.add_mul_mod_self_left] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have ev : z.1.val = z'.1.val := by
    have := congrArg (· / (L + 1)) e'
    simp only [Nat.add_mul_div_left _ _ (Nat.succ_pos L)] at this
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at this
    omega
  exact ⟨Fin.ext ev, ej⟩

/-- If any number of pops on the blank tape reaches a halt, at most
    `m · (|S0| + 1)` do. -/
theorem bottom_bound (M : TM m n) (S0 : List (Fin n)) {q : Fin m} {a j : Nat}
    (hj : j ≤ S0.length) (h0 : j = 0 → a = 0) (h : ∃ g, bottom M S0 g q a j = true) :
    bottom M S0 (m * (S0.length + 1) + 1) q a j = true := by
  obtain ⟨g0, hg0, hmin⟩ := exists_first h
  cases g0 with
  | zero => exact absurd hg0 Bool.false_ne_true
  | succ i =>
    obtain ⟨y, hy, hyn⟩ := bottom_first M S0 i q a j hg0 (fun g hg => by
      cases hb : bottom M S0 g q a j with
      | false => rfl
      | true => exact absurd hb (hmin g hg))
    by_cases hi : i ≤ m * (S0.length + 1)
    · exact bottom_mono_le M S0 (by omega) hg0
    · exfalso
      -- Every state of the chain up to its end.
      have hdef : ∀ r, r ≤ i → ∃ z, Orbit.iter (bstep M S0) r (q, a, j) = some z := by
        intro r hr
        cases hz : Orbit.iter (bstep M S0) r (q, a, j) with
        | some z => exact ⟨z, rfl⟩
        | none =>
          have := Orbit.iter_none_add (bstep M S0) hz (i - r)
          rw [show r + (i - r) = i by omega, hy] at this
          cases this
      -- Two of the first states agree in state and input.
      obtain ⟨r1, r2, h12, h2P, hcode⟩ := exists_repeat_nat (m * (S0.length + 1))
        (fun r => code S0.length (Orbit.iter (bstep M S0) r (q, a, j)))
        (fun r hr => by
          obtain ⟨z, hz⟩ := hdef r (by omega)
          rw [hz]
          have := (orbit_inv M S0 r q a j z hz).1
          exact code_lt S0.length z (by omega))
      obtain ⟨z1, hz1⟩ := hdef r1 (by omega)
      obtain ⟨z2, hz2⟩ := hdef r2 (by omega)
      obtain ⟨b1, b2⟩ := orbit_inv M S0 r1 q a j z1 hz1
      obtain ⟨b3, b4⟩ := orbit_inv M S0 r2 q a j z2 hz2
      have hcode' : code S0.length (some z1) = code S0.length (some z2) := by
        rw [← hz1, ← hz2]
        exact hcode
      obtain ⟨eq, ej⟩ := code_inj S0.length z1 z2 (by omega) (by omega) hcode'
      obtain ⟨qq, a1, jj⟩ := z1
      obtain ⟨qq', a2, jj'⟩ := z2
      have eq : qq = qq' := eq
      have ej : jj = jj' := ej
      subst eq ej
      -- From the first of the two the chain reaches the second, and it ends.
      have hd : Orbit.iter (bstep M S0) (r2 - r1) (qq, a1, jj) = some (qq, a2, jj) := by
        have := Orbit.iter_add (bstep M S0) r1 (r2 - r1) (q, a, j)
        rw [show r1 + (r2 - r1) = r2 by omega, hz2, hz1] at this
        exact this.symm
      have hend : Orbit.iter (bstep M S0) (i + 1 - r1) (qq, a1, jj) = none := by
        have h1 : Orbit.iter (bstep M S0) (i + 1) (q, a, j) = none := by
          rw [Orbit.iter_add, hy]
          exact iter_succ_none hyn 0
        have := Orbit.iter_add (bstep M S0) r1 (i + 1 - r1) (q, a, j)
        rw [show r1 + (i + 1 - r1) = i + 1 by omega, h1, hz1] at this
        exact this.symm
      by_cases hjj : jj = 0
      · have ea1 : a1 = 0 := b2 h0 hjj
        have ea2 : a2 = 0 := b4 h0 hjj
        rw [ea1, ea2] at hd
        rw [ea1] at hend
        exact Orbit.iter_ne_none_of_cycle (bstep M S0) (show 0 < r2 - r1 by omega) hd _ hend
      · obtain ⟨ea, hsh⟩ := orbit_shift M S0 (show 0 < jj by omega) (r2 - r1) qq a1 qq a2 hd
        have hper := orbit_period M S0 (j := jj) (d := r2 - r1) (q := qq) (a := a1)
          (fun δ => by rw [hsh δ, ea])
        have hle : i + 1 - r1 ≤ (i + 1 - r1) * (r2 - r1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hnone := Orbit.iter_none_add (bstep M S0) hend
          ((i + 1 - r1) * (r2 - r1) - (i + 1 - r1))
        rw [show i + 1 - r1 + ((i + 1 - r1) * (r2 - r1) - (i + 1 - r1)) =
          (i + 1 - r1) * (r2 - r1) by omega, hper (i + 1 - r1)] at hnone
        cases hnone

/-- On the blank tape, `bottom` with `m · (|S0| + 1) + 1` pops decides. -/
theorem bottom_spec {M : TM m n} (hP : Pops M) (S0 : List (Fin n)) {q : Fin m} {a j : Nat}
    {c : PConf m n} (hB : Below S0 c q a j) (h0 : j = 0 → a = 0) :
    bottom M S0 (m * (S0.length + 1) + 1) q a j = true ↔ HaltsP M c := by
  constructor
  · exact bottom_sound hP S0 _ q a j c hB
  · intro hh
    obtain ⟨T, hT1, hT2⟩ := exists_first hh
    exact bottom_bound M S0 hB.2.2.2 h0 (bottom_some hP S0 T q a j c hB ⟨hT1, hT2⟩)

/-! ## The decider -/

/-- Pop the left half of the tape cell by cell, and then the blank tape
    below it. -/
def down (M : TM m n) (S0 : List (Fin n)) : List (Fin n) → Fin m → Fin n → Nat → Nat → Bool
  | [], q, s, a, j =>
    match ex M S0 (fuel m n (a + j)) q s a j with
    | .halt => true
    | .out => false
    | .pop q' a' j' => bottom M S0 (m * (S0.length + 1) + 1) q' a' j'
  | l :: L, q, s, a, j =>
    match ex M S0 (fuel m n (a + j)) q s a j with
    | .halt => true
    | .out => false
    | .pop q' a' j' => down M S0 L q' l a' j'

/-- Left of cell `p` the tape `f` holds the list `L`, nearest cell first, and
    then blanks. -/
def LeftIs (L : List (Fin n)) (f : Int → Fin n) (p : Int) : Prop :=
  ∀ x : Int, x < p → f x = L.getD (p - x - 1).toNat (blank n)

theorem down_spec {M : TM m n} (hP : Pops M) (S0 : List (Fin n)) :
    ∀ (L : List (Fin n)) (q : Fin m) (s : Fin n) (a j : Nat) (c : PConf m n),
      c.q = q → c.f c.p = s → RightIs S0 c.f c.p a j → j ≤ S0.length → LeftIs L c.f c.p →
      (down M S0 L q s a j = true ↔ HaltsP M c) := by
  intro L
  induction L with
  | nil =>
    intro q s a j c hq hs hR hj hL
    cases he : ex M S0 (fuel m n (a + j)) q s a j with
    | halt =>
      have e : down M S0 [] q s a j = true := by simp only [down, he]
      rw [e]
      exact ⟨fun _ => spec_halt hP hq hs hR hj he, fun _ => rfl⟩
    | out =>
      have e : down M S0 [] q s a j = false := by simp only [down, he]
      rw [e]
      exact ⟨fun h => absurd h Bool.false_ne_true,
        fun h => absurd h (spec_out hP hq hs hR hj he)⟩
    | pop q' a' j' =>
      have e : down M S0 [] q s a j = bottom M S0 (m * (S0.length + 1) + 1) q' a' j' := by
        simp only [down, he]
      rw [e]
      obtain ⟨t, c', _, hr, hq', hp', hR', hf', hj', h0'⟩ := spec_pop hP hq hs hR hj he
      have hB : Below S0 c' q' a' j' := by
        refine ⟨hq', fun x hx => ?_, hR', hj'⟩
        rw [hf' x (by omega), hL x (by omega)]
        rfl
      exact (bottom_spec hP S0 hB h0').trans (haltsP_of_runs hr).symm
  | cons l L ih =>
    intro q s a j c hq hs hR hj hL
    cases he : ex M S0 (fuel m n (a + j)) q s a j with
    | halt =>
      have e : down M S0 (l :: L) q s a j = true := by simp only [down, he]
      rw [e]
      exact ⟨fun _ => spec_halt hP hq hs hR hj he, fun _ => rfl⟩
    | out =>
      have e : down M S0 (l :: L) q s a j = false := by simp only [down, he]
      rw [e]
      exact ⟨fun h => absurd h Bool.false_ne_true,
        fun h => absurd h (spec_out hP hq hs hR hj he)⟩
    | pop q' a' j' =>
      have e : down M S0 (l :: L) q s a j = down M S0 L q' l a' j' := by
        simp only [down, he]
      rw [e]
      obtain ⟨t, c', _, hr, hq', hp', hR', hf', hj', _⟩ := spec_pop hP hq hs hR hj he
      have hs' : c'.f c'.p = l := by
        rw [hf' c'.p (by omega), hL c'.p (by omega)]
        have e0 : (c.p - c'.p - 1).toNat = 0 := by omega
        rw [e0]
        rfl
      have hL' : LeftIs L c'.f c'.p := by
        intro x hx
        rw [hf' x (by omega), hL x (by omega)]
        have e1 : (c.p - x - 1).toNat = (c'.p - x - 1).toNat + 1 := by omega
        rw [e1]
        rfl
      exact (ih q' l a' j' c' hq' hs' hR' hj' hL').trans (haltsP_of_runs hr).symm

/-- The halting decider for a machine every left move of which writes a
    blank. -/
def decideLeft (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  down M t.right t.left q t.head 0 t.right.length

/-- Halting is decidable, from every state and every finite-support tape, for
    every machine every left move of which writes a blank. -/
theorem machineDecidedBy_left (M : TM m n) (hP : Pops M) :
    MachineDecidedBy M (decideLeft M) := by
  intro q t
  have hspec := down_spec hP t.right t.left q t.head 0 t.right.length (PConf.ofTape q 0 t) rfl
    (t.cell_self 0)
    ⟨fun x hx1 hx2 => by
        have h1 : (PConf.ofTape q 0 t).p = 0 := rfl
        omega,
      fun x hx => by
        have h1 : (PConf.ofTape q 0 t).p = 0 := rfl
        show t.cell 0 x = _
        unfold Tape.cell
        rw [if_neg (by omega), if_neg (by omega)]
        exact congrArg (fun i => t.right.getD i (blank n)) (by omega)⟩
    (Nat.le_refl _)
    (fun x hx => by
      have h1 : (PConf.ofTape q 0 t).p = 0 := rfl
      show t.cell 0 x = _
      unfold Tape.cell
      rw [if_neg (by omega), if_pos (by omega)]
      exact congrArg (fun i => t.left.getD i (blank n)) (by omega))
  refine hspec.trans ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, PConf.run_of_halting M k q t 0 hk⟩
  · rintro ⟨k, hk⟩
    exact PConf.halting_of_run M k q t 0 hk

/-! ## Either direction -/

/-- The decider for a machine every left move of which writes a blank, or
    every right move. -/
def decide (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  if popsB M then decideLeft M q t else decideLeft M.reflect q t.reflect

/-- Halting is decidable for every machine all of whose moves in one
    direction write a blank. -/
theorem machineDecidedBy (M : TM m n) (h : (popsB M || popsB M.reflect) = true) :
    MachineDecidedBy M (decide M) := by
  intro q t
  unfold decide
  cases hL : popsB M with
  | true =>
    simp only [if_true]
    exact machineDecidedBy_left M (pops_of_check M hL) q t
  | false =>
    rw [hL, Bool.false_or] at h
    simp only [Bool.false_eq_true, if_false]
    exact (machineDecidedBy_left M.reflect (pops_of_check M.reflect h) q t.reflect).trans
      (haltsFrom_reflect M q t)

/-- The machines all of whose moves in one direction write a blank, as a
    family. -/
def family : Family m n where
  test M := popsB M || popsB M.reflect
  decide := decide
  sound := machineDecidedBy

end Pushdown

end Utmost
