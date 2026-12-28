import Utmost.Absorb
import Utmost.Frontier

/-!
# Machines that cannot write beyond the tape they were given

This file decides halting for the machines whose visits to the blank tape
beyond the cells they were given either do not come back or leave that tape
blank. It is stated for any number of states and symbols. The machines in
which every instruction that reads a blank writes one are a special case, and
so are the machines of `Utmost/Absorb.lean`, whose visits never come back.

**The condition** (`Fence M`, boolean test `fenceB`), for the right side. Take
a state `p` that some move to the right leads to, and follow it over blank
cells from the first cell beyond. It passes (`passB`) in one of three ways.

- It halts or moves right at each of its first `m` steps, hence for ever
  (`Absorb.soak`). Whatever it writes, the head does not come back.
- The walk that follows the blank instructions and stops at the first
  non-blank write (`walk`) halts, or steps back onto the cell it came from,
  within `fuel m = m (m + 3) + 1` steps. Then every cell beyond is blank
  again.
- The walk goes on for ever (`cert`): among its first `m + 1` configurations
  two are in the same state, the later one not nearer. From there the walk
  repeats itself, shifted outward (`never_of_shift`), so it neither halts nor
  comes back, and it writes only blanks.

The family asks this of the machine and of its mirror image.

**The argument.** Take the cells the tape was given on, `h` of them, and call
a time *good* when the head is on them and every other cell is blank
(`Good`). Time `0` is good. From a good time that is not the last, the next
step stays on the cells, which is a good time again, or it steps off, into a
state that passes; then the run halts within `fuel m + m` steps, or it is
back on the cells within `fuel m` steps with the tape beyond blank, a good
time (`visit`, `progress`). A configuration at a good time is determined by
its state, the place of the head and the `h` cells, and a run that halts is
never in the same configuration twice, so it has at most `m · h · n ^ h` good
times. So a run that halts takes fewer than
`(fuel m + 1) · m · h · n ^ h + fuel m + m` steps (`time_lt`), and the decider
runs the machine that long.

**The same machines as `examples/structure.rs`.** The test there (`fence`)
follows the same walk for `m (m + 3) + 1` steps and counts a walk that has
not ended by then as one that never comes back. Here that case needs the
certificate. It is always there: if the walk runs that long, take two of its
first `m + 1` configurations in the same state, `d` steps apart. Were the
later one nearer, the walk would repeat with every `d` steps bringing it at
least one cell nearer, and it starts fewer than `m` cells out, so it would be
back within `m + m · m` steps. A walk that only moves out and writes a
non-blank passes there if it then halts or runs away and fails if it then
turns; here the first two are the `soak` case and the third makes the walk
end with a non-blank write. This paragraph is argued and not proved in Lean,
and nothing in the theorem rests on it. The two tests were compared on every
orbit of `(3, 2)` (153,929, of which 73,704 pass and 2,983 need the
certificate) and on 140,000 random tables of `(4, 2)`, `(3, 3)`, `(5, 2)` and
`(6, 3)`, with no difference.
-/

namespace Utmost

namespace Fenced

open PConf

variable {m n : Nat} [NeZero n]

/-! ## The walk over blank cells -/

/-- How a walk over blank cells ends. -/
inductive Out where
  /-- On a halting instruction. -/
  | halt
  /-- By a move back onto the cell it came from. -/
  | back
  /-- With a non-blank write. -/
  | bad
  /-- Not within the steps it was given. -/
  | more
  deriving DecidableEq

/-- Steps a visit is followed for. -/
def fuel (m : Nat) : Nat := m * (m + 3) + 1

/-- Follow state `q` over blank cells, `a` cells beyond the first, for up to
    `k` steps, as long as it writes blanks. -/
def walk (M : TM m n) : Nat → Fin m → Nat → Out
  | 0, _, _ => .more
  | k + 1, q, a =>
    match M.trans q (blank n) with
    | .halt => .halt
    | .step w d q' =>
      if w = blank n then
        match d with
        | .R => walk M k q' (a + 1)
        | .L =>
          match a with
          | 0 => .back
          | a' + 1 => walk M k q' a'
      else .bad

theorem walk_succ_halt {M : TM m n} {k : Nat} {q : Fin m} {a : Nat}
    (h : M.trans q (blank n) = .halt) : walk M (k + 1) q a = .halt := by
  simp only [walk, h]

theorem walk_succ_R {M : TM m n} {k : Nat} {q q' : Fin m} {a : Nat} {w : Fin n}
    (h : M.trans q (blank n) = .step w .R q') (hw : w = blank n) :
    walk M (k + 1) q a = walk M k q' (a + 1) := by
  simp only [walk, h]
  rw [if_pos hw]

theorem walk_succ_L0 {M : TM m n} {k : Nat} {q q' : Fin m} {w : Fin n}
    (h : M.trans q (blank n) = .step w .L q') (hw : w = blank n) :
    walk M (k + 1) q 0 = .back := by
  simp only [walk, h]
  rw [if_pos hw]

theorem walk_succ_L {M : TM m n} {k : Nat} {q q' : Fin m} {a : Nat} {w : Fin n}
    (h : M.trans q (blank n) = .step w .L q') (hw : w = blank n) :
    walk M (k + 1) q (a + 1) = walk M k q' a := by
  simp only [walk, h]
  rw [if_pos hw]

theorem walk_succ_bad {M : TM m n} {k : Nat} {q q' : Fin m} {a : Nat} {w : Fin n} {d : Dir}
    (h : M.trans q (blank n) = .step w d q') (hw : w ≠ blank n) :
    walk M (k + 1) q a = .bad := by
  simp only [walk, h]
  rw [if_neg hw]

omit [NeZero n] in
/-- A step that writes what the cell held leaves the tape as it was. -/
theorem next_f_same {M : TM m n} {c : PConf m n} {w : Fin n} {d : Dir} {q' : Fin m}
    (h : M.trans c.q (c.f c.p) = .step w d q') (hw : w = c.f c.p) (x : Int) :
    (next M c).f x = c.f x := by
  by_cases hx : x = c.p
  · rw [hx, next_f_self_of_step h, hw]
  · exact next_f_of_ne M c hx

/-- A walk that ends on a halting instruction: the run halts within its
    steps. `P` is the first cell beyond. -/
theorem walk_halt {M : TM m n} (P : Int) :
    ∀ (k : Nat) (c : PConf m n) (a : Nat), c.p = P + a → (∀ x, P ≤ x → c.f x = blank n) →
      walk M k c.q a = .halt → ∃ j, j < k ∧ halting M (iter M j c)
  | 0, _, _, _, _, h => nomatch h
  | k + 1, c, a, hp, hb, h => by
    have hread : c.f c.p = blank n := hb _ (by omega)
    cases hM : M.trans c.q (blank n) with
    | halt =>
      refine ⟨0, Nat.succ_pos k, ?_⟩
      show M.trans c.q (c.f c.p) = .halt
      rw [hread]
      exact hM
    | step w d q' =>
      have hM' : M.trans c.q (c.f c.p) = .step w d q' := by rw [hread]; exact hM
      by_cases hw : w = blank n
      · have hq : (next M c).q = q' := next_q_of_step hM'
        have hbn : ∀ x, P ≤ x → (next M c).f x = blank n := fun x hx => by
          rw [next_f_same hM' (hw.trans hread.symm)]
          exact hb x hx
        have hpn : (next M c).p = c.p + d.delta := next_p_of_step hM'
        cases d with
        | R =>
          rw [walk_succ_R hM hw] at h
          have hd : Dir.R.delta = 1 := rfl
          obtain ⟨j, hj, hh⟩ := walk_halt P k (next M c) (a + 1) (by omega) hbn
            (by rw [hq]; exact h)
          exact ⟨j + 1, by omega, by rw [iter_succ']; exact hh⟩
        | L =>
          cases a with
          | zero =>
            rw [walk_succ_L0 hM hw] at h
            exact nomatch h
          | succ a' =>
            rw [walk_succ_L hM hw] at h
            have hd : Dir.L.delta = -1 := rfl
            obtain ⟨j, hj, hh⟩ := walk_halt P k (next M c) a' (by omega) hbn
              (by rw [hq]; exact h)
            exact ⟨j + 1, by omega, by rw [iter_succ']; exact hh⟩
      · rw [walk_succ_bad hM hw] at h
        exact nomatch h

/-- A walk that ends by a move back: the run steps onto the last cell before
    `P` within the walk's steps, without halting before, and the tape is what
    it was. -/
theorem walk_back {M : TM m n} (P : Int) :
    ∀ (k : Nat) (c : PConf m n) (a : Nat), c.p = P + a → (∀ x, P ≤ x → c.f x = blank n) →
      walk M k c.q a = .back →
      ∃ j, j < k ∧ (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧ (iter M (j + 1) c).p = P - 1 ∧
        ∀ x, (iter M (j + 1) c).f x = c.f x
  | 0, _, _, _, _, h => nomatch h
  | k + 1, c, a, hp, hb, h => by
    have hread : c.f c.p = blank n := hb _ (by omega)
    cases hM : M.trans c.q (blank n) with
    | halt =>
      rw [walk_succ_halt hM] at h
      exact nomatch h
    | step w d q' =>
      have hM' : M.trans c.q (c.f c.p) = .step w d q' := by rw [hread]; exact hM
      have hnh : ¬ halting M c := fun hh => by
        have : M.trans c.q (c.f c.p) = .halt := hh
        rw [hM'] at this
        exact nomatch this
      by_cases hw : w = blank n
      · have hq : (next M c).q = q' := next_q_of_step hM'
        have hsame : ∀ x, (next M c).f x = c.f x := next_f_same hM' (hw.trans hread.symm)
        have hbn : ∀ x, P ≤ x → (next M c).f x = blank n := fun x hx => by
          rw [hsame]
          exact hb x hx
        have hpn : (next M c).p = c.p + d.delta := next_p_of_step hM'
        -- What the walk from the next configuration gives, moved one step on.
        have lift : ∀ j, j < k → (∀ i, i ≤ j → ¬ halting M (iter M i (next M c))) →
            (iter M (j + 1) (next M c)).p = P - 1 →
            (∀ x, (iter M (j + 1) (next M c)).f x = (next M c).f x) →
            ∃ j, j < k + 1 ∧ (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
              (iter M (j + 1) c).p = P - 1 ∧ ∀ x, (iter M (j + 1) c).f x = c.f x := by
          intro j hj h1 h2 h3
          refine ⟨j + 1, by omega, ?_, by rw [iter_succ']; exact h2, fun x => by
            rw [iter_succ', h3 x, hsame x]⟩
          intro i hi
          cases i with
          | zero => exact hnh
          | succ i =>
            rw [iter_succ']
            exact h1 i (by omega)
        cases d with
        | R =>
          rw [walk_succ_R hM hw] at h
          have hd : Dir.R.delta = 1 := rfl
          obtain ⟨j, hj, h1, h2, h3⟩ := walk_back P k (next M c) (a + 1) (by omega) hbn
            (by rw [hq]; exact h)
          exact lift j hj h1 h2 h3
        | L =>
          have hd : Dir.L.delta = -1 := rfl
          cases a with
          | zero =>
            refine ⟨0, Nat.succ_pos k, ?_, ?_, hsame⟩
            · intro i hi
              have e : i = 0 := by omega
              rw [e]
              exact hnh
            · show (next M c).p = P - 1
              omega
          | succ a' =>
            rw [walk_succ_L hM hw] at h
            obtain ⟨j, hj, h1, h2, h3⟩ := walk_back P k (next M c) a' (by omega) hbn
              (by rw [hq]; exact h)
            exact lift j hj h1 h2 h3
      · rw [walk_succ_bad hM hw] at h
        exact nomatch h

/-! ## The walk as an orbit, and walks that never end -/

/-- One step of the walk on pairs (state, cells beyond the first): defined
    while the walk goes on. -/
def stepW (M : TM m n) : Fin m × Nat → Option (Fin m × Nat)
  | (q, a) =>
    match M.trans q (blank n) with
    | .halt => none
    | .step w d q' =>
      if w = blank n then
        match d with
        | .R => some (q', a + 1)
        | .L =>
          match a with
          | 0 => none
          | a' + 1 => some (q', a')
      else none

theorem stepW_halt {M : TM m n} {q : Fin m} {a : Nat} (h : M.trans q (blank n) = .halt) :
    stepW M (q, a) = none := by
  simp only [stepW, h]

theorem stepW_R {M : TM m n} {q q' : Fin m} {a : Nat} {w : Fin n}
    (h : M.trans q (blank n) = .step w .R q') (hw : w = blank n) :
    stepW M (q, a) = some (q', a + 1) := by
  simp only [stepW, h]
  rw [if_pos hw]

theorem stepW_L0 {M : TM m n} {q q' : Fin m} {w : Fin n}
    (h : M.trans q (blank n) = .step w .L q') : stepW M (q, 0) = none := by
  simp only [stepW, h]
  by_cases hw : w = blank n
  · rw [if_pos hw]
  · rw [if_neg hw]

theorem stepW_L {M : TM m n} {q q' : Fin m} {a : Nat} {w : Fin n}
    (h : M.trans q (blank n) = .step w .L q') (hw : w = blank n) :
    stepW M (q, a + 1) = some (q', a) := by
  simp only [stepW, h]
  rw [if_pos hw]

theorem stepW_bad {M : TM m n} {q q' : Fin m} {a : Nat} {w : Fin n} {d : Dir}
    (h : M.trans q (blank n) = .step w d q') (hw : w ≠ blank n) :
    stepW M (q, a) = none := by
  simp only [stepW, h]
  rw [if_neg hw]

/-- The walk does the same from further out. -/
theorem stepW_shift {M : TM m n} {q q' : Fin m} {a a' : Nat} (δ : Nat)
    (h : stepW M (q, a) = some (q', a')) : stepW M (q, a + δ) = some (q', a' + δ) := by
  cases hM : M.trans q (blank n) with
  | halt =>
    rw [stepW_halt hM] at h
    exact nomatch h
  | step w d p =>
    by_cases hw : w = blank n
    · cases d with
      | R =>
        rw [stepW_R hM hw] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
        rw [stepW_R hM hw, ← h1, ← h2]
        have e : a + δ + 1 = a + 1 + δ := by omega
        rw [e]
      | L =>
        cases a with
        | zero =>
          rw [stepW_L0 hM] at h
          exact nomatch h
        | succ a0 =>
          rw [stepW_L hM hw] at h
          obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
          have e : a0 + 1 + δ = a0 + δ + 1 := by omega
          rw [e, stepW_L hM hw, ← h1, ← h2]
    · rw [stepW_bad hM hw] at h
      exact nomatch h

theorem iter_succ_some {α : Type} {g : α → Option α} {s s' : α} (h : g s = some s') (k : Nat) :
    Orbit.iter g (k + 1) s = Orbit.iter g k s' := by
  simp only [Orbit.iter, h]

theorem iter_succ_none {α : Type} {g : α → Option α} {s : α} (h : g s = none) (k : Nat) :
    Orbit.iter g (k + 1) s = none := by
  simp only [Orbit.iter, h]

theorem iter_shift {M : TM m n} :
    ∀ (k : Nat) (q : Fin m) (a : Nat) (q' : Fin m) (a' δ : Nat),
      Orbit.iter (stepW M) k (q, a) = some (q', a') →
      Orbit.iter (stepW M) k (q, a + δ) = some (q', a' + δ)
  | 0, q, a, q', a', δ, h => by
    have h' : (q, a) = (q', a') := Option.some.inj h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    rw [← h1, ← h2]
    rfl
  | k + 1, q, a, q', a', δ, h => by
    cases hg : stepW M (q, a) with
    | none =>
      rw [iter_succ_none hg] at h
      exact nomatch h
    | some x =>
      obtain ⟨q1, a1⟩ := x
      rw [iter_succ_some hg] at h
      rw [iter_succ_some (stepW_shift δ hg)]
      exact iter_shift k q1 a1 q' a' δ h

/-- A walk that is back in the same state after `d` steps, no nearer, is
    there again after every multiple of `d` steps. -/
theorem iter_mul {M : TM m n} {q : Fin m} {a b d : Nat} (hab : a ≤ b)
    (h : Orbit.iter (stepW M) d (q, a) = some (q, b)) :
    ∀ r, Orbit.iter (stepW M) (r * d) (q, a) = some (q, a + r * (b - a))
  | 0 => by
    rw [Nat.zero_mul, Nat.zero_mul]
    rfl
  | r + 1 => by
    rw [Nat.succ_mul, Nat.succ_mul, Orbit.iter_add, iter_mul hab h r]
    show Orbit.iter (stepW M) d (q, a + r * (b - a)) = _
    rw [iter_shift d q a q b (r * (b - a)) h]
    have e : b + r * (b - a) = a + (r * (b - a) + (b - a)) := by omega
    rw [e]

/-- Such a walk never ends. -/
theorem never_of_shift {M : TM m n} {q : Fin m} {a b d : Nat} (hd : 0 < d) (hab : a ≤ b)
    (h : Orbit.iter (stepW M) d (q, a) = some (q, b)) (k : Nat) :
    Orbit.iter (stepW M) k (q, a) ≠ none := by
  intro hk
  have h1 := Orbit.iter_none_add (stepW M) hk (k * d - k)
  have h2 : k + (k * d - k) = k * d := by
    have := Nat.le_mul_of_pos_right k hd
    omega
  rw [h2, iter_mul hab h k] at h1
  exact nomatch h1

/-- Among the first `m + 1` configurations of the walk from `p`, two in the
    same state, the later one no nearer. -/
def cert (M : TM m n) (p : Fin m) : Bool :=
  (List.range (m + 1)).any fun j => (List.range j).any fun i =>
    match Orbit.iter (stepW M) i (p, 0) with
    | none => false
    | some (q, a) =>
      match Orbit.iter (stepW M) j (p, 0) with
      | none => false
      | some (q', b) => decide (q = q') && decide (a ≤ b)

/-- With the certificate, the walk from `p` never ends. -/
theorem never_of_cert {M : TM m n} {p : Fin m} (h : cert M p = true) (k : Nat) :
    Orbit.iter (stepW M) k (p, 0) ≠ none := by
  obtain ⟨j, _, hj⟩ := List.any_eq_true.1 h
  obtain ⟨i, hi, hij⟩ := List.any_eq_true.1 hj
  have hlt : i < j := List.mem_range.1 hi
  cases hi' : Orbit.iter (stepW M) i (p, 0) with
  | none =>
    rw [hi'] at hij
    exact Bool.noConfusion hij
  | some x =>
    obtain ⟨q, a⟩ := x
    cases hj' : Orbit.iter (stepW M) j (p, 0) with
    | none =>
      rw [hi', hj'] at hij
      exact Bool.noConfusion hij
    | some y =>
      obtain ⟨q', b⟩ := y
      rw [hi', hj'] at hij
      have hij' : (decide (q = q') && decide (a ≤ b)) = true := hij
      rw [Bool.and_eq_true] at hij'
      have hq : q = q' := of_decide_eq_true hij'.1
      have hab : a ≤ b := of_decide_eq_true hij'.2
      -- The walk from configuration `i` is back in its state after `j - i` steps.
      have hd : Orbit.iter (stepW M) (j - i) (q, a) = some (q, b) := by
        have e := Orbit.iter_add (stepW M) i (j - i) (p, 0)
        rw [show i + (j - i) = j by omega, hi', hj', ← hq] at e
        exact e.symm
      have hnever := never_of_shift (show 0 < j - i by omega) hab hd
      intro hk
      have e1 := Orbit.iter_none_add (stepW M) hk i
      have e2 := Orbit.iter_add (stepW M) i k (p, 0)
      rw [show i + k = k + i by omega, e1, hi'] at e2
      exact hnever k e2.symm

/-- While the walk goes on, the run is where the walk is, and the cells from
    `P` on are blank. -/
theorem follow {M : TM m n} (P : Int) :
    ∀ (k : Nat) (c : PConf m n) (a : Nat), c.p = P + a → (∀ x, P ≤ x → c.f x = blank n) →
      ∀ (q' : Fin m) (a' : Nat), Orbit.iter (stepW M) k (c.q, a) = some (q', a') →
        (iter M k c).q = q' ∧ (iter M k c).p = P + a' ∧
          ∀ x, P ≤ x → (iter M k c).f x = blank n
  | 0, c, a, hp, hb, q', a', h => by
    have h' : (c.q, a) = (q', a') := Option.some.inj h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact ⟨h1, by rw [← h2]; exact hp, hb⟩
  | k + 1, c, a, hp, hb, q', a', h => by
    have hread : c.f c.p = blank n := hb _ (by omega)
    cases hM : M.trans c.q (blank n) with
    | halt =>
      rw [iter_succ_none (stepW_halt hM)] at h
      exact nomatch h
    | step w d q1 =>
      have hM' : M.trans c.q (c.f c.p) = .step w d q1 := by rw [hread]; exact hM
      by_cases hw : w = blank n
      · have hq : (next M c).q = q1 := next_q_of_step hM'
        have hbn : ∀ x, P ≤ x → (next M c).f x = blank n := fun x hx => by
          rw [next_f_same hM' (hw.trans hread.symm)]
          exact hb x hx
        have hpn : (next M c).p = c.p + d.delta := next_p_of_step hM'
        cases d with
        | R =>
          rw [iter_succ_some (stepW_R hM hw)] at h
          have hd : Dir.R.delta = 1 := rfl
          rw [iter_succ']
          exact follow P k (next M c) (a + 1) (by omega) hbn q' a' (by rw [hq]; exact h)
        | L =>
          cases a with
          | zero =>
            rw [iter_succ_none (stepW_L0 hM)] at h
            exact nomatch h
          | succ a0 =>
            rw [iter_succ_some (stepW_L hM hw)] at h
            have hd : Dir.L.delta = -1 := rfl
            rw [iter_succ']
            exact follow P k (next M c) a0 (by omega) hbn q' a' (by rw [hq]; exact h)
      · rw [iter_succ_none (stepW_bad hM hw)] at h
        exact nomatch h

/-- A run whose walk never ends never halts. -/
theorem not_halting_of_never {M : TM m n} {c : PConf m n}
    (hb : ∀ x, c.p ≤ x → c.f x = blank n)
    (hn : ∀ k, Orbit.iter (stepW M) k (c.q, 0) ≠ none) (k : Nat) :
    ¬ halting M (iter M k c) := by
  intro hh
  cases hk : Orbit.iter (stepW M) k (c.q, 0) with
  | none => exact hn k hk
  | some y =>
    obtain ⟨q', a'⟩ := y
    obtain ⟨e1, e2, e3⟩ := follow c.p k c 0 (by omega) hb q' a' hk
    have hread : (iter M k c).f (iter M k c).p = blank n := e3 _ (by omega)
    have hM : M.trans q' (blank n) = .halt := by
      rw [← e1, ← hread]
      exact hh
    have h1 := Orbit.iter_add (stepW M) k 1 (c.q, 0)
    rw [hk] at h1
    exact hn (k + 1) (h1.trans (iter_succ_none (stepW_halt hM) 0))

/-! ## One visit beyond the cells given -/

/-- State `p`, arriving on blank cells by a move right, halts out there,
    never comes back, or comes back with those cells blank. -/
def passB (M : TM m n) (p : Fin m) : Bool :=
  Absorb.soak M m p ||
    (match walk M (fuel m) p 0 with
      | .halt => true
      | .back => true
      | .bad => false
      | .more => false) ||
    cert M p

/-- A halting run that stands on a blank cell with blank cells beyond, in a
    state that passes, halts soon or is soon on the cell before with the tape
    as it was. -/
theorem visit {M : TM m n} {c : PConf m n} {T : Nat} (hT : HaltsAt M c T)
    (hp : passB M c.q = true) (hb : ∀ x, c.p ≤ x → c.f x = blank n) :
    T < fuel m + m ∨ ∃ r, r ≤ fuel m ∧ r ≤ T ∧ (iter M r c).p = c.p - 1 ∧
      ∀ x, (iter M r c).f x = c.f x := by
  unfold passB at hp
  rw [Bool.or_eq_true, Bool.or_eq_true] at hp
  rcases hp with (hs | hw) | hc
  · have := Absorb.halts_soon hs hb hT
    exact Or.inl (by omega)
  · cases hwk : walk M (fuel m) c.q 0 with
    | halt =>
      obtain ⟨j, hj, hh⟩ := walk_halt c.p (fuel m) c 0 (by omega) hb hwk
      have : T ≤ j := Nat.le_of_not_lt fun hlt => hT.before j hlt hh
      exact Or.inl (by omega)
    | back =>
      obtain ⟨j, hj, hnh, hpos, hf⟩ := walk_back c.p (fuel m) c 0 (by omega) hb hwk
      have : j < T := Nat.lt_of_not_le fun hle => hnh T hle hT.halt
      exact Or.inr ⟨j + 1, by omega, by omega, hpos, hf⟩
    | bad =>
      rw [hwk] at hw
      exact Bool.noConfusion hw
    | more =>
      rw [hwk] at hw
      exact Bool.noConfusion hw
  · exact absurd hT.halt (not_halting_of_never hb (never_of_cert hc) T)

/-- The same on the left, for a state that passes in the mirror image. -/
theorem visit_left {M : TM m n} {c : PConf m n} {T : Nat} (hT : HaltsAt M c T)
    (hp : passB M.reflect c.q = true) (hb : ∀ x, x ≤ c.p → c.f x = blank n) :
    T < fuel m + m ∨ ∃ r, r ≤ fuel m ∧ r ≤ T ∧ (iter M r c).p = c.p + 1 ∧
      ∀ x, (iter M r c).f x = c.f x := by
  have e2 : c.reflect.p = -c.p := rfl
  have hb' : ∀ x, c.reflect.p ≤ x → c.reflect.f x = blank n := by
    intro x hx
    show c.f (-x) = blank n
    exact hb (-x) (by omega)
  rcases visit hT.reflect hp hb' with h | ⟨r, h1, h2, h3, h4⟩
  · exact Or.inl h
  · refine Or.inr ⟨r, h1, h2, ?_, ?_⟩
    · rw [iter_reflect] at h3
      have e1 : (iter M r c).reflect.p = -(iter M r c).p := rfl
      omega
    · intro x
      have h5 := h4 (-x)
      rw [iter_reflect] at h5
      have e : (iter M r c).reflect.f (-x) = (iter M r c).f (- -x) := rfl
      have e' : c.reflect.f (-x) = c.f (- -x) := rfl
      rw [e, e', Int.neg_neg] at h5
      exact h5

/-! ## The condition and its test -/

/-- Every state that a move to the right leads to passes. -/
def Fence (M : TM m n) : Prop :=
  ∀ (q : Fin m) (s w : Fin n) (p : Fin m), M.trans q s = .step w .R p → passB M p = true

/-- Boolean test for `Fence`. -/
def fenceB (M : TM m n) : Bool :=
  (List.finRange m).all fun q => (List.finRange n).all fun s =>
    match M.trans q s with
    | .step _ .R p => passB M p
    | _ => true

theorem fence_of_check (M : TM m n) (h : fenceB M = true) : Fence M := by
  intro q s w p hM
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h q (List.mem_finRange q)) s
    (List.mem_finRange s)
  simp only [hM] at h1
  exact h1

/-! ## Good times -/

/-- At time `s` the head is on the `h` cells from `lo` on and every other
    cell is blank. -/
def Good (M : TM m n) (c : PConf m n) (lo : Int) (h : Nat) (s : Nat) : Prop :=
  lo ≤ (iter M s c).p ∧ (iter M s c).p < lo + h ∧
    ∀ x, (x < lo ∨ lo + h ≤ x) → (iter M s c).f x = blank n

/-- From a good time before the last, the run halts soon or has another good
    time soon. -/
theorem progress {M : TM m n} (hR : Fence M) (hL : Fence M.reflect) {c : PConf m n} {T : Nat}
    (hT : HaltsAt M c T) (lo : Int) (h : Nat) {s : Nat} (hs : s < T) (hg : Good M c lo h s) :
    T < s + 1 + (fuel m + m) ∨
      ∃ s', s < s' ∧ s' ≤ s + 1 + fuel m ∧ s' ≤ T ∧ Good M c lo h s' := by
  obtain ⟨g1, g2, g3⟩ := hg
  cases hM : M.trans (iter M s c).q ((iter M s c).f (iter M s c).p) with
  | halt => exact absurd hM (hT.before s hs)
  | step w d q' =>
    have hq : (iter M (s + 1) c).q = q' := next_q_of_step hM
    have hp : (iter M (s + 1) c).p = (iter M s c).p + d.delta := next_p_of_step hM
    have hout : ∀ x, (x < lo ∨ lo + h ≤ x) → (iter M (s + 1) c).f x = blank n := by
      intro x hx
      have e : (iter M (s + 1) c).f x = (iter M s c).f x :=
        next_f_of_ne M (iter M s c) (by omega)
      rw [e]
      exact g3 x hx
    have hT' := hT.shift (show s + 1 ≤ T by omega)
    by_cases hin : lo ≤ (iter M (s + 1) c).p ∧ (iter M (s + 1) c).p < lo + h
    · exact Or.inr ⟨s + 1, by omega, by omega, by omega, hin.1, hin.2, hout⟩
    · -- What a visit that comes back gives.
      replace hin := Decidable.not_and_iff_not_or_not.mp hin
      have back : ∀ r, r ≤ fuel m → r ≤ T - (s + 1) →
          (lo ≤ (iter M r (iter M (s + 1) c)).p ∧ (iter M r (iter M (s + 1) c)).p < lo + h) →
          (∀ x, (iter M r (iter M (s + 1) c)).f x = (iter M (s + 1) c).f x) →
          ∃ s', s < s' ∧ s' ≤ s + 1 + fuel m ∧ s' ≤ T ∧ Good M c lo h s' := by
        intro r r1 r2 r3 r4
        refine ⟨r + (s + 1), by omega, by omega, by omega, ?_⟩
        show lo ≤ (iter M (r + (s + 1)) c).p ∧ (iter M (r + (s + 1)) c).p < lo + h ∧
          ∀ x, (x < lo ∨ lo + h ≤ x) → (iter M (r + (s + 1)) c).f x = blank n
        rw [iter_add]
        exact ⟨r3.1, r3.2, fun x hx => by rw [r4 x]; exact hout x hx⟩
      cases d with
      | R =>
        have hd : Dir.R.delta = 1 := rfl
        have hpass : passB M (iter M (s + 1) c).q = true := by
          rw [hq]
          exact hR _ _ _ _ hM
        rcases visit hT' hpass (fun x hx => hout x (Or.inr (by omega))) with
          hv | ⟨r, r1, r2, r3, r4⟩
        · exact Or.inl (by omega)
        · exact Or.inr (back r r1 r2 ⟨by omega, by omega⟩ r4)
      | L =>
        have hd : Dir.L.delta = -1 := rfl
        have hM' : M.reflect.trans (iter M s c).q ((iter M s c).f (iter M s c).p) =
            .step w .R q' := by
          show (match M.trans (iter M s c).q ((iter M s c).f (iter M s c).p) with
            | .halt => Action.halt
            | .step w d q' => Action.step w d.flip q') = _
          rw [hM]
          rfl
        have hpass : passB M.reflect (iter M (s + 1) c).q = true := by
          rw [hq]
          exact hL _ _ _ _ hM'
        rcases visit_left hT' hpass (fun x hx => hout x (Or.inl (by omega))) with
          hv | ⟨r, r1, r2, r3, r4⟩
        · exact Or.inl (by omega)
        · exact Or.inr (back r r1 r2 ⟨by omega, by omega⟩ r4)

/-! ## The time a halting run takes -/

/-- Times `g 0 < g 1 < … < g N`, at most `B` apart and each at most `B · i`,
    all at most `T` and with the property `G`, when time `0` has it and every
    time with it at least `A` before `T` has a later one within `B` steps. The
    sequence is built by induction, as an existence, without choosing a
    function from the times to the next ones. -/
theorem exists_chain {G : Nat → Prop} {A B T N : Nat} (h0 : G 0)
    (hnext : ∀ s, s + A ≤ T → G s → ∃ s', s < s' ∧ s' ≤ s + B ∧ s' ≤ T ∧ G s')
    (hN : ∀ k, k < N → B * k + A ≤ T) :
    ∃ g : Nat → Nat, ∀ i, i ≤ N → G (g i) ∧ g i ≤ B * i ∧ g i ≤ T ∧ ∀ j, j < i → g j < g i := by
  suffices key : ∀ k, k ≤ N → ∃ g : Nat → Nat, ∀ i, i ≤ k →
      G (g i) ∧ g i ≤ B * i ∧ g i ≤ T ∧ ∀ j, j < i → g j < g i by
    exact key N (Nat.le_refl N)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact ⟨h0, Nat.zero_le _, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro hk
    obtain ⟨g, hg⟩ := ih (by omega)
    obtain ⟨gk, b1, b2, b3⟩ := hg k (Nat.le_refl k)
    have e1 : B * (k + 1) = B * k + B := Nat.mul_succ _ _
    have hkA := hN k (by omega)
    obtain ⟨s', c1, c2, c3, c4⟩ := hnext (g k) (by omega) gk
    refine ⟨fun i => if i ≤ k then g i else s', fun i hi => ?_⟩
    dsimp only
    by_cases hik : i ≤ k
    · obtain ⟨d1, d2, d3, d4⟩ := hg i hik
      rw [if_pos hik]
      refine ⟨d1, d2, d3, fun j hj => ?_⟩
      rw [if_pos (show j ≤ k by omega)]
      exact d4 j hj
    · obtain rfl : i = k + 1 := by omega
      rw [if_neg hik]
      refine ⟨c4, by omega, c3, fun j hj => ?_⟩
      rw [if_pos (show j ≤ k by omega)]
      by_cases hjk : j < k
      · exact Nat.lt_trans (b3 j hjk) c1
      · obtain rfl : j = k := by omega
        exact c1

/-- A machine fenced on both sides halts, if it halts, in fewer than
    `(fuel m + 1) · m · h · n ^ h + fuel m + m` steps from a good time `0`. -/
theorem time_lt_of_good {M : TM m n} (hR : Fence M) (hL : Fence M.reflect) {c : PConf m n}
    {T : Nat} (hT : HaltsAt M c T) (lo : Int) (h : Nat) (h0 : Good M c lo h 0) :
    T < (fuel m + 1) * (m * h * n ^ h) + (fuel m + m) := by
  refine Decidable.byContradiction fun hcon => ?_
  -- The first `m · h · n ^ h + 1` good times from `0`, in order.
  obtain ⟨g, key⟩ := exists_chain (G := Good M c lo h) (A := 1 + (fuel m + m)) (B := fuel m + 1)
    (T := T) (N := m * h * n ^ h) h0
    (fun s hs hg => by
      rcases progress hR hL hT lo h (by omega) hg with h1 | ⟨s', a1, a2, a3, a4⟩
      · exact absurd h1 (by omega)
      · exact ⟨s', a1, by omega, a3, a4⟩)
    (fun k hk => by
      have e1 : (fuel m + 1) * (k + 1) = (fuel m + 1) * k + (fuel m + 1) := Nat.mul_succ _ _
      have e2 : (fuel m + 1) * (k + 1) ≤ (fuel m + 1) * (m * h * n ^ h) :=
        Nat.mul_le_mul_left _ hk
      omega)
  -- Two of them are the same configuration.
  obtain ⟨i, j, hij, hj, he⟩ := exists_repeat_nat (m * h * n ^ h)
    (fun i => Absorb.code lo h (iter M (g i) c))
    (fun i hi => Absorb.code_lt lo h _ (key i hi).1.1 (key i hi).1.2.1)
  have ki := key i (by omega)
  have kj := key j hj
  obtain ⟨eq, ep, ef⟩ := Absorb.code_inj lo h _ _ ki.1.1 ki.1.2.1 kj.1.1 kj.1.2.1 he
  refine hT.no_repeat (kj.2.2.2 i hij) kj.2.2.1 (PConf.ext' eq ep fun x => ?_)
  by_cases hx : x < lo ∨ lo + h ≤ x
  · rw [ki.1.2.2 x hx, kj.1.2.2 x hx]
  · have e : x = lo + ((x - lo).toNat : Nat) := by omega
    rw [e]
    exact ef _ (by omega)

/-- Steps the decider runs. -/
def steps (m n : Nat) (t : Tape n) : Nat :=
  (fuel m + 1) * (m * Absorb.width t * n ^ Absorb.width t) + (fuel m + m)

/-- A machine fenced on both sides halts, if it halts, in fewer than
    `steps m n t` steps on the tape `t`. -/
theorem time_lt {M : TM m n} (hR : Fence M) (hL : Fence M.reflect) (q : Fin m) (t : Tape n)
    {T : Nat} (hT : HaltsAt M (PConf.ofTape q 0 t) T) : T < steps m n t := by
  refine time_lt_of_good hR hL hT (-(t.left.length : Int)) (Absorb.width t) ?_
  have hw : (Absorb.width t : Nat) = t.left.length + 1 + t.right.length := rfl
  refine ⟨?_, ?_, ?_⟩
  · show -(t.left.length : Int) ≤ 0
    omega
  · show (0 : Int) < -(t.left.length : Int) + (Absorb.width t : Nat)
    omega
  · intro x hx
    show t.cell 0 x = blank n
    rcases hx with hx | hx
    · exact t.cell_left 0 x (by omega)
    · exact t.cell_right 0 x (by omega)

/-! ## The decider and the family -/

/-- Run the machine for as long as a halting run can last. -/
def decide (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  (run M (steps m n t) (.running q t)).isHalted

/-- Halting is decidable, from every state and every finite-support tape, for
    every machine fenced on both sides. -/
theorem machineDecidedBy (M : TM m n) (h : (fenceB M && fenceB M.reflect) = true) :
    MachineDecidedBy M (decide M) := by
  rw [Bool.and_eq_true] at h
  intro q t
  constructor
  · intro hd
    exact ⟨_, hd⟩
  · rintro ⟨k, hk⟩
    obtain ⟨T, hT1, hT2⟩ := exists_first (PConf.halting_of_run M k q t 0 hk)
    have hT : HaltsAt M (PConf.ofTape q 0 t) T := ⟨hT1, hT2⟩
    have hlt := time_lt (fence_of_check M h.1) (fence_of_check M.reflect h.2) q t hT
    exact isHalted_run_mono M (by omega) (PConf.run_of_halting M T q t 0 hT1)

/-- The machines fenced on both sides. They include every machine all of
    whose instructions that read a blank write one. -/
def family : Family m n where
  test M := fenceB M && fenceB M.reflect
  decide := decide
  sound := machineDecidedBy

end Fenced

end Utmost
