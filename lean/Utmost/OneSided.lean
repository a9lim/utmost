import Utmost.Crossing
import Utmost.Absorb

/-!
# Machines no cycle of which moves the head left on balance

Read the transition table as a graph on the states, each instruction an edge
of weight `+1` if it moves right and `-1` if it moves left. This file decides
halting for the machines in which no cycle has negative weight, and, by
reflection, for those in which none has positive weight. It is stated for any
number of states and symbols.

**The condition** (`Drift M h`). A *potential* is a number `h q` for every
state with `h p ≤ h q + 1` for every instruction from `q` to `p` that moves
right and `h p + 1 ≤ h q` for every one that moves left. A graph has a
potential exactly when it has no cycle of negative weight; only the easy half
of that is used here, and nothing is proved about how the potential is found.

**The argument.** Along a run the head position minus the potential of the
state never decreases (`phi_mono`). So if the potential is at most `H`, the
head is never more than `H` cells left of a cell it was on earlier
(`never_far`). Take a boundary and the first and the last time the head
crosses it from right to left. Between the two the head is within `H` cells
of the boundary on both sides, and a run that halts is never in the same
configuration twice, so the two times are less than `m · w · n ^ w` steps
apart for `w = 2 H + 1` (`Absorb.inside_lt`). That bounds the crossings of
every boundary by a number that depends on the machine alone, and
`Utmost/Crossing.lean` turns such a bound into a decider.

- `lcross_confined` is the counting step, stated for any stretch of a run so
  that `Utmost/Sustained.lean` can use it twice.
- `potential M` computes a potential by `m` rounds of relaxation from the
  constant `m - 1`, and `driftB` checks one. `noLeftB M` is the test.
- `OneSided.family` is the family: the test for the machine or for its mirror
  image, with the decider of `Crossing.decide`.

The case in which the head stays within one cell of the furthest cell it has
reached is `Utmost/Frontier.lean`, which has a decider that follows the head;
the decider here only runs the machine for a number of steps that the
crossing bound gives, and that number is very large.
-/

namespace Utmost

namespace OneSided

open PConf Crossing

variable {m n : Nat}

/-! ## Counting crossings in a stretch of a run -/

/-- Step `t` crosses boundary `β` from right to left. -/
def Down (M : TM m n) (c : PConf m n) (β : Int) (t : Nat) : Prop :=
  β < (iter M t c).p ∧ ¬ β < (iter M (t + 1) c).p

/-- The head is on the cell just right of the boundary when it crosses to the
    left. -/
theorem Down.pos {M : TM m n} {c : PConf m n} {β : Int} {t : Nat} (h : Down M c β t) :
    (iter M t c).p = β + 1 := by
  have h1 := next_p M (iter M t c)
  have h2 : (iter M (t + 1) c).p = (next M (iter M t c)).p := rfl
  obtain ⟨h3, h4⟩ := h
  omega

theorem lcross_le_add (M : TM m n) (c : PConf m n) (β : Int) (a : Nat) :
    ∀ k, lcross M c β (a + k) ≤ lcross M c β a + k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := lcross_le_add M c β a k
    by_cases h : β < (iter M (a + k) c).p ∧ ¬ β < (iter M (a + k + 1) c).p
    · have := lcross_succ_pos M c β (a + k) h
      show lcross M c β (a + k + 1) ≤ _
      omega
    · have := lcross_succ_neg M c β (a + k) h
      show lcross M c β (a + k + 1) ≤ _
      omega

/-- Steps that do not cross to the left do not count. -/
theorem lcross_eq_of_none (M : TM m n) (c : PConf m n) (β : Int) (a : Nat) :
    ∀ k, (∀ t, a ≤ t → t < a + k → ¬ Down M c β t) → lcross M c β (a + k) = lcross M c β a
  | 0, _ => rfl
  | k + 1, h => by
    have ih := lcross_eq_of_none M c β a k (fun t h1 h2 => h t h1 (by omega))
    have := lcross_succ_neg M c β (a + k) (h (a + k) (by omega) (by omega))
    show lcross M c β (a + k + 1) = _
    omega

/-- In a halting run, a stretch in which the head stays on `w` cells between
    any two of its crossings of `β` to the left has at most `m · w · n ^ w` of
    them. -/
theorem lcross_confined {M : TM m n} {c : PConf m n} {T : Nat} (hT : HaltsAt M c T)
    (β lo : Int) (w a b : Nat) (hab : a ≤ b) (hb : b ≤ T)
    (hconf : ∀ t1 t2, a ≤ t1 → t1 ≤ t2 → t2 < b → Down M c β t1 → Down M c β t2 →
      ∀ s, t1 ≤ s → s ≤ t2 → lo ≤ (iter M s c).p ∧ (iter M s c).p < lo + w) :
    lcross M c β b ≤ lcross M c β a + m * w * n ^ w := by
  refine cases_dec (∃ t, a ≤ t ∧ t < b ∧ Down M c β t) (fun hex => ?_) (fun hex => ?_)
  · refine first_elim hex fun t1 ⟨h1a, h1b, h1d⟩ hfirst => ?_
    clear hex
    -- Nothing is counted before the first crossing.
    have e1 : lcross M c β t1 = lcross M c β a := by
      have := lcross_eq_of_none M c β a (t1 - a)
        (fun t h1 h2 hd => hfirst t (by omega) ⟨h1, by omega, hd⟩)
      rw [show a + (t1 - a) = t1 by omega] at this
      exact this
    -- Every later crossing is soon after it.
    have hsoon : ∀ t2, t1 ≤ t2 → t2 < b → Down M c β t2 → t2 - t1 < m * w * n ^ w := by
      intro t2 h2a h2b h2d
      refine Absorb.inside_lt (hT.shift (show t1 ≤ T by omega)) lo w
        (show t2 - t1 ≤ T - t1 by omega) ?_
      intro s hs
      rw [← iter_add]
      exact hconf t1 t2 h1a h2a h2b h1d h2d (s + t1) (by omega) (by omega)
    by_cases hlen : b ≤ t1 + m * w * n ^ w
    · have := lcross_le_add M c β t1 (b - t1)
      rw [show t1 + (b - t1) = b by omega] at this
      omega
    · have e2 := lcross_le_add M c β t1 (m * w * n ^ w)
      have e3 := lcross_eq_of_none M c β (t1 + m * w * n ^ w) (b - (t1 + m * w * n ^ w))
        (fun t h1 h2 hd => by
          have := hsoon t (by omega) (by omega) hd
          omega)
      rw [show t1 + m * w * n ^ w + (b - (t1 + m * w * n ^ w)) = b by omega] at e3
      omega
  · have := lcross_eq_of_none M c β a (b - a)
      (fun t h1 h2 hd => hex ⟨t, h1, by omega, hd⟩)
    rw [show a + (b - a) = b by omega] at this
    omega

/-! ## A potential on the states -/

/-- `h` is a potential: it rises by at most one along an instruction that
    moves right and falls by at least one along one that moves left. -/
def Drift (M : TM m n) (h : Fin m → Nat) : Prop :=
  ∀ (q : Fin m) (s w : Fin n) (d : Dir) (p : Fin m), M.trans q s = .step w d p →
    (h p : Int) ≤ (h q : Int) + d.delta

/-- The head position minus the potential of the state does not decrease in a
    step. -/
theorem phi_step {M : TM m n} {h : Fin m → Nat} (H : Drift M h) (c : PConf m n) :
    c.p - (h c.q : Int) ≤ (next M c).p - (h (next M c).q : Int) := by
  cases hM : M.trans c.q (c.f c.p) with
  | halt =>
    rw [next_of_halt hM]
    exact Int.le_refl _
  | step w d q' =>
    have h1 := H c.q (c.f c.p) w d q' hM
    rw [next_p_of_step hM, next_q_of_step hM]
    omega

theorem phi_mono {M : TM m n} {h : Fin m → Nat} (H : Drift M h) (c : PConf m n) (s : Nat) :
    ∀ k, (iter M s c).p - (h (iter M s c).q : Int) ≤
      (iter M (s + k) c).p - (h (iter M (s + k) c).q : Int)
  | 0 => Int.le_refl _
  | k + 1 => Int.le_trans (phi_mono H c s k) (phi_step H (iter M (s + k) c))

/-- With a potential of at most `B`, the head is never more than `B` cells
    left of a cell it was on before. -/
theorem never_far {M : TM m n} {h : Fin m → Nat} (H : Drift M h) {B : Nat}
    (hB : ∀ q, h q ≤ B) (c : PConf m n) {s t : Nat} (hst : s ≤ t) :
    (iter M s c).p ≤ (iter M t c).p + B := by
  have h1 := phi_mono H c s (t - s)
  rw [show s + (t - s) = t by omega] at h1
  have h2 := hB (iter M s c).q
  omega

/-- The crossings of a boundary from right to left in a halting run. -/
theorem lcross_le {M : TM m n} {h : Fin m → Nat} (H : Drift M h) {B : Nat}
    (hB : ∀ q, h q ≤ B) {c : PConf m n} {T : Nat} (hT : HaltsAt M c T) (β : Int) :
    lcross M c β T ≤ m * (2 * B + 1) * n ^ (2 * B + 1) := by
  have key := lcross_confined hT β (β + 1 - B) (2 * B + 1) 0 T (Nat.zero_le T) (Nat.le_refl T)
    (fun t1 t2 _ _ _ hd1 hd2 s hs1 hs2 => by
      have e1 := hd1.pos
      have e2 := hd2.pos
      have f1 := never_far H hB c hs1
      have f2 := never_far H hB c hs2
      constructor <;> omega)
  have e : lcross M c β 0 = 0 := rfl
  omega

/-- A machine with a potential crosses every boundary a bounded number of
    times before it halts. -/
theorem bounded {M : TM m n} {h : Fin m → Nat} (H : Drift M h) {B : Nat}
    (hB : ∀ q, h q ≤ B) :
    Bounded M (2 * (m * (2 * B + 1) * n ^ (2 * B + 1)) + 1) :=
  bounded_of_lcross M _ fun _ _ hT β => lcross_le H hB hT β

/-! ## Finding and checking a potential -/

/-- One round of relaxation: every state takes the least of its own value and
    what its incoming instructions allow. -/
def relax (M : TM m n) (h : List Nat) : List Nat :=
  (List.finRange m).map fun p =>
    (List.finRange m).foldl (fun acc q =>
      (List.finRange n).foldl (fun acc s =>
        match M.trans q s with
        | .step _ .R p' => if p' = p then min acc (h.getD q.val 0 + 1) else acc
        | .step _ .L p' => if p' = p then min acc (h.getD q.val 0 - 1) else acc
        | .halt => acc) acc) (h.getD p.val 0)

/-- `k` rounds of relaxation. -/
def settle (M : TM m n) : Nat → List Nat → List Nat
  | 0, h => h
  | k + 1, h => settle M k (relax M h)

/-- The candidate potential: `m` rounds from the constant `m - 1`. If no
    cycle of the state graph moves left on balance, this is the weight of the
    lightest walk into each state, raised by `m - 1`. -/
def potential (M : TM m n) : List Nat :=
  settle M m (List.replicate m (m - 1))

/-- Whether the list `h` is a potential with values at most `m`. -/
def driftB (M : TM m n) (h : List Nat) : Bool :=
  (List.finRange m).all fun q =>
    decide (h.getD q.val 0 ≤ m) && (List.finRange n).all fun s =>
      match M.trans q s with
      | .halt => true
      | .step _ .R p => decide (h.getD p.val 0 ≤ h.getD q.val 0 + 1)
      | .step _ .L p => decide (h.getD p.val 0 + 1 ≤ h.getD q.val 0)

theorem drift_of_check (M : TM m n) (h : List Nat) (hc : driftB M h = true) :
    Drift M (fun q => h.getD q.val 0) ∧ ∀ q : Fin m, h.getD q.val 0 ≤ m := by
  have hq : ∀ q : Fin m, h.getD q.val 0 ≤ m ∧ ∀ s : Fin n,
      (match M.trans q s with
        | .halt => true
        | .step _ .R p => decide (h.getD p.val 0 ≤ h.getD q.val 0 + 1)
        | .step _ .L p => decide (h.getD p.val 0 + 1 ≤ h.getD q.val 0)) = true := by
    intro q
    have h1 := List.all_eq_true.1 hc q (List.mem_finRange q)
    rw [Bool.and_eq_true] at h1
    exact ⟨of_decide_eq_true h1.1, fun s => List.all_eq_true.1 h1.2 s (List.mem_finRange s)⟩
  refine ⟨?_, fun q => (hq q).1⟩
  intro q s w d p hM
  have h2 := (hq q).2 s
  rw [hM] at h2
  cases d with
  | R =>
    have h3 : h.getD p.val 0 ≤ h.getD q.val 0 + 1 := of_decide_eq_true h2
    show ((h.getD p.val 0 : Nat) : Int) ≤ ((h.getD q.val 0 : Nat) : Int) + 1
    omega
  | L =>
    have h3 : h.getD p.val 0 + 1 ≤ h.getD q.val 0 := of_decide_eq_true h2
    show ((h.getD p.val 0 : Nat) : Int) ≤ ((h.getD q.val 0 : Nat) : Int) + -1
    omega

/-- The test: the candidate potential is one. It passes exactly when no cycle
    of the state graph moves the head left on balance. -/
def noLeftB (M : TM m n) : Bool :=
  driftB M (potential M)

/-- The crossing bound of a machine that passes the test. -/
def bound (m n : Nat) : Nat :=
  2 * (m * (2 * m + 1) * n ^ (2 * m + 1)) + 1

theorem bounded_of_check (M : TM m n) (h : noLeftB M = true) : Bounded M (bound m n) := by
  obtain ⟨h1, h2⟩ := drift_of_check M (potential M) h
  exact bounded h1 h2

/-! ## The decider and the family -/

variable [NeZero n]

/-- The decider for a machine that passes the test or whose mirror image
    does. -/
def decide (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  if noLeftB M then Crossing.decide (bound m n) M q t
  else Crossing.decide (bound m n) M.reflect q t.reflect

/-- Halting is decidable, from every state and every finite-support tape, for
    every machine no cycle of which moves the head left on balance, and for
    every machine no cycle of which moves it right on balance. -/
theorem machineDecidedBy (M : TM m n) (h : (noLeftB M || noLeftB M.reflect) = true) :
    MachineDecidedBy M (decide M) := by
  intro q t
  unfold decide
  cases hL : noLeftB M with
  | true =>
    simp only [if_true]
    exact Crossing.machineDecidedBy M (bound m n) (bounded_of_check M hL) q t
  | false =>
    rw [hL, Bool.false_or] at h
    simp only [Bool.false_eq_true, if_false]
    exact (Crossing.machineDecidedBy M.reflect (bound m n) (bounded_of_check M.reflect h) q
      t.reflect).trans (haltsFrom_reflect M q t)

/-- The machines no cycle of which moves the head left on balance, or none
    right, as a family. -/
def family : Family m n where
  test M := noLeftB M || noLeftB M.reflect
  decide := decide
  sound := machineDecidedBy

end OneSided

end Utmost
