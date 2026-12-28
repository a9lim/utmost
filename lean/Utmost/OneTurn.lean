import Utmost.FirstVisit
import Utmost.OneSided
import Utmost.Pushdown
import Utmost.Pigeonhole
import Utmost.TurnLoop

/-!
# Two symbols and one instruction moving left

A two-symbol machine with exactly one instruction moving left,
`δ(q, a) = (b, L, q')`. This file decides every such machine, for any number
of states, **unless the instruction is the loop `δ(q, 0) = (1, L, q)` and
`δ(q, 1)` writes `0`**, and every mirror image of one (`machineDecidedBy`,
test `oneB M || oneB M.reflect`, `family`). The cases:

* `q' ≠ q` (`Hop`). After a move left the machine is not in `q`, so it never
  moves left twice in a row: the head is never more than one cell left of the
  rightmost cell it has visited (`depth_hop`), and the crossings are bounded
  as below.
* `q' = q` and `b = 0`. Every move left writes a blank, and the decider is
  that of `Pushdown`.
* `δ(q, 1) = (1, L, q)` (`Loop M q`, test `loopB`): the machine runs left over
  ones without changing them and stops at the first `0`. This is the case
  with an argument of its own, and the rest of this header is about it.
* `δ(q, 0) = (1, L, q)`: the machine runs left turning zeros into ones and
  stops at the first `1`, where `δ(q, 1)`, the turn, halts or sends it right
  again. If the turn halts or writes `1` the crossings are bounded, by the
  argument of `Utmost/TurnLoop.lean`. If it writes `0` the machine is not
  decided here; see `decidability/targets/4x2-structure.md`, section 3.6.

## The argument for the loop on `1`

Throughout, `hi` is the rightmost cell the head has been on. Cells beyond it
hold what the tape started with, and every cell right of the head up to `hi`
holds `1`, since it was last left by the loop (`ones`). Every instruction but
the loop moves right or halts.

**Past the tape** (`frontier`). Once `hi` is beyond the last cell the tape
stored, the head is on `hi`, on a blank, and stays there: on a `0` the machine
moves right, onto the next blank. So the head moves left only while `hi` is
within the tape.

At a `0` the run left ends. If `δ(q, 0)` halts, or writes `0`, that cell
stays a `0` under the head and the machine never passes it. Otherwise
`δ(q, 0) = (1, R, p)`, and the machine walks right from `p` over the ones it
has just come down. Follow the states of that walk for as long as its
instructions read `1`, write `1` and move right (`walk`).

**The walk reaches `q`** (after `i₀ < m` steps; `depth_eat`). Suppose the
head is ever more than `i₀ + 1` cells left of `hi`. It is in the loop, with at
least `i₀ + 2` ones to its right. At the `0` where it stops it writes `1`,
walks `i₀` cells right over ones, and is in `q` on a `1` with nothing but
ones below it down to the cell it turned on: it runs left again and stops one
cell further left, or further. Every round is the same (`Eat`), so the
machine never halts. In a halting run the head is therefore never more than
`i₀ + 1` cells left of `hi`.

**The walk does not reach `q`** (`Inv`, `depth_good`). Then the head never
goes far left of the tape. Count the ones on the cells beyond `hi`, and let
the *floor* be a blank cell left of the tape, moved one cell left for each
such `1` the head has since stepped onto. The head never goes below the
floor. At every moment one of three things holds: there is a `0` at or below
the head and not below the floor, and if the head is on it the machine is in
`q`; or the machine is on its walk from a turn at `x`, with ones from `x` up
to `hi`; or the head is on `hi` and reads `0`. A run left from the first ends
at that `0`. The walk cannot run left at all, since it is never in `q`; it
ends by writing a `0` (the first case again) or by stepping onto a cell
beyond `hi`. And a step onto a new cell gives the third case if the cell
holds `0`, and the first if it holds `1`, with the floor one lower: the cell
just below the old floor is a `0`.

**The decider.** Either way the head is never more than
`2 · right + left + m + 2` cells left of `hi` in a halting run. Between two
crossings of a boundary from right to left the head therefore stays on a
window of that many cells each side, and a halting run repeats no
configuration, so the crossings are bounded (`lcross_of_depth`, by
`OneSided.lcross_confined`); the crossing lemma with a bound for each tape
(`Crossing.machineDecidedBy_on`) gives the decider, a bounded simulation.
-/

namespace Utmost

namespace OneTurn

open PConf Crossing FirstVisit

variable {m : Nat}

theorem sym_cases (s : Fin 2) : s = 0 ∨ s = 1 :=
  match s with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-! ## The shape -/

/-- The one instruction of `M` that moves left is `δ(q, 1) = (1, L, q)`. -/
structure Loop (M : TM m 2) (q : Fin m) : Prop where
  loop : M.trans q 1 = .step 1 .L q
  only : ∀ (s : Fin m) (a w : Fin 2) (p : Fin m), M.trans s a = .step w .L p → s = q ∧ a = 1

theorem left_step {M : TM m 2} {q : Fin m} (H : Loop M q) {c : PConf m 2} {w : Fin 2}
    {q' : Fin m} (hM : M.trans c.q (c.f c.p) = .step w .L q') :
    c.q = q ∧ c.f c.p = 1 ∧ w = 1 ∧ q' = q := by
  obtain ⟨h1, h2⟩ := H.only _ _ _ _ hM
  rw [h1, h2, H.loop] at hM
  injection hM with e1 _ e3
  exact ⟨h1, h2, e1.symm, e3.symm⟩

/-- Cells right of the head and not beyond the rightmost visited hold `1`. -/
theorem ones {M : TM m 2} {q : Fin m} (H : Loop M q) (c : PConf m 2) :
    ∀ t x, (iter M t c).p < x → x ≤ hi M c t → (iter M t c).f x = 1
  | 0, x, h1, h2 => by
    have h3 : c.p < x := h1
    have h4 : x ≤ c.p := h2
    omega
  | t + 1, x, h1, h2 => by
    have ih := ones H c t
    have hs := hi_succ M c t
    have hp := p_le_hi M c t
    have e2 : (iter M (t + 1) c).p = (next M (iter M t c)).p := rfl
    show (next M (iter M t c)).f x = 1
    cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
    | halt =>
      rw [next_of_halt hM] at e2 ⊢
      exact ih x (by omega) (by omega)
    | step w d q' =>
      have hp' := next_p_of_step hM
      cases d with
      | L =>
        obtain ⟨_, _, hw, _⟩ := left_step H hM
        have hd : (Dir.L).delta = -1 := rfl
        rw [hd] at hp'
        by_cases hx : x = (iter M t c).p
        · rw [hx, next_f_self_of_step hM, hw]
        · rw [next_f_of_ne M _ hx]
          exact ih x (by omega) (by omega)
      | R =>
        have hd : (Dir.R).delta = 1 := rfl
        rw [hd] at hp'
        rw [next_f_of_ne M _ (by omega)]
        exact ih x (by omega) (by omega)

/-- Once the rightmost visited cell is beyond the tape, the head is on it, on
    a blank. -/
theorem frontier {M : TM m 2} {q : Fin m} (H : Loop M q) (c : PConf m 2) (E : Int)
    (hE : ∀ x, E < x → c.f x = 0) :
    ∀ t, E < hi M c t → (iter M t c).p = hi M c t ∧ (iter M t c).f (iter M t c).p = 0
  | 0, h => ⟨rfl, hE _ h⟩
  | t + 1, h => by
    have hs := hi_succ M c t
    have hp := p_le_hi M c t
    have hu := untouched M c t
    have e2 : (iter M (t + 1) c).p = (next M (iter M t c)).p := rfl
    have e3 : (iter M (t + 1) c).f = (next M (iter M t c)).f := rfl
    by_cases hprev : E < hi M c t
    · obtain ⟨i1, i2⟩ := frontier H c E hE t hprev
      cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
      | halt =>
        rw [next_of_halt hM] at e2 e3
        have e4 : hi M c (t + 1) = hi M c t := by omega
        rw [e2, e3, e4]
        exact ⟨i1, i2⟩
      | step w d q' =>
        have hp' := next_p_of_step hM
        cases d with
        | L =>
          obtain ⟨_, h1, _, _⟩ := left_step H hM
          rw [i2] at h1
          exact absurd h1 (by decide)
        | R =>
          have hd : (Dir.R).delta = 1 := rfl
          rw [hd] at hp'
          refine ⟨by omega, ?_⟩
          rw [e3, e2, hp', next_f_of_ne M _ (by omega), hu _ (by omega)]
          exact hE _ (by omega)
    · refine ⟨by omega, ?_⟩
      have e4 : (iter M (t + 1) c).p = hi M c t + 1 := by omega
      rw [e3, e4, next_f_of_ne M _ (by omega), hu _ (by omega)]
      exact hE _ (by omega)

/-! ## From a bound on the depth to a bound on the crossings -/

theorem hi_mono {n : Nat} (M : TM m n) (c : PConf m n) (s : Nat) :
    ∀ k, hi M c s ≤ hi M c (s + k)
  | 0 => Int.le_refl _
  | k + 1 => by
    have h1 := hi_mono M c s k
    have h2 := hi_succ M c (s + k)
    show hi M c s ≤ hi M c (s + k + 1)
    omega

/-- A halting run in which the head is never more than `D` cells left of the
    rightmost cell it has visited crosses every boundary from right to left a
    bounded number of times. -/
theorem lcross_of_depth {n : Nat} {M : TM m n} {c : PConf m n} {T : Nat} (hT : HaltsAt M c T)
    (D : Nat) (hD : ∀ t, t ≤ T → hi M c t ≤ (iter M t c).p + D) (β : Int) :
    lcross M c β T ≤ m * (2 * D + 1) * n ^ (2 * D + 1) := by
  have far : ∀ s t, s ≤ t → t ≤ T → (iter M s c).p ≤ (iter M t c).p + D := by
    intro s t hst htT
    have h1 := p_le_hi M c s
    have h2 := hi_mono M c s (t - s)
    rw [show s + (t - s) = t by omega] at h2
    have h3 := hD t htT
    omega
  have key := OneSided.lcross_confined hT β (β + 1 - D) (2 * D + 1) 0 T (Nat.zero_le T)
    (Nat.le_refl T)
    (fun t1 t2 _ _ ht2 hd1 hd2 s hs1 hs2 => by
      have e1 := hd1.pos
      have e2 := hd2.pos
      have f1 := far t1 s hs1 (by omega)
      have f2 := far s t2 hs2 (by omega)
      constructor <;> omega)
  have e : lcross M c β 0 = 0 := rfl
  omega

/-! ## The walk over ones -/

/-- The state after one more step of the walk, if the instruction on `1`
    writes `1` and moves right. -/
def wnext (M : TM m 2) : Option (Fin m) → Option (Fin m)
  | none => none
  | some s =>
    match M.trans s 1 with
    | .step w .R s' => if w = 1 then some s' else none
    | _ => none

/-- The states of the walk from `p` over ones, for as long as every
    instruction on it writes `1` and moves right. -/
def walk (M : TM m 2) (p : Fin m) : Nat → Option (Fin m)
  | 0 => some p
  | i + 1 => wnext M (walk M p i)

theorem wnext_some {M : TM m 2} {s s' : Fin m} (h : wnext M (some s) = some s') :
    M.trans s 1 = .step 1 .R s' := by
  cases hM : M.trans s 1 with
  | halt =>
    have e : wnext M (some s) = none := by simp only [wnext, hM]
    rw [e] at h
    cases h
  | step w d s'' =>
    cases d with
    | L =>
      have e : wnext M (some s) = none := by simp only [wnext, hM]
      rw [e] at h
      cases h
    | R =>
      have e : wnext M (some s) = if w = 1 then some s'' else none := by simp only [wnext, hM]
      rw [e] at h
      by_cases hw : w = 1
      · rw [if_pos hw] at h
        injection h with h
        rw [hw, h]
      · rw [if_neg hw] at h
        cases h

theorem wnext_of {M : TM m 2} {s s' : Fin m} (h : M.trans s 1 = .step 1 .R s') :
    wnext M (some s) = some s' := by
  simp only [wnext, h, if_true]

theorem walk_none_add {M : TM m 2} {p : Fin m} {i : Nat} (h : walk M p i = none) :
    ∀ k, walk M p (i + k) = none
  | 0 => h
  | k + 1 => by
    show wnext M (walk M p (i + k)) = none
    rw [walk_none_add h k]
    rfl

theorem walk_det {M : TM m 2} {p : Fin m} {a b : Nat} (h : walk M p a = walk M p b) :
    ∀ k, walk M p (a + k) = walk M p (b + k)
  | 0 => h
  | k + 1 => by
    show wnext M (walk M p (a + k)) = wnext M (walk M p (b + k))
    rw [walk_det h k]

theorem walk_some_of_le {M : TM m 2} {p s : Fin m} {i : Nat} (h : walk M p i = some s) {j : Nat}
    (hj : j ≤ i) : ∃ s', walk M p j = some s' := by
  cases hw : walk M p j with
  | some s' => exact ⟨s', rfl⟩
  | none =>
    have := walk_none_add hw (i - j)
    rw [show j + (i - j) = i by omega, h] at this
    cases this

/-- The walk ends when it reaches `q`: there the machine moves left. -/
theorem walk_end {M : TM m 2} {q : Fin m} (H : Loop M q) {p : Fin m} {i : Nat}
    (h : walk M p i = some q) : walk M p (i + 1) = none := by
  show wnext M (walk M p i) = none
  rw [h]
  simp only [wnext, H.loop]

/-- If the walk reaches `q`, it does so in fewer than `m` steps. -/
theorem walk_lt {M : TM m 2} {q : Fin m} (H : Loop M q) {p : Fin m} {i : Nat}
    (h : walk M p i = some q) : i < m := by
  apply Decidable.byContradiction
  intro hi
  obtain ⟨a, b, hab, hb, he⟩ := exists_repeat (fun j => (walk M p j).getD q)
  obtain ⟨sa, hsa⟩ := walk_some_of_le h (show a ≤ i by omega)
  obtain ⟨sb, hsb⟩ := walk_some_of_le h (show b ≤ i by omega)
  have he' : sa = sb := by
    have : (walk M p a).getD q = (walk M p b).getD q := he
    rw [hsa, hsb] at this
    exact this
  have h1 := walk_det (show walk M p a = walk M p b by rw [hsa, hsb, he']) (i - a)
  rw [show a + (i - a) = i by omega, h] at h1
  have h2 := walk_none_add (walk_end H h) (b - a - 1)
  rw [show i + 1 + (b - a - 1) = b + (i - a) by omega] at h2
  rw [h2] at h1
  cases h1

/-! ## The walk reaches `q`: a deep run left never halts -/

/-- The machine is in a round that moves left for ever: ones from `x` to `h`,
    at least `i₀ + 2` of them, and either the loop at or above `x - 1`, or the
    walk from a turn at `x`. -/
def Eat (M : TM m 2) (q p0 : Fin m) (i0 : Nat) (c : PConf m 2) : Prop :=
  ∃ x h : Int, x + i0 + 1 ≤ h ∧ (∀ y, x ≤ y → y ≤ h → c.f y = 1) ∧
    ((c.q = q ∧ x ≤ c.p + 1 ∧ c.p ≤ h) ∨
      (∃ i : Nat, i < i0 ∧ walk M p0 i = some c.q ∧ c.p = x + 1 + i))

theorem eat_next {M : TM m 2} {q p0 : Fin m} {i0 : Nat} (H : Loop M q)
    (h0 : M.trans q 0 = .step 1 .R p0) (hw : walk M p0 i0 = some q) {c : PConf m 2}
    (hc : Eat M q p0 i0 c) : ¬ halting M c ∧ Eat M q p0 i0 (next M c) := by
  obtain ⟨x, h, hxh, hone, hA | ⟨i, hi, hwi, hp⟩⟩ := hc
  · obtain ⟨hq, hx, hph⟩ := hA
    rcases sym_cases (c.f c.p) with hz | ho
    · -- the turn
      have hpx : c.p = x - 1 := by
        apply Decidable.byContradiction
        intro hne
        have := hone c.p (by omega) hph
        rw [hz] at this
        exact absurd this (by decide)
      have hM : M.trans c.q (c.f c.p) = .step 1 .R p0 := by rw [hq, hz]; exact h0
      refine ⟨(fun hh => by have hc := hh.symm.trans hM; cases hc), ?_⟩
      have hp' : (next M c).p = c.p + 1 := next_p_of_step hM
      have hq' := next_q_of_step hM
      have hf : ∀ y, c.p ≤ y → y ≤ h → (next M c).f y = 1 := by
        intro y hy1 hy2
        by_cases hy : y = c.p
        · rw [hy]; exact next_f_self_of_step hM
        · rw [next_f_of_ne M c hy]; exact hone y (by omega) hy2
      refine ⟨c.p, h, by omega, hf, ?_⟩
      by_cases hi0 : i0 = 0
      · refine Or.inl ⟨?_, by omega, by omega⟩
        rw [hi0] at hw
        have : some p0 = some q := hw
        injection this with this
        rw [hq', this]
      · refine Or.inr ⟨0, by omega, ?_, by omega⟩
        rw [hq']
        rfl
    · -- the loop
      have hM : M.trans c.q (c.f c.p) = .step 1 .L q := by rw [hq, ho]; exact H.loop
      refine ⟨(fun hh => by have hc := hh.symm.trans hM; cases hc), ?_⟩
      have hp' : (next M c).p = c.p + -1 := next_p_of_step hM
      have hq' := next_q_of_step hM
      have hf : ∀ y, (next M c).f y = c.f y := by
        intro y
        by_cases hy : y = c.p
        · rw [hy, next_f_self_of_step hM, ho]
        · exact next_f_of_ne M c hy
      by_cases hxp : x ≤ c.p
      · exact ⟨x, h, hxh, fun y hy1 hy2 => by rw [hf]; exact hone y hy1 hy2,
          Or.inl ⟨hq', by omega, by omega⟩⟩
      · refine ⟨c.p, h, by omega, fun y hy1 hy2 => ?_, Or.inl ⟨hq', by omega, by omega⟩⟩
        rw [hf]
        by_cases hy : y = c.p
        · rw [hy]; exact ho
        · exact hone y (by omega) hy2
  · -- the walk
    have ho : c.f c.p = 1 := hone c.p (by omega) (by omega)
    obtain ⟨s', hs'⟩ := walk_some_of_le hw (show i + 1 ≤ i0 by omega)
    have hstep : M.trans c.q 1 = .step 1 .R s' := by
      refine wnext_some ?_
      rw [← hwi]
      exact hs'
    have hM : M.trans c.q (c.f c.p) = .step 1 .R s' := by rw [ho]; exact hstep
    refine ⟨(fun hh => by have hc := hh.symm.trans hM; cases hc), ?_⟩
    have hp' : (next M c).p = c.p + 1 := next_p_of_step hM
    have hq' := next_q_of_step hM
    have hf : ∀ y, x ≤ y → y ≤ h → (next M c).f y = 1 := by
      intro y hy1 hy2
      by_cases hy : y = c.p
      · rw [hy]; exact next_f_self_of_step hM
      · rw [next_f_of_ne M c hy]; exact hone y hy1 hy2
    refine ⟨x, h, hxh, hf, ?_⟩
    by_cases hlast : i + 1 = i0
    · refine Or.inl ⟨?_, by omega, by omega⟩
      rw [hlast, hw] at hs'
      injection hs' with hs'
      rw [hq', ← hs']
    · refine Or.inr ⟨i + 1, by omega, ?_, by omega⟩
      rw [hq']
      exact hs'

theorem eat_iter {M : TM m 2} {q p0 : Fin m} {i0 : Nat} (H : Loop M q)
    (h0 : M.trans q 0 = .step 1 .R p0) (hw : walk M p0 i0 = some q) {c : PConf m 2}
    (hc : Eat M q p0 i0 c) : ∀ t, Eat M q p0 i0 (iter M t c)
  | 0 => hc
  | t + 1 => (eat_next H h0 hw (eat_iter H h0 hw hc t)).2

/-- If the walk reaches `q` after `i₀` steps, the head of a halting run is
    never more than `i₀ + 1` cells left of the rightmost cell visited. -/
theorem depth_eat {M : TM m 2} {q p0 : Fin m} {i0 : Nat} (H : Loop M q)
    (h0 : M.trans q 0 = .step 1 .R p0) (hw : walk M p0 i0 = some q) {c : PConf m 2} {T : Nat}
    (hT : HaltsAt M c T) : ∀ t, t ≤ T → hi M c t ≤ (iter M t c).p + (i0 + 1 : Nat)
  | 0, _ => by
    show c.p ≤ c.p + _
    omega
  | t + 1, ht => by
    have ih := depth_eat H h0 hw hT t (by omega)
    have hs := hi_succ M c t
    have hp := p_le_hi M c t
    have e2 : (iter M (t + 1) c).p = (next M (iter M t c)).p := rfl
    apply Decidable.byContradiction
    intro hbad
    cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
    | halt =>
      rw [next_of_halt hM] at e2
      omega
    | step w d q' =>
      have hp' := next_p_of_step hM
      cases d with
      | R =>
        have hd : (Dir.R).delta = 1 := rfl
        rw [hd] at hp'
        omega
      | L =>
        have hd : (Dir.L).delta = -1 := rfl
        rw [hd] at hp'
        obtain ⟨_, _, _, hqq⟩ := left_step H hM
        have hq' : (iter M (t + 1) c).q = q := (next_q_of_step hM).trans hqq
        have heat : Eat M q p0 i0 (iter M (t + 1) c) :=
          ⟨(iter M (t + 1) c).p + 1, hi M c (t + 1), by omega,
            fun y hy1 hy2 => ones H c (t + 1) y (by omega) hy2,
            Or.inl ⟨hq', by omega, by omega⟩⟩
        have hnever := (eat_next H h0 hw (eat_iter H h0 hw heat (T - (t + 1)))).1
        rw [← iter_add, show T - (t + 1) + (t + 1) = T by omega] at hnever
        exact hnever hT.halt

/-! ## The walk does not reach `q`: the head stays near the tape -/

/-- The floor at time `t`: the cell `e`, lowered by the number of non-blank
    cells that were ahead at the start and no longer are. -/
def base (M : TM m 2) (c : PConf m 2) (E e : Int) (t : Nat) : Int :=
  e - (ahead c.f E c.p : Nat) + (ahead c.f E (hi M c t) : Nat)

/-- What holds at every moment when the walk from a turn never reaches `q`. -/
structure Inv (M : TM m 2) (q : Fin m) (c : PConf m 2) (E e : Int) (t : Nat) : Prop where
  blank : ∀ y, y < base M c E e t → (iter M t c).f y = 0
  above : base M c E e t ≤ (iter M t c).p
  mode : (∃ z, base M c E e t ≤ z ∧ z ≤ (iter M t c).p ∧ (iter M t c).f z = 0 ∧
        ((iter M t c).p = z → (iter M t c).q = q)) ∨
      (∃ (p0 : Fin m) (x : Int) (i : Nat), M.trans q 0 = .step 1 .R p0 ∧
        base M c E e t ≤ x ∧ (iter M t c).p = x + 1 + i ∧
        walk M p0 i = some (iter M t c).q ∧ (iter M t c).p ≤ hi M c t ∧
        ∀ y, x ≤ y → y ≤ hi M c t → (iter M t c).f y = 1) ∨
      ((iter M t c).p = hi M c t ∧ (iter M t c).f (iter M t c).p = 0)

theorem inv {M : TM m 2} {q : Fin m} (H : Loop M q)
    (hG : ∀ p0, M.trans q 0 = .step 1 .R p0 → ∀ i, walk M p0 i ≠ some q) {c : PConf m 2}
    {E e : Int} (hE : ∀ x, E < x → c.f x = 0) (he : ∀ y, y ≤ e → c.f y = 0)
    (hep : e < c.p) : ∀ t, Inv M q c E e t
  | 0 => by
    have eb : base M c E e 0 = e := by
      show e - (ahead c.f E c.p : Nat) + (ahead c.f E c.p : Nat) = e
      omega
    refine ⟨fun y hy => he y (by rw [eb] at hy; omega), by rw [eb]; exact Int.le_of_lt hep,
      Or.inl ⟨e, by rw [eb]; exact Int.le_refl e, Int.le_of_lt hep, he e (Int.le_refl e), ?_⟩⟩
    intro h
    have h' : c.p = e := h
    omega
  | t + 1 => by
    have ih := inv H hG hE he hep t
    have hs := hi_succ M c t
    have hp := p_le_hi M c t
    have hu := untouched M c t
    have e2 : (iter M (t + 1) c).p = (next M (iter M t c)).p := rfl
    have e3 : (iter M (t + 1) c).f = (next M (iter M t c)).f := rfl
    have e5 : (iter M (t + 1) c).q = (next M (iter M t c)).q := rfl
    -- the floor does not rise, and is the same unless the head is on a new cell
    have hb1 : base M c E e (t + 1) ≤ base M c E e t := by
      unfold base
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact Int.le_refl _
      · rw [h1]
        have := ahead_succ_le c.f E (hi M c t)
        omega
    -- (`hb2` and `hb3` are implications, which omega would split classically
    -- if they were in context; they are proved where they are used)
    have hb2 : hi M c (t + 1) = hi M c t → base M c E e (t + 1) = base M c E e t := by
      intro h1
      unfold base
      rw [h1]
    cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
    | halt =>
      rw [next_of_halt hM] at e2 e3 e5
      have e4 : hi M c (t + 1) = hi M c t := by clear hb2; omega
      have e6 := hb2 e4
      clear hb2
      refine ⟨?_, ?_, ?_⟩
      · rw [e6, e3]; exact ih.blank
      · rw [e6, e2]; exact ih.above
      · rw [e6, e2, e3, e4, e5]; exact ih.mode
    | step w d q' =>
      have hp' := next_p_of_step hM
      have hq' := next_q_of_step hM
      have hfs := next_f_self_of_step hM
      cases d with
      | L =>
        have hd : (Dir.L).delta = -1 := rfl
        rw [hd] at hp'
        obtain ⟨hq, hf1, hw, hqq⟩ := left_step H hM
        have e4 : hi M c (t + 1) = hi M c t := by clear hb2; omega
        have e6 := hb2 e4
        clear hb2
        have hf : ∀ y, (next M (iter M t c)).f y = (iter M t c).f y := by
          intro y
          by_cases hy : y = (iter M t c).p
          · rw [hy, hfs, hw, hf1]
          · exact next_f_of_ne M _ hy
        -- only the first case allows a move left, and the head is above its `0`
        have hz : ∃ z, base M c E e t ≤ z ∧ z < (iter M t c).p ∧ (iter M t c).f z = 0 := by
          rcases ih.mode with ⟨z, hz1, hz2, hz3, _⟩ | ⟨p0, x, i, hq0, _, _, hwk, _, _⟩ |
            ⟨_, hF2⟩
          · refine ⟨z, hz1, ?_, hz3⟩
            have hne : z ≠ (iter M t c).p := by
              intro h
              rw [h, hf1] at hz3
              exact absurd hz3 (by decide)
            omega
          · rw [hq] at hwk
            exact absurd hwk (hG p0 hq0 i)
          · rw [hf1] at hF2
            exact absurd hF2 (by decide)
        obtain ⟨z, hz1, hz2, hz3⟩ := hz
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rw [e3, hf]
          exact ih.blank y (by omega)
        · omega
        · refine Or.inl ⟨z, by omega, by omega, ?_, fun _ => ?_⟩
          · rw [e3, hf]; exact hz3
          · rw [e5, hq', hqq]
      | R =>
        have hd : (Dir.R).delta = 1 := rfl
        rw [hd] at hp'
        clear hb2
        have ha := ih.above
        have hfo : ∀ y, y ≠ (iter M t c).p → (iter M (t + 1) c).f y = (iter M t c).f y := by
          intro y hy
          rw [e3]
          exact next_f_of_ne M _ hy
        refine ⟨?_, by omega, ?_⟩
        · intro y hy
          rw [hfo y (by omega)]
          exact ih.blank y (by omega)
        · by_cases hnew : hi M c (t + 1) = hi M c t + 1
          · -- onto a cell not visited before
            have hpn : (iter M (t + 1) c).p = hi M c t + 1 := by omega
            have hfn : (iter M (t + 1) c).f (hi M c t + 1) = c.f (hi M c t + 1) := by
              rw [hfo _ (by omega)]
              exact hu _ (by omega)
            rcases sym_cases (c.f (hi M c t + 1)) with h0 | h1
            · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
              rw [hpn, hfn]
              exact h0
            · have hlt : base M c E e (t + 1) < base M c E e t := by
                unfold base
                rw [hnew]
                have hlt : hi M c t < E := by
                  apply Decidable.byContradiction
                  intro hn
                  have := hE (hi M c t + 1) (by omega)
                  rw [h1] at this
                  exact absurd this (by decide)
                have := ahead_succ_lt c.f hlt (fun hbl => by
                  rw [h1] at hbl
                  exact absurd hbl (by decide))
                omega
              refine Or.inl ⟨base M c E e (t + 1), Int.le_refl _, by omega, ?_,
                fun h => by omega⟩
              rw [hfo _ (by omega)]
              exact ih.blank _ hlt
          · have e4 : hi M c (t + 1) = hi M c t := by omega
            have e6 : base M c E e (t + 1) = base M c E e t := by
              unfold base
              rw [e4]
            rcases ih.mode with ⟨z, hz1, hz2, hz3, hz4⟩ |
              ⟨p0, x, i, hq0, hx, hpx, hwk, hph, hon⟩ | ⟨hF1, _⟩
            · by_cases hpz : (iter M t c).p = z
              · -- the turn
                have hqz := hz4 hpz
                clear hz4
                have hM' : M.trans q 0 = .step w .R q' := by
                  rw [← hqz, ← hz3, ← hpz]
                  exact hM
                rcases sym_cases w with hw0 | hw1
                · refine Or.inl ⟨z, by omega, by omega, ?_, fun h => by omega⟩
                  rw [e3, ← hpz, hfs]
                  exact hw0
                · rw [hw1] at hM'
                  refine Or.inr (Or.inl ⟨q', z, 0, hM', by omega, by omega, ?_, by omega, ?_⟩)
                  · rw [e5, hq']
                    rfl
                  · intro y hy1 hy2
                    by_cases hy : y = (iter M t c).p
                    · rw [e3, hy, hfs]
                      exact hw1
                    · rw [hfo y hy]
                      exact ones H c t y (by omega) (by omega)
              · clear hz4
                refine Or.inl ⟨z, by omega, by omega, ?_, fun h => by omega⟩
                rw [hfo z (fun h => hpz h.symm)]
                exact hz3
            · -- the walk
              have ho : (iter M t c).f (iter M t c).p = 1 := hon _ (by omega) hph
              rw [ho] at hM
              rcases sym_cases w with hw0 | hw1
              · refine Or.inl ⟨(iter M t c).p, by omega, by omega, ?_, fun h => by omega⟩
                rw [e3, hfs]
                exact hw0
              · rw [hw1] at hM
                refine Or.inr (Or.inl ⟨p0, x, i + 1, hq0, by omega, by omega, ?_, by omega, ?_⟩)
                · rw [e5, hq']
                  show wnext M (walk M p0 i) = some q'
                  rw [hwk]
                  exact wnext_of hM
                · intro y hy1 hy2
                  by_cases hy : y = (iter M t c).p
                  · rw [e3, hy, hfs]
                    exact hw1
                  · rw [hfo y hy]
                    exact hon y hy1 (by omega)
            · exfalso
              omega

/-- If no walk from a turn reaches `q`, the head is never more than
    `E - e` cells, and one for each non-blank cell ahead at the start, left of
    the rightmost cell visited. -/
theorem depth_good {M : TM m 2} {q : Fin m} (H : Loop M q)
    (hG : ∀ p0, M.trans q 0 = .step 1 .R p0 → ∀ i, walk M p0 i ≠ some q) {c : PConf m 2}
    {E e : Int} (hE : ∀ x, E < x → c.f x = 0) (he : ∀ y, y ≤ e → c.f y = 0) (hep : e < c.p)
    (t : Nat) : hi M c t ≤ (iter M t c).p + ((E - e).toNat + ahead c.f E c.p : Nat) := by
  by_cases hf : E < hi M c t
  · have := (frontier H c E hE t hf).1
    omega
  · have h1 := (inv H hG hE he hep t).above
    unfold base at h1
    omega

/-! ## The one instruction moving left changes state -/

/-- `δ(q, a)` is the only instruction of `M` that moves left, and it leads to
    another state. -/
structure Hop (M : TM m 2) (q : Fin m) (a : Fin 2) : Prop where
  only : ∀ (s : Fin m) (x w : Fin 2) (p : Fin m), M.trans s x = .step w .L p → s = q ∧ x = a
  off : ∀ (w : Fin 2) (p : Fin m), M.trans q a = .step w .L p → p ≠ q

/-- Such a machine never moves left twice in a row, so its head is never more
    than one cell left of the rightmost cell visited. -/
theorem depth_hop {M : TM m 2} {q : Fin m} {a : Fin 2} (H : Hop M q a) (c : PConf m 2) :
    ∀ t, hi M c t ≤ (iter M t c).p + 1 ∧
      (hi M c t = (iter M t c).p + 1 → (iter M t c).q ≠ q)
  | 0 => by
    refine ⟨?_, fun h => ?_⟩
    · show c.p ≤ c.p + 1
      omega
    · have h' : c.p = c.p + 1 := h
      omega
  | t + 1 => by
    obtain ⟨ih1, ih2⟩ := depth_hop H c t
    have hs := hi_succ M c t
    have hp := p_le_hi M c t
    have e2 : (iter M (t + 1) c).p = (next M (iter M t c)).p := rfl
    have e5 : (iter M (t + 1) c).q = (next M (iter M t c)).q := rfl
    cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
    | halt =>
      rw [next_of_halt hM] at e2 e5
      have e4 : hi M c (t + 1) = hi M c t := by omega
      rw [e4, e2, e5]
      exact ⟨ih1, ih2⟩
    | step w d q' =>
      have hp' := next_p_of_step hM
      cases d with
      | L =>
        have hd : (Dir.L).delta = -1 := rfl
        rw [hd] at hp'
        obtain ⟨hq, ha⟩ := H.only _ _ _ _ hM
        have hne : hi M c t ≠ (iter M t c).p + 1 := fun h => ih2 h hq
        refine ⟨by omega, fun _ => ?_⟩
        rw [e5, next_q_of_step hM]
        rw [hq, ha] at hM
        exact H.off w q' hM
      | R =>
        have hd : (Dir.R).delta = 1 := rfl
        rw [hd] at hp'
        exact ⟨by omega, fun h => by omega⟩

/-! ## The bound -/

/-- How far left of the rightmost visited cell the head of a halting run can
    be, on the tape `t`. -/
def depth (m : Nat) (t : Tape 2) : Nat :=
  2 * t.right.length + t.left.length + m + 2

/-- The bound on crossings for the tape `t`. -/
def bound (m : Nat) (t : Tape 2) : Nat :=
  2 * (m * (2 * depth m t + 1) * 2 ^ (2 * depth m t + 1)) + 1

theorem depth_le {M : TM m 2} {q : Fin m} (H : Loop M q) (s : Fin m) (t : Tape 2) {T : Nat}
    (hT : HaltsAt M (PConf.ofTape s 0 t) T) (k : Nat) (hk : k ≤ T) :
    hi M (PConf.ofTape s 0 t) k ≤ (iter M k (PConf.ofTape s 0 t)).p + depth m t := by
  have hE : ∀ x, (t.right.length : Int) < x → (PConf.ofTape s 0 t).f x = 0 :=
    fun x hx => t.cell_right 0 x (by omega)
  have he : ∀ y, y ≤ -(t.left.length : Int) - 1 → (PConf.ofTape s 0 t).f y = 0 :=
    fun y hy => t.cell_left 0 y (by omega)
  have hep : -(t.left.length : Int) - 1 < (PConf.ofTape s 0 t).p := by
    show -(t.left.length : Int) - 1 < 0
    omega
  have hp0 : (PConf.ofTape s 0 t).p = 0 := rfl
  have ha : ahead (PConf.ofTape s 0 t).f (t.right.length : Int) (PConf.ofTape s 0 t).p ≤
      t.right.length := by
    unfold ahead
    have := nz_le (PConf.ofTape s 0 t).f
      ((t.right.length : Int) - (PConf.ofTape s 0 t).p).toNat (PConf.ofTape s 0 t).p
    omega
  unfold depth
  -- the goal is decidable, so neither the case split on every walk nor the
  -- walk that reaches `q` in the second case needs excluded middle
  refine cases_dec (∀ p0, M.trans q 0 = .step 1 .R p0 → ∀ i, walk M p0 i ≠ some q)
    (fun hG => by have := depth_good H hG hE he hep k; omega)
    (fun hG => Decidable.byContradiction fun hng => hG fun p0 h0 i0 hw => hng ?_)
  have h1 := depth_eat H h0 hw hT k hk
  have h2 := walk_lt H hw
  omega

theorem boundedOn_of_depth {M : TM m 2}
    (h : ∀ (s : Fin m) (t : Tape 2) (T : Nat), HaltsAt M (PConf.ofTape s 0 t) T → ∀ k, k ≤ T →
      hi M (PConf.ofTape s 0 t) k ≤ (iter M k (PConf.ofTape s 0 t)).p + depth m t) :
    BoundedOn M (bound m) := by
  intro s t T hT β
  have h1 := cross_length_le M (PConf.ofTape s 0 t) β T
  have h2 := lcross_of_depth hT (depth m t) (h s t T hT) β
  unfold bound
  by_cases h3 : β < (iter M T (PConf.ofTape s 0 t)).p
  · rw [if_pos h3] at h1
    omega
  · rw [if_neg h3] at h1
    omega

theorem boundedOn {M : TM m 2} {q : Fin m} (H : Loop M q) : BoundedOn M (bound m) :=
  boundedOn_of_depth fun s t _ hT => depth_le H s t hT

theorem boundedOn_hop {M : TM m 2} {q : Fin m} {a : Fin 2} (H : Hop M q a) :
    BoundedOn M (bound m) :=
  boundedOn_of_depth fun s t _ _ k _ => by
    have := (depth_hop H (PConf.ofTape s 0 t) k).1
    unfold depth
    omega

/-! ## The test, the decider and the family -/

/-- `δ(q, a)` is the only instruction of `M` that moves left, if it does. -/
def onlyB (M : TM m 2) (q : Fin m) (a : Fin 2) : Bool :=
  (List.finRange m).all fun s => (List.finRange 2).all fun x =>
    match M.trans s x with
    | .step _ .L _ => Decidable.decide (s = q ∧ x = a)
    | _ => true

theorem only_of_check {M : TM m 2} {q : Fin m} {a : Fin 2} (h : onlyB M q a = true) :
    ∀ (s : Fin m) (x w : Fin 2) (p : Fin m), M.trans s x = .step w .L p → s = q ∧ x = a := by
  intro s x w p hM
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 h s (List.mem_finRange s)) x
    (List.mem_finRange x)
  rw [hM] at h3
  exact of_decide_eq_true h3

/-- The test for `Loop M q`. -/
def loopB (M : TM m 2) (q : Fin m) : Bool :=
  Decidable.decide (M.trans q 1 = .step 1 .L q) && onlyB M q 1

theorem loop_of_check {M : TM m 2} {q : Fin m} (h : loopB M q = true) : Loop M q := by
  unfold loopB at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, only_of_check h.2⟩

/-- The instruction `δ(q, a)` moves left, and it is not the loop that reads
    `0` and writes `1`, unless `δ(q, 1)` halts or writes `1`. -/
def kindB (M : TM m 2) (q : Fin m) (a : Fin 2) : Bool :=
  match M.trans q a with
  | .step b .L q' =>
    !(Decidable.decide (q' = q) && Decidable.decide (a = 0) && Decidable.decide (b = 1)) ||
      Decidable.decide (TurnLoop.wr M q = 1)
  | _ => false

/-- The test: exactly one instruction of `M` moves left, and it is not a loop
    `δ(q, 0) = (1, L, q)` with `δ(q, 1)` writing `0`. -/
def oneB (M : TM m 2) : Bool :=
  (List.finRange m).any fun q => (List.finRange 2).any fun a => onlyB M q a && kindB M q a

/-- The test restricted to the shape this file adds: the one instruction
    moving left is a loop `δ(q, 1) = (1, L, q)`. -/
def leftB (M : TM m 2) : Bool :=
  (List.finRange m).any (loopB M)

/-- The bound on crossings for the tape `t` that serves every shape: the one
    above and the one for the loop on `0`. -/
def boundAll (m : Nat) (t : Tape 2) : Nat :=
  bound m t + TurnLoop.bound m t

theorem boundedOn_mono {M : TM m 2} {C C' : Tape 2 → Nat} (h : BoundedOn M C)
    (hle : ∀ t, C t ≤ C' t) : BoundedOn M C' :=
  fun q t T hT β => Nat.le_trans (h q t T hT β) (hle t)

/-- The decider for a machine that passes `oneB`: the decider of `Pushdown`
    if every move left writes a blank, and a bounded simulation if not. -/
def decideLeft (M : TM m 2) (q : Fin m) (t : Tape 2) : Bool :=
  if Pushdown.popsB M then Pushdown.decideLeft M q t else decideOn (boundAll m) M q t

/-- A machine with one instruction moving left that passes the test and does
    not write a blank with it crosses boundaries a bounded number of times. -/
theorem boundedOn_of_check {M : TM m 2} (h : oneB M = true) (hP : Pushdown.popsB M = false) :
    BoundedOn M (boundAll m) := by
  have hle1 : ∀ t : Tape 2, bound m t ≤ boundAll m t := fun t => Nat.le_add_right _ _
  have hle2 : ∀ t : Tape 2, TurnLoop.bound m t ≤ boundAll m t := fun t => Nat.le_add_left _ _
  obtain ⟨q, _, h1⟩ := List.any_eq_true.1 h
  obtain ⟨a, _, h2⟩ := List.any_eq_true.1 h1
  rw [Bool.and_eq_true] at h2
  obtain ⟨ho, hk⟩ := h2
  have honly := only_of_check ho
  unfold kindB at hk
  cases hM : M.trans q a with
  | halt =>
    rw [hM] at hk
    exact absurd hk Bool.false_ne_true
  | step b d q' =>
    rw [hM] at hk
    cases d with
    | R => exact absurd hk Bool.false_ne_true
    | L =>
      by_cases hq : q' = q
      · -- a loop: it writes `1`, since not every move left writes a blank
        have hb : b = 1 := by
          rcases sym_cases b with hb0 | hb1
          · have hpops : Pushdown.popsB M = true := by
              refine List.all_eq_true.2 fun s _ => List.all_eq_true.2 fun x _ => ?_
              cases hsx : M.trans s x with
              | halt => rfl
              | step w d' p =>
                cases d' with
                | R => rfl
                | L =>
                  obtain ⟨e1, e2⟩ := honly s x w p hsx
                  rw [e1, e2, hM] at hsx
                  injection hsx with e3 _ _
                  simp only [decide_eq_true_eq]
                  rw [← e3, hb0]
                  rfl
            rw [hpops] at hP
            exact absurd hP (by decide)
          · exact hb1
        rcases sym_cases a with ha | ha
        · -- the loop on `0`: the turn halts or writes `1`
          have hk' : (!(Decidable.decide (q' = q) && Decidable.decide (a = 0) &&
              Decidable.decide (b = 1)) || Decidable.decide (TurnLoop.wr M q = 1)) = true := hk
          rw [decide_eq_true hq, decide_eq_true ha, decide_eq_true hb] at hk'
          have hwr : TurnLoop.wr M q = 1 := of_decide_eq_true hk'
          rw [hq, hb, ha] at hM
          rw [ha] at honly
          exact boundedOn_mono (TurnLoop.boundedOn ⟨hM, honly⟩ hwr) hle2
        · rw [hq, hb, ha] at hM
          rw [ha] at honly
          exact boundedOn_mono (boundedOn ⟨hM, honly⟩) hle1
      · refine boundedOn_mono (boundedOn_hop (q := q) (a := a) ⟨honly, fun w p hw => ?_⟩) hle1
        rw [hM] at hw
        injection hw with _ _ e3
        rw [← e3]
        exact hq

theorem machineDecidedBy_left (M : TM m 2) (h : oneB M = true) :
    MachineDecidedBy M (decideLeft M) := by
  intro q t
  unfold decideLeft
  cases hP : Pushdown.popsB M with
  | true => exact Pushdown.machineDecidedBy_left M (Pushdown.pops_of_check M hP) q t
  | false => exact machineDecidedBy_on M (boundAll m) (boundedOn_of_check h hP) q t

/-- The decider for a machine that passes the test or whose mirror image
    does. -/
def decide (M : TM m 2) (q : Fin m) (t : Tape 2) : Bool :=
  if oneB M then decideLeft M q t else decideLeft M.reflect q t.reflect

/-- Halting is decidable, from every state and every finite-support tape, for
    every two-symbol machine with a single instruction moving left, unless
    that instruction is a loop `δ(q, 0) = (1, L, q)` and `δ(q, 1)` writes `0`;
    and for every mirror image of such a machine. -/
theorem machineDecidedBy (M : TM m 2) (h : (oneB M || oneB M.reflect) = true) :
    MachineDecidedBy M (decide M) := by
  intro q t
  unfold decide
  cases hL : oneB M with
  | true =>
    exact machineDecidedBy_left M hL q t
  | false =>
    rw [hL, Bool.false_or] at h
    exact (machineDecidedBy_left M.reflect h q t.reflect).trans (haltsFrom_reflect M q t)

/-- A loop on `1` that is the only instruction moving left passes the
    test. -/
theorem oneB_of_leftB {M : TM m 2} (h : leftB M = true) : oneB M = true := by
  obtain ⟨q, hq, h1⟩ := List.any_eq_true.1 h
  unfold loopB at h1
  rw [Bool.and_eq_true] at h1
  refine List.any_eq_true.2 ⟨q, hq, List.any_eq_true.2 ⟨1, List.mem_finRange 1, ?_⟩⟩
  rw [Bool.and_eq_true]
  refine ⟨h1.2, ?_⟩
  unfold kindB
  rw [of_decide_eq_true h1.1]
  show (!(Decidable.decide (q = q) && Decidable.decide ((1 : Fin 2) = 0) &&
    Decidable.decide ((1 : Fin 2) = 1)) || Decidable.decide (TurnLoop.wr M q = 1)) = true
  rw [show Decidable.decide ((1 : Fin 2) = 0) = false from by decide, Bool.and_false,
    Bool.false_and]
  rfl

/-- The test restricted to the shape `Utmost/TurnLoop.lean` adds: the one
    instruction moving left is a loop `δ(q, 0) = (1, L, q)`, and `δ(q, 1)`
    halts or writes `1`. -/
def turnB (M : TM m 2) : Bool :=
  (List.finRange m).any fun q =>
    Decidable.decide (M.trans q 0 = .step 1 .L q) && onlyB M q 0 &&
      Decidable.decide (TurnLoop.wr M q = 1)

/-- Such a machine passes the test. -/
theorem oneB_of_turnB {M : TM m 2} (h : turnB M = true) : oneB M = true := by
  obtain ⟨q, hq, h1⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨⟨h2, h3⟩, h4⟩ := h1
  refine List.any_eq_true.2 ⟨q, hq, List.any_eq_true.2 ⟨0, List.mem_finRange 0, ?_⟩⟩
  rw [Bool.and_eq_true]
  refine ⟨h3, ?_⟩
  unfold kindB
  rw [of_decide_eq_true h2]
  show (!(Decidable.decide (q = q) && Decidable.decide ((0 : Fin 2) = 0) &&
    Decidable.decide ((1 : Fin 2) = 1)) || Decidable.decide (TurnLoop.wr M q = 1)) = true
  rw [h4, Bool.or_true]

/-- The two-symbol machines with a single instruction moving left, or a
    single one moving right, unless it is a loop that reads `0` and writes
    `1` while the same state on a `1` writes `0`. -/
def family : Family m 2 where
  test M := oneB M || oneB M.reflect
  decide := decide
  sound := machineDecidedBy

end OneTurn

end Utmost
