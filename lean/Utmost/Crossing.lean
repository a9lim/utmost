import Utmost.Position
import Utmost.Pigeonhole
import Utmost.Family

/-!
# Machines that cross every boundary a bounded number of times

A *boundary* is the line between two neighbouring cells, and the head
*crosses* it when it moves from one to the other. This file proves that
halting is decidable for a machine `M` once there is a number `C` such that
in every halting run of `M` every boundary is crossed at most `C` times
(`Crossing.Bounded M C`), for any number of states and symbols. The decider
runs the machine for a number of steps computed from `C` and the length of
the tape (`Crossing.decide`, `Crossing.machineDecidedBy`).

The argument is the one that goes back to Hennie's crossing sequences.

- `cross M c β t` is the *crossing sequence* of boundary `β` (between cells
  `β` and `β + 1`) after `t` steps: the state the machine is in just after
  each crossing, in order.
- `pump`: in a halting run, two boundaries in the blank tape right of the
  start, both crossed, do not have the same crossing sequence. What happens
  right of a boundary depends only on the states the head arrives in, so with
  equal sequences the head would spend as many steps right of the further
  boundary as right of the nearer one (`matched_all`), and it spends fewer.
- `range_right`, `range_left`: there are fewer than `(m + 1) ^ C` sequences
  of at most `C` states, so the head never goes more than that many cells
  beyond the tape it started on. The left side is the right side of the mirror
  image.
- `time_le`: every step crosses one boundary, so the run is no longer than
  `C` times the number of boundaries in reach.

The bound need not be the same for every tape. `BoundedOn M C` takes a
function `C` of the tape, `decideOn` runs the machine for the steps that
bound gives, and `machineDecidedBy_on` is the general statement;
`Utmost/FirstVisit.lean` uses it with a bound that grows with the tape.

`lcross` counts the crossings from right to left only. They alternate with
those from left to right, so a bound on them is a bound on all
(`cross_length_le`), and that is the form in which the tests of
`Utmost/Window.lean` supply the hypothesis.
-/

namespace Utmost

namespace Crossing

open PConf

variable {m n : Nat}

/-! ## Crossing sequences -/

/-- The crossing sequence of boundary `β`, between cells `β` and `β + 1`,
    over the first `t` steps: the state after each crossing. -/
def cross (M : TM m n) (c : PConf m n) (β : Int) : Nat → List (Fin m)
  | 0 => []
  | t + 1 =>
    if (β < (iter M t c).p ↔ β < (iter M (t + 1) c).p) then cross M c β t
    else cross M c β t ++ [(iter M (t + 1) c).q]

theorem cross_succ_same (M : TM m n) (c : PConf m n) (β : Int) (t : Nat)
    (h : β < (iter M t c).p ↔ β < (iter M (t + 1) c).p) :
    cross M c β (t + 1) = cross M c β t := by
  show (if _ then _ else _) = _
  rw [if_pos h]

theorem cross_succ_diff (M : TM m n) (c : PConf m n) (β : Int) (t : Nat)
    (h : ¬ (β < (iter M t c).p ↔ β < (iter M (t + 1) c).p)) :
    cross M c β (t + 1) = cross M c β t ++ [(iter M (t + 1) c).q] := by
  show (if _ then _ else _) = _
  rw [if_neg h]

/-- Two positions on the same side of `β`, from two disjunctions of
    comparisons (which `omega` proves without excluded middle; an `↔` goal it
    would split classically). -/
theorem same_side {β x y : Int} (h1 : x ≤ β ∨ β < y) (h2 : y ≤ β ∨ β < x) :
    (β < x ↔ β < y) :=
  ⟨fun hx => h1.elim (fun h => absurd hx (Int.not_lt.mpr h)) id,
    fun hy => h2.elim (fun h => absurd hy (Int.not_lt.mpr h)) id⟩

/-- Two positions on different sides of `β`. -/
theorem diff_side {β x y : Int} (h1 : β < x ∨ β < y) (h2 : x ≤ β ∨ y ≤ β) :
    ¬ (β < x ↔ β < y) := fun h => by
  have hb : β < x ∧ β < y := h1.elim (fun hx => ⟨hx, h.1 hx⟩) (fun hy => ⟨h.2 hy, hy⟩)
  clear h h1
  rcases h2 with h2 | h2 <;> omega

theorem cross_prefix (M : TM m n) (c : PConf m n) (β : Int) {t t' : Nat} (h : t ≤ t') :
    ∃ l, cross M c β t' = cross M c β t ++ l := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | @step t' _ ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases hs : (β < (iter M t' c).p ↔ β < (iter M (t' + 1) c).p)
    · exact ⟨l, by rw [cross_succ_same M c β t' hs, hl]⟩
    · exact ⟨l ++ [(iter M (t' + 1) c).q], by
        rw [cross_succ_diff M c β t' hs, hl, List.append_assoc]⟩

theorem cross_length_mono (M : TM m n) (c : PConf m n) (β : Int) {t t' : Nat} (h : t ≤ t') :
    (cross M c β t).length ≤ (cross M c β t').length := by
  obtain ⟨l, hl⟩ := cross_prefix M c β h
  rw [hl, List.length_append]
  exact Nat.le_add_right _ _

/-- The number of the first `t` configurations with the head right of `β`. -/
def ins (M : TM m n) (c : PConf m n) (β : Int) : Nat → Nat
  | 0 => 0
  | t + 1 => ins M c β t + if β < (iter M t c).p then 1 else 0

theorem ins_succ_in (M : TM m n) (c : PConf m n) (β : Int) (t : Nat)
    (h : β < (iter M t c).p) : ins M c β (t + 1) = ins M c β t + 1 := by
  show ins M c β t + (if _ then 1 else 0) = _
  rw [if_pos h]

theorem ins_succ_out (M : TM m n) (c : PConf m n) (β : Int) (t : Nat)
    (h : ¬ β < (iter M t c).p) : ins M c β (t + 1) = ins M c β t := by
  show ins M c β t + (if _ then 1 else 0) = _
  rw [if_neg h]
  rfl

theorem ins_mono (M : TM m n) (c : PConf m n) (β : Int) {t t' : Nat} (h : t ≤ t') :
    ins M c β t ≤ ins M c β t' := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step t' _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem ins_le (M : TM m n) (c : PConf m n) {β β' : Int} (h : β ≤ β') :
    ∀ t, ins M c β' t ≤ ins M c β t := by
  intro t
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    by_cases h' : β' < (iter M t c).p
    · rw [ins_succ_in M c β' t h', ins_succ_in M c β t (by omega)]
      omega
    · rw [ins_succ_out M c β' t h']
      exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem ins_lt (M : TM m n) (c : PConf m n) {β β' : Int} (h : β ≤ β') {s : Nat}
    (h1 : β < (iter M s c).p) (h2 : (iter M s c).p ≤ β') :
    ∀ k, ins M c β' (s + 1 + k) < ins M c β (s + 1 + k) := by
  intro k
  induction k with
  | zero =>
    show ins M c β' (s + 1) < ins M c β (s + 1)
    rw [ins_succ_in M c β s h1, ins_succ_out M c β' s (by omega)]
    exact Nat.lt_succ_of_le (ins_le M c h s)
  | succ k ih =>
    show ins M c β' (s + 1 + k + 1) < ins M c β (s + 1 + k + 1)
    by_cases h' : β' < (iter M (s + 1 + k) c).p
    · rw [ins_succ_in M c β' _ h', ins_succ_in M c β _ (by omega)]
      omega
    · rw [ins_succ_out M c β' _ h']
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

/-! ## Two boundaries with the same crossing sequence -/

section Pump

variable {M : TM m n} {c : PConf m n} {T : Nat}

/-- From a time at which the head is left of `β'` and `β'` has crossings still
    to come, the next crossing: it goes right, and nothing right of `β'` has
    changed in between. -/
theorem next_cross (hT : HaltsAt M c T) (β' : Int) :
    ∀ (k u : Nat), u + k = T → (iter M u c).p ≤ β' →
      (cross M c β' u).length < (cross M c β' T).length →
      ∃ v, u < v ∧ v ≤ T ∧ (iter M v c).p = β' + 1 ∧
        (∀ x, β' < x → (iter M v c).f x = (iter M u c).f x) ∧
        cross M c β' v = cross M c β' u ++ [(iter M v c).q] ∧
        ins M c β' v = ins M c β' u := by
  intro k
  induction k with
  | zero =>
    intro u hu _ hlen
    rw [Nat.add_zero] at hu
    rw [hu] at hlen
    exact absurd hlen (Nat.lt_irrefl _)
  | succ k ih =>
    intro u hu hp hlen
    have hnh := hT.before u (by omega)
    have hstep := next_p_of_not_halting hnh
    have hpe : (iter M (u + 1) c).p = (next M (iter M u c)).p := rfl
    have hf : ∀ x, β' < x → (iter M (u + 1) c).f x = (iter M u c).f x :=
      fun x hx => next_f_of_ne M (iter M u c) (by omega)
    have hins : ins M c β' (u + 1) = ins M c β' u := ins_succ_out M c β' u (by omega)
    by_cases h1 : (iter M (u + 1) c).p ≤ β'
    · have hc : cross M c β' (u + 1) = cross M c β' u :=
        cross_succ_same M c β' u (same_side (by omega) (by omega))
      obtain ⟨v, hv1, hv2, hv3, hv4, hv5, hv6⟩ := ih (u + 1) (by omega) h1 (by rw [hc]; exact hlen)
      refine ⟨v, by omega, hv2, hv3, fun x hx => (hv4 x hx).trans (hf x hx), ?_, ?_⟩
      · rw [hv5, hc]
      · rw [hv6, hins]
    · exact ⟨u + 1, Nat.lt_succ_self u, by omega, by omega, hf,
        cross_succ_diff M c β' u (diff_side (by omega) (by omega)), hins⟩

/-- Time `u'` right of `β'` looks like time `u` right of `β`: the same tape
    there, as many crossings so far, as many steps spent there, and the head
    either out of both or in the same state at the same distance. -/
def Matched (M : TM m n) (c : PConf m n) (β β' : Int) (u u' : Nat) : Prop :=
  (∀ x, β < x → (iter M u' c).f (x + (β' - β)) = (iter M u c).f x) ∧
  (cross M c β' u').length = (cross M c β u).length ∧
  ins M c β' u' = ins M c β u ∧
  ((β < (iter M u c).p ∧ (iter M u' c).q = (iter M u c).q ∧
      (iter M u' c).p = (iter M u c).p + (β' - β)) ∨
    ((iter M u c).p ≤ β ∧ (iter M u' c).p ≤ β'))

/-- With equal crossing sequences, every time of the run has a matching time
    for the further boundary. -/
theorem matched_all (hT : HaltsAt M c T) {β β' : Int} (hβ : β < β') (hp0 : c.p ≤ β)
    (hf0 : ∀ x, β < x → c.f (x + (β' - β)) = c.f x)
    (hcross : cross M c β T = cross M c β' T) :
    ∀ u, u ≤ T → ∃ u', u' ≤ T ∧ Matched M c β β' u u' := by
  intro u
  induction u with
  | zero =>
    intro _
    exact ⟨0, Nat.zero_le T, hf0, rfl, rfl, Or.inr ⟨hp0, by
      show c.p ≤ β'
      omega⟩⟩
  | succ u ih =>
    intro hu
    obtain ⟨u', hu', hf, hlen, hins, hcase⟩ := ih (by omega)
    have hnh := hT.before u (by omega)
    have hstep := next_p_of_not_halting hnh
    have hpe : (iter M (u + 1) c).p = (next M (iter M u c)).p := rfl
    rcases hcase with ⟨hin, hq, hp⟩ | ⟨hout, hout'⟩
    · -- The head is right of `β` at `u` and right of `β'` at `u'`.
      have hs : (iter M u' c).f (iter M u' c).p = (iter M u c).f (iter M u c).p := by
        rw [hp]
        exact hf _ hin
      have hnh' : ¬ halting M (iter M u' c) := by
        intro hh
        apply hnh
        show M.trans (iter M u c).q ((iter M u c).f (iter M u c).p) = .halt
        rw [← hq, ← hs]
        exact hh
      have hu'T : u' < T := by
        refine Nat.lt_of_le_of_ne hu' ?_
        intro e
        rw [e] at hnh'
        exact hnh' hT.halt
      obtain ⟨hq1, hp1, hf1⟩ := next_shift (M := M) hq hp hs
      have hpe' : (iter M (u' + 1) c).p = (next M (iter M u' c)).p := rfl
      have hin' : β' < (iter M u' c).p := by omega
      refine ⟨u' + 1, hu'T, fun x hx => hf1 x (hf x hx), ?_, ?_, ?_⟩
      · by_cases hside : β < (iter M (u + 1) c).p
        · rw [cross_succ_same M c β u (same_side (by omega) (by omega)),
            cross_succ_same M c β' u' (same_side (by omega) (by omega))]
          exact hlen
        · rw [cross_succ_diff M c β u (diff_side (by omega) (by omega)),
            cross_succ_diff M c β' u' (diff_side (by omega) (by omega)),
            List.length_append, List.length_append, hlen]
          rfl
      · rw [ins_succ_in M c β u hin, ins_succ_in M c β' u' hin', hins]
      · by_cases hside : β < (iter M (u + 1) c).p
        · exact Or.inl ⟨hside, hq1, hp1⟩
        · exact Or.inr ⟨by omega, by omega⟩
    · -- The head is left of both.
      have hfu : ∀ x, β < x → (iter M (u + 1) c).f x = (iter M u c).f x :=
        fun x hx => next_f_of_ne M (iter M u c) (by omega)
      have hinsu : ins M c β (u + 1) = ins M c β u := ins_succ_out M c β u (by omega)
      by_cases hside : β < (iter M (u + 1) c).p
      · -- It enters: find the entry on the other side.
        have hcu : cross M c β (u + 1) = cross M c β u ++ [(iter M (u + 1) c).q] :=
          cross_succ_diff M c β u (diff_side (by omega) (by omega))
        have hlt : (cross M c β' u').length < (cross M c β' T).length := by
          have h1 := cross_length_mono M c β hu
          rw [hcu, List.length_append] at h1
          rw [← hcross, hlen]
          exact h1
        obtain ⟨v, hv1, hv2, hv3, hv4, hv5, hv6⟩ :=
          next_cross hT β' (T - u') u' (by omega) hout' hlt
        have hqv : (iter M v c).q = (iter M (u + 1) c).q := by
          obtain ⟨l1, e1⟩ := cross_prefix M c β hu
          obtain ⟨l2, e2⟩ := cross_prefix M c β' hv2
          rw [hcu] at e1
          rw [hv5] at e2
          have e3 : (cross M c β u ++ [(iter M (u + 1) c).q]) ++ l1 =
              (cross M c β' u' ++ [(iter M v c).q]) ++ l2 := by
            rw [← e1, ← e2, hcross]
          have e4 := (List.append_inj e3 (by
            rw [List.length_append, List.length_append, hlen]
            rfl)).1
          have e5 := (List.append_inj e4 hlen.symm).2
          exact (List.cons.inj e5).1.symm
        refine ⟨v, hv2, ?_, ?_, ?_, Or.inl ⟨hside, hqv, by omega⟩⟩
        · intro x hx
          rw [hv4 _ (by omega), hfu x hx]
          exact hf x hx
        · rw [hv5, hcu, List.length_append, List.length_append, hlen]
          rfl
        · rw [hv6, hinsu, hins]
      · -- It stays out.
        refine ⟨u', hu', ?_, ?_, ?_, Or.inr ⟨by omega, hout'⟩⟩
        · intro x hx
          rw [hfu x hx]
          exact hf x hx
        · rw [cross_succ_same M c β u (same_side (by omega) (by omega))]
          exact hlen
        · rw [hinsu, hins]

/-- In a halting run, two boundaries in a stretch of tape that starts out
    periodic, right of the head, do not have the same crossing sequence if the
    head ever stands between them. -/
theorem pump (hT : HaltsAt M c T) {β β' : Int} (hβ : β < β') (hp0 : c.p ≤ β)
    (hf0 : ∀ x, β < x → c.f (x + (β' - β)) = c.f x)
    (hcross : cross M c β T = cross M c β' T)
    (hvisit : ∃ s, s ≤ T ∧ β < (iter M s c).p ∧ (iter M s c).p ≤ β') : False := by
  obtain ⟨s, hs, h1, h2⟩ := hvisit
  have key : ∀ t, t ≤ T + 1 → ins M c β t ≤ ins M c β' (T + 1) := by
    intro t
    induction t with
    | zero => exact fun _ => Nat.zero_le _
    | succ t ih =>
      intro ht
      by_cases hin : β < (iter M t c).p
      · obtain ⟨u', hu', _, _, hins, hcase⟩ := matched_all hT hβ hp0 hf0 hcross t (by omega)
        rcases hcase with ⟨_, _, hp⟩ | ⟨hout, _⟩
        · have h1 := ins_succ_in M c β' u' (by omega)
          have h2 := ins_mono M c β' (show u' + 1 ≤ T + 1 by omega)
          rw [ins_succ_in M c β t hin]
          omega
        · omega
      · rw [ins_succ_out M c β t hin]
        exact ih (by omega)
  have h3 := ins_lt M c (Int.le_of_lt hβ) h1 h2 (T - s)
  have e : s + 1 + (T - s) = T + 1 := by omega
  rw [e] at h3
  exact absurd (key (T + 1) (Nat.le_refl _)) (Nat.not_le_of_lt h3)

end Pump

/-! ## How far the head goes -/

/-- A list of states as a number. Different lists get different numbers. -/
def code (m : Nat) : List (Fin m) → Nat
  | [] => 0
  | q :: l => (m + 1) * code m l + (q.val + 1)

theorem code_lt (m : Nat) : ∀ (l : List (Fin m)) (C : Nat), l.length ≤ C → code m l < (m + 1) ^ C
  | [], _, _ => Nat.pow_pos (Nat.succ_pos m)
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | q :: l, C + 1, h => by
    have ih := code_lt m l C (Nat.le_of_succ_le_succ h)
    have h1 : (m + 1) * (code m l + 1) ≤ (m + 1) * (m + 1) ^ C := Nat.mul_le_mul_left _ ih
    rw [Nat.pow_succ']
    have h2 : (m + 1) * (code m l + 1) = (m + 1) * code m l + (m + 1) := Nat.mul_succ _ _
    have := q.isLt
    show (m + 1) * code m l + (q.val + 1) < (m + 1) * (m + 1) ^ C
    omega

theorem code_inj (m : Nat) : ∀ (l l' : List (Fin m)), code m l = code m l' → l = l'
  | [], [], _ => rfl
  | [], q :: l, h => by
    have h' : 0 = (m + 1) * code m l + (q.val + 1) := h
    omega
  | q :: l, [], h => by
    have h' : (m + 1) * code m l + (q.val + 1) = 0 := h
    omega
  | q :: l, q' :: l', h => by
    have h' : (m + 1) * code m l + (q.val + 1) = (m + 1) * code m l' + (q'.val + 1) := h
    have hq := q.isLt
    have hq' := q'.isLt
    have h1 := congrArg (· % (m + 1)) h'
    simp only [Nat.mul_add_mod] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    have h2 := congrArg (· / (m + 1)) h'
    simp only [Nat.mul_add_div (Nat.succ_pos m)] at h2
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at h2
    have e1 : q = q' := Fin.ext (by omega)
    have e2 : l = l' := code_inj m l l' (by omega)
    rw [e1, e2]

section Range

variable {M : TM m n} {c : PConf m n} {T : Nat}

/-- In a halting run that crosses every boundary at most `C` times, the head
    goes at most `(m + 1) ^ C` cells into a stretch of tape that is all one
    symbol. -/
theorem range_right (hT : HaltsAt M c T) {C : Nat} (hC : ∀ β, (cross M c β T).length ≤ C)
    {b : Int} (hp0 : c.p ≤ b) {s0 : Fin n} (hf0 : ∀ x, b < x → c.f x = s0) :
    ∀ t, t ≤ T → (iter M t c).p ≤ b + ((m + 1) ^ C : Nat) := by
  intro t ht
  refine Decidable.byContradiction fun hgt => ?_
  have hlt : ∀ i, i ≤ (m + 1) ^ C → code m (cross M c (b + (i : Nat)) T) < (m + 1) ^ C :=
    fun i _ => code_lt m _ C (hC _)
  obtain ⟨i, j, hij, hj, he⟩ :=
    exists_repeat_nat ((m + 1) ^ C) (fun i => code m (cross M c (b + (i : Nat)) T)) hlt
  have hcross := code_inj m _ _ he
  obtain ⟨s, hs, hps⟩ := exists_pos_eq M c t (b + (i : Nat) + 1) (by omega) (by omega)
  refine pump hT (β := b + (i : Nat)) (β' := b + (j : Nat)) (by omega) (by omega) ?_ hcross
    ⟨s, Nat.le_trans hs ht, by omega, by omega⟩
  intro x hx
  rw [hf0 x (by omega), hf0 _ (by omega)]

/-- Crossing sequences of the mirror image. -/
theorem cross_reflect (M : TM m n) (c : PConf m n) (β : Int) :
    ∀ t, cross M.reflect c.reflect β t = cross M c (-β - 1) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have e1 : (iter M.reflect t c.reflect).p = -(iter M t c).p := by rw [iter_reflect]; rfl
    have e2 : (iter M.reflect (t + 1) c.reflect).p = -(iter M (t + 1) c).p := by
      rw [iter_reflect]; rfl
    have e3 : (iter M.reflect (t + 1) c.reflect).q = (iter M (t + 1) c).q := by
      rw [iter_reflect]; rfl
    by_cases h1 : -β - 1 < (iter M t c).p <;> by_cases h2 : -β - 1 < (iter M (t + 1) c).p
    · rw [cross_succ_same M c _ t (iff_of_true h1 h2),
        cross_succ_same M.reflect c.reflect β t (by rw [e1, e2]; exact same_side (by omega) (by omega)), ih]
    · rw [cross_succ_diff M c _ t (diff_side (by omega) (by omega)),
        cross_succ_diff M.reflect c.reflect β t (by rw [e1, e2]; exact diff_side (by omega) (by omega)),
        ih, e3]
    · rw [cross_succ_diff M c _ t (diff_side (by omega) (by omega)),
        cross_succ_diff M.reflect c.reflect β t (by rw [e1, e2]; exact diff_side (by omega) (by omega)),
        ih, e3]
    · rw [cross_succ_same M c _ t (iff_of_false h1 h2),
        cross_succ_same M.reflect c.reflect β t (by rw [e1, e2]; exact same_side (by omega) (by omega)), ih]

/-- The same on the left. -/
theorem range_left (hT : HaltsAt M c T) {C : Nat} (hC : ∀ β, (cross M c β T).length ≤ C)
    {b : Int} (hp0 : -b ≤ c.p) {s0 : Fin n} (hf0 : ∀ x, x < -b → c.f x = s0) :
    ∀ t, t ≤ T → -(b + ((m + 1) ^ C : Nat)) ≤ (iter M t c).p := by
  intro t ht
  have h := range_right hT.reflect (C := C) (fun β => by rw [cross_reflect]; exact hC _)
    (b := b) (show -c.p ≤ b by omega) (s0 := s0) (fun x hx => hf0 (-x) (by omega)) t ht
  have e : (iter M.reflect t c.reflect).p = -(iter M t c).p := by rw [iter_reflect]; rfl
  omega

end Range

/-! ## How long the run lasts -/

/-- The crossings of the `k` boundaries from `lo` on, over the first `t`
    steps. -/
def total (M : TM m n) (c : PConf m n) (lo : Int) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, t => total M c lo k t + (cross M c (lo + (k : Nat)) t).length

theorem total_zero (M : TM m n) (c : PConf m n) (lo : Int) : ∀ k, total M c lo k 0 = 0
  | 0 => rfl
  | k + 1 => by
    show total M c lo k 0 + 0 = 0
    rw [total_zero M c lo k]

theorem total_le (M : TM m n) (c : PConf m n) (lo : Int) {C t : Nat}
    (hC : ∀ β, (cross M c β t).length ≤ C) : ∀ k, total M c lo k t ≤ k * C
  | 0 => Nat.zero_le _
  | k + 1 => by
    have ih := total_le M c lo hC k
    have h := hC (lo + (k : Nat))
    show total M c lo k t + (cross M c (lo + (k : Nat)) t).length ≤ (k + 1) * C
    rw [Nat.succ_mul]
    omega

/-- A step that does not halt crosses exactly one boundary. -/
theorem cross_length_step (M : TM m n) (c : PConf m n) {t : Nat}
    (hnh : ¬ halting M (iter M t c)) :
    ∃ β0 : Int, ((iter M t c).p = β0 ∧ (iter M (t + 1) c).p = β0 + 1 ∨
        (iter M t c).p = β0 + 1 ∧ (iter M (t + 1) c).p = β0) ∧
      ∀ β, (cross M c β (t + 1)).length =
        (cross M c β t).length + if β = β0 then 1 else 0 := by
  have hpe : (iter M (t + 1) c).p = (next M (iter M t c)).p := rfl
  have hlen : ∀ (β0 : Int), ¬ (β0 < (iter M t c).p ↔ β0 < (iter M (t + 1) c).p) →
      (∀ β, β ≠ β0 → (β < (iter M t c).p ↔ β < (iter M (t + 1) c).p)) →
      ∀ β, (cross M c β (t + 1)).length = (cross M c β t).length + if β = β0 then 1 else 0 := by
    intro β0 hd hs β
    by_cases hβ : β = β0
    · subst hβ
      rw [if_pos rfl, cross_succ_diff M c β t hd, List.length_append]
      rfl
    · rw [if_neg hβ, cross_succ_same M c β t (hs β hβ)]
      rfl
  rcases next_p_of_not_halting hnh with h | h
  · exact ⟨(iter M t c).p - 1, Or.inr ⟨by omega, by omega⟩,
      hlen _ (diff_side (by omega) (by omega)) (fun β _ => same_side (by omega) (by omega))⟩
  · exact ⟨(iter M t c).p, Or.inl ⟨rfl, by omega⟩,
      hlen _ (diff_side (by omega) (by omega)) (fun β _ => same_side (by omega) (by omega))⟩

theorem total_step (M : TM m n) (c : PConf m n) (lo : Int) {t : Nat} {β0 : Int}
    (h : ∀ β, (cross M c β (t + 1)).length = (cross M c β t).length + if β = β0 then 1 else 0) :
    ∀ k, total M c lo k (t + 1) =
      total M c lo k t + if lo ≤ β0 ∧ β0 < lo + (k : Nat) then 1 else 0
  | 0 => by
    show 0 = 0 + if lo ≤ β0 ∧ β0 < lo + ((0 : Nat) : Int) then 1 else 0
    rw [if_neg (by omega)]
  | k + 1 => by
    show total M c lo k (t + 1) + (cross M c (lo + (k : Nat)) (t + 1)).length =
      total M c lo k t + (cross M c (lo + (k : Nat)) t).length +
        if lo ≤ β0 ∧ β0 < lo + ((k + 1 : Nat) : Int) then 1 else 0
    rw [total_step M c lo h k, h]
    by_cases h1 : lo + (k : Nat) = β0
    · rw [if_pos h1, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
      omega
    · rw [if_neg h1]
      by_cases h2 : lo ≤ β0 ∧ β0 < lo + (k : Nat)
      · rw [if_pos h2, if_pos ⟨by omega, by omega⟩]
        omega
      · rw [if_neg h2]
        replace h2 := Decidable.not_and_iff_not_or_not.mp h2
        rw [if_neg (by omega)]
        omega

/-- A halting run in which the head stays on `k + 1` cells and crosses every
    boundary at most `C` times has at most `k · C` steps before it halts. -/
theorem time_le {M : TM m n} {c : PConf m n} {T : Nat} (hT : HaltsAt M c T) {C : Nat}
    (hC : ∀ β, (cross M c β T).length ≤ C) (lo : Int) (k : Nat)
    (hrange : ∀ t, t ≤ T → lo ≤ (iter M t c).p ∧ (iter M t c).p ≤ lo + (k : Nat)) :
    T ≤ k * C := by
  have key : ∀ t, t ≤ T → total M c lo k t = t := by
    intro t
    induction t with
    | zero => exact fun _ => total_zero M c lo k
    | succ t ih =>
      intro ht
      obtain ⟨β0, h1, h3⟩ := cross_length_step M c (hT.before t (by omega))
      have r1 := hrange t (by omega)
      have r2 := hrange (t + 1) ht
      have r3 : lo ≤ β0 ∧ β0 < lo + (k : Nat) := ⟨by omega, by omega⟩
      rw [total_step M c lo h3 k, ih (by omega), if_pos r3]
  have h := total_le M c lo hC k
  rw [key T (Nat.le_refl T)] at h
  exact h

/-! ## Crossings from right to left -/

/-- The number of crossings of `β` from right to left in the first `t` steps. -/
def lcross (M : TM m n) (c : PConf m n) (β : Int) : Nat → Nat
  | 0 => 0
  | t + 1 => lcross M c β t + if β < (iter M t c).p ∧ ¬ β < (iter M (t + 1) c).p then 1 else 0

theorem lcross_succ_pos (M : TM m n) (c : PConf m n) (β : Int) (t : Nat)
    (h : β < (iter M t c).p ∧ ¬ β < (iter M (t + 1) c).p) :
    lcross M c β (t + 1) = lcross M c β t + 1 := by
  show lcross M c β t + (if _ then 1 else 0) = _
  rw [if_pos h]

theorem lcross_succ_neg (M : TM m n) (c : PConf m n) (β : Int) (t : Nat)
    (h : ¬ (β < (iter M t c).p ∧ ¬ β < (iter M (t + 1) c).p)) :
    lcross M c β (t + 1) = lcross M c β t := by
  show lcross M c β t + (if _ then 1 else 0) = _
  rw [if_neg h]
  rfl

/-- Crossings alternate in direction, so at most one more goes right than
    left. -/
theorem cross_length_le (M : TM m n) (c : PConf m n) (β : Int) :
    ∀ t, (cross M c β t).length + (if β < c.p then 1 else 0) =
      2 * lcross M c β t + (if β < (iter M t c).p then 1 else 0) := by
  intro t
  induction t with
  | zero =>
    show 0 + (if β < c.p then 1 else 0) = 2 * 0 + (if β < c.p then 1 else 0)
    omega
  | succ t ih =>
    by_cases h1 : β < (iter M t c).p <;> by_cases h2 : β < (iter M (t + 1) c).p
    · rw [cross_succ_same M c β t (iff_of_true h1 h2), lcross_succ_neg M c β t (by omega), if_pos h2]
      rw [if_pos h1] at ih
      exact ih
    · rw [cross_succ_diff M c β t (fun h => h2 (h.1 h1)), lcross_succ_pos M c β t ⟨h1, h2⟩,
        if_neg h2,
        List.length_append]
      rw [if_pos h1] at ih
      show (cross M c β t).length + 1 + _ = _
      omega
    · rw [cross_succ_diff M c β t (fun h => h1 (h.2 h2)), lcross_succ_neg M c β t (by omega),
        if_pos h2,
        List.length_append]
      rw [if_neg h1] at ih
      show (cross M c β t).length + 1 + _ = _
      omega
    · rw [cross_succ_same M c β t (iff_of_false h1 h2), lcross_succ_neg M c β t (by omega),
        if_neg h2]
      rw [if_neg h1] at ih
      exact ih

/-! ## The decider -/

/-- In every halting run of `M` every boundary is crossed at most `C` times. -/
def Bounded (M : TM m n) (C : Nat) : Prop :=
  ∀ (c : PConf m n) (T : Nat), HaltsAt M c T → ∀ β : Int, (cross M c β T).length ≤ C

/-- A bound on the crossings from right to left is a bound on all. -/
theorem bounded_of_lcross (M : TM m n) (B : Nat)
    (h : ∀ (c : PConf m n) (T : Nat), HaltsAt M c T → ∀ β : Int, lcross M c β T ≤ B) :
    Bounded M (2 * B + 1) := by
  intro c T hT β
  have h1 := cross_length_le M c β T
  have h2 := h c T hT β
  by_cases h3 : β < (iter M T c).p
  · rw [if_pos h3] at h1
    omega
  · rw [if_neg h3] at h1
    omega

variable [NeZero n]

/-- Steps the decider runs: `C` for each boundary in reach, and one to halt. -/
def fuel (m C : Nat) (t : Tape n) : Nat :=
  (t.left.length + t.right.length + 2 * (m + 1) ^ C) * C + 1

/-- Every boundary is crossed at most `C t` times in a halting run that starts
    on the tape `t`: a bound that may grow with the tape. -/
def BoundedOn (M : TM m n) (C : Tape n → Nat) : Prop :=
  ∀ (q : Fin m) (t : Tape n) (T : Nat), HaltsAt M (PConf.ofTape q 0 t) T →
    ∀ β : Int, (cross M (PConf.ofTape q 0 t) β T).length ≤ C t

/-- Run the machine for `fuel` steps, with the bound for the tape. -/
def decideOn (C : Tape n → Nat) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  (run M (fuel m (C t) t) (.running q t)).isHalted

/-- Halting is decidable, from every state and every finite-support tape, for
    every machine whose crossings of a boundary before it halts are bounded by
    a computable function of the tape. -/
theorem machineDecidedBy_on (M : TM m n) (C : Tape n → Nat) (h : BoundedOn M C) :
    MachineDecidedBy M (decideOn C M) := by
  intro q t
  constructor
  · intro hd
    exact ⟨_, hd⟩
  · rintro ⟨k, hk⟩
    obtain ⟨T, hT1, hT2⟩ := exists_first (PConf.halting_of_run M k q t 0 hk)
    have hT : HaltsAt M (PConf.ofTape q 0 t) T := ⟨hT1, hT2⟩
    have hC := h q t T hT
    have hr := range_right hT hC (b := (t.right.length : Nat)) (s0 := blank n)
      (show (0 : Int) ≤ _ by omega) (fun x hx => t.cell_right 0 x (by omega))
    have hl := range_left hT hC (b := (t.left.length : Nat)) (s0 := blank n)
      (show -((t.left.length : Nat) : Int) ≤ (0 : Int) by omega)
      (fun x hx => t.cell_left 0 x (by omega))
    have ht := time_le hT hC (-((t.left.length : Nat) + (((m + 1) ^ C t : Nat) : Int)))
      (t.left.length + t.right.length + 2 * (m + 1) ^ C t) (fun s hs => by
        have h1 := hr s hs
        have h2 := hl s hs
        constructor
        · omega
        · rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul]
          omega)
    refine isHalted_run_mono M ?_ (PConf.run_of_halting M T q t 0 hT1)
    show T + 1 ≤ (t.left.length + t.right.length + 2 * (m + 1) ^ C t) * C t + 1
    omega

/-- Run the machine for `fuel` steps. -/
def decide (C : Nat) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  (run M (fuel m C t) (.running q t)).isHalted

/-- Halting is decidable, from every state and every finite-support tape, for
    every machine that crosses every boundary a bounded number of times before
    it halts. -/
theorem machineDecidedBy (M : TM m n) (C : Nat) (h : Bounded M C) :
    MachineDecidedBy M (decide C M) :=
  machineDecidedBy_on M (fun _ => C) fun _ _ T hT => h _ T hT

end Crossing

end Utmost
