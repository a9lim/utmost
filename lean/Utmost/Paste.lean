import Utmost.Position

/-!
# Cut and paste at a crossing sequence

Lemma P of section 23.3 of `decidability/targets/4x2-structure.md`, for any
machine: a stretch of tape at both ends of which the head crosses in the same
states in the same order can be repeated, and the run stays a run. The note
takes this from the literature from memory; here it is proved, on
configurations with the tape as a function of the cell (`PConf`).

**Crossing sequences.** A *side* is the set of cells up to some cell, or the
set of cells beyond it (`IsSide`). `cs M S t c` is the list of the states the
run from `c` is in just after each of its changes of side among its first `t`
steps. The directions are not listed: they alternate, and the first is fixed
by the side the head starts on.

**Pasting two runs** (`paste`). Let two runs, `X` for `tX` steps and `Y` for
`tY` steps, both start with the head on the side `S` and have the same
crossing sequence. Then the configuration with the state and head of `X`,
the tape of `X` on `S` and the tape of `Y` on the other side (`glue S X Y`)
runs to the configuration put together in the same way from where `X` and
`Y` end (`fin`). The proof follows the pasted run: while its head is on `S`
it does what `X` does there, and the other side is as `Y` last left it;
when `X` leaves `S` in some state, `Y` leaves `S` in that state too, after
steps of its own that touch nothing off `S`, and the pasted run goes on with
`Y`. It is an induction on `tX + tY` in which the two runs change roles at
every crossing.

The theorem also says what the pasted run's crossing sequence is at any other
cut `O`: that of `X` if the cut lies on the side `S`, that of `Y` if it lies
on the other. This is what lets a paste be pasted again.

**Repeating a stretch** (`pump_run`). Let the run from `c` for `T` steps,
with the head starting at or before the cell `γ`, have the same crossing
sequence at the cut after `γ` and at the cut after `γ + l`. `pump c γ l j` is
`c` with the `l` cells after `γ` written `j + 1` times in place of once, and
`pumpEnd e γ l j` the same made from the configuration `e` the run ends in.
Then `pump c γ l j` runs to `pumpEnd (iter M T c) γ l j`, for every `j`. If
the run ends on a halting instruction, so does the repeated one
(`pump_halting`).

**Not here.** The case of a run that never ends, the statement for a visit to
a margin word (`Utmost/Margin.lean`), and the table and the decision of
section 23.3 (Lemmas S1 and S2).
-/

namespace Utmost

namespace Paste

open PConf

variable {m n : Nat}

/-! ## Sides of a cut -/

/-- The other side. -/
def nt (S : Int → Bool) : Int → Bool := fun x => !S x

theorem nt_nt (S : Int → Bool) : nt (nt S) = S := by
  funext x
  show (!!S x) = S x
  cases S x <;> rfl

theorem not_eq_not {a b : Bool} : ((!a) = (!b)) ↔ a = b := by
  cases a <;> cases b <;> decide

theorem eq_false_of_ne {a b : Bool} (h : ¬ a = b) (hb : b = true) : a = false := by
  cases a with
  | false => rfl
  | true => exact absurd hb.symm h

/-- The cells up to `γ`. -/
def upTo (γ : Int) : Int → Bool := fun x => decide (x ≤ γ)

/-- `S` is one side of a cut: the cells up to some cell, or those beyond it. -/
def IsSide (S : Int → Bool) : Prop :=
  ∃ γ : Int, (∀ x, S x = decide (x ≤ γ)) ∨ (∀ x, S x = decide (γ < x))

theorem isSide_upTo (γ : Int) : IsSide (upTo γ) :=
  ⟨γ, Or.inl fun _ => rfl⟩

theorem IsSide.nt {S : Int → Bool} (h : IsSide S) : IsSide (nt S) := by
  obtain ⟨γ, h | h⟩ := h
  · refine ⟨γ, Or.inr fun x => ?_⟩
    show (!S x) = decide (γ < x)
    rw [h x]
    by_cases hx : x ≤ γ
    · rw [decide_eq_true hx, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false hx, decide_eq_true (by omega)]
      rfl
  · refine ⟨γ, Or.inl fun x => ?_⟩
    show (!S x) = decide (x ≤ γ)
    rw [h x]
    by_cases hx : γ < x
    · rw [decide_eq_true hx, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false hx, decide_eq_true (by omega)]
      rfl

/-- A step off a side lands on one cell, whichever cell of the side it starts
    from. -/
theorem IsSide.exit {S : Int → Bool} (h : IsSide S) {p p' r r' : Int} (hp : S p = true)
    (hp' : S p' = false) (hpp : p' = p - 1 ∨ p' = p + 1) (hr : S r = true) (hr' : S r' = false)
    (hrr : r' = r - 1 ∨ r' = r + 1) : p' = r' := by
  obtain ⟨γ, h | h⟩ := h
  · rw [h] at hp hp' hr hr'
    have h1 := of_decide_eq_true hp
    have h2 := of_decide_eq_false hp'
    have h3 := of_decide_eq_true hr
    have h4 := of_decide_eq_false hr'
    omega
  · rw [h] at hp hp' hr hr'
    have h1 := of_decide_eq_true hp
    have h2 := of_decide_eq_false hp'
    have h3 := of_decide_eq_true hr
    have h4 := of_decide_eq_false hr'
    omega

/-! ## Crossing sequences -/

/-- The states the run from `c` is in just after each change of side among
    its first `t` steps. -/
def cs (M : TM m n) (S : Int → Bool) : Nat → PConf m n → List (Fin m)
  | 0, _ => []
  | t + 1, c =>
    if S (next M c).p = S c.p then cs M S t (next M c)
    else (next M c).q :: cs M S t (next M c)

theorem cs_succ_same {M : TM m n} {S : Int → Bool} {c : PConf m n} (t : Nat)
    (h : S (next M c).p = S c.p) : cs M S (t + 1) c = cs M S t (next M c) := by
  show (if S (next M c).p = S c.p then _ else _) = _
  rw [if_pos h]

theorem cs_succ_cross {M : TM m n} {S : Int → Bool} {c : PConf m n} (t : Nat)
    (h : ¬ S (next M c).p = S c.p) :
    cs M S (t + 1) c = (next M c).q :: cs M S t (next M c) := by
  show (if S (next M c).p = S c.p then _ else _) = _
  rw [if_neg h]

/-- The two sides of a cut have one crossing sequence. -/
theorem cs_nt (M : TM m n) (S : Int → Bool) :
    ∀ (t : Nat) (c : PConf m n), cs M (nt S) t c = cs M S t c
  | 0, _ => rfl
  | t + 1, c => by
    by_cases h : S (next M c).p = S c.p
    · rw [cs_succ_same t h, cs_succ_same t (show nt S (next M c).p = nt S c.p from not_eq_not.2 h),
        cs_nt M S t]
    · rw [cs_succ_cross t h,
        cs_succ_cross t (show ¬ nt S (next M c).p = nt S c.p from fun e => h (not_eq_not.1 e)),
        cs_nt M S t]

theorem cs_add (M : TM m n) (S : Int → Bool) (b : Nat) :
    ∀ (a : Nat) (c : PConf m n), cs M S (a + b) c = cs M S a c ++ cs M S b (iter M a c)
  | 0, c => by
    rw [Nat.zero_add]
    rfl
  | a + 1, c => by
    rw [Nat.succ_add, iter_succ']
    by_cases h : S (next M c).p = S c.p
    · rw [cs_succ_same _ h, cs_succ_same _ h, cs_add M S b a]
    · rw [cs_succ_cross _ h, cs_succ_cross _ h, cs_add M S b a]
      rfl

/-- A run that does not change side leaves the other side as it was, and
    crosses no cut that lies on the other side. -/
theorem stay (M : TM m n) (S : Int → Bool) :
    ∀ (t : Nat) (c : PConf m n), cs M S t c = [] →
      S (iter M t c).p = S c.p ∧ (∀ x, S x ≠ S c.p → (iter M t c).f x = c.f x) ∧
        ∀ O : Int → Bool, (∀ x y, S x = S c.p → S y = S c.p → O x = O y) → cs M O t c = []
  | 0, _, _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | t + 1, c, h => by
    by_cases hs : S (next M c).p = S c.p
    · rw [cs_succ_same t hs] at h
      obtain ⟨i1, i2, i3⟩ := stay M S t (next M c) h
      rw [iter_succ']
      refine ⟨i1.trans hs, fun x hx => ?_, fun O hO => ?_⟩
      · rw [i2 x (by rw [hs]; exact hx)]
        exact next_f_of_ne M c (fun e => hx (by rw [e]))
      · rw [cs_succ_same t (hO _ _ hs rfl)]
        exact i3 O (fun x y hx hy => hO x y (hx.trans hs) (hy.trans hs))
    · rw [cs_succ_cross t hs] at h
      exact absurd h (List.cons_ne_nil _ _)

/-- The first change of side of a run that has one. -/
theorem first_cross (M : TM m n) (S : Int → Bool) :
    ∀ (t : Nat) (c : PConf m n) (q : Fin m) (rest : List (Fin m)), cs M S t c = q :: rest →
      ∃ s r, t = s + (r + 1) ∧ cs M S s c = [] ∧
        ¬ S (next M (iter M s c)).p = S (iter M s c).p ∧ (next M (iter M s c)).q = q ∧
        cs M S r (next M (iter M s c)) = rest
  | 0, _, _, _, h => absurd h.symm (List.cons_ne_nil _ _)
  | t + 1, c, q, rest, h => by
    by_cases hs : S (next M c).p = S c.p
    · rw [cs_succ_same t hs] at h
      obtain ⟨s, r, ht, h0, hx, hq, hr⟩ := first_cross M S t (next M c) q rest h
      refine ⟨s + 1, r, by omega, ?_, ?_, ?_, ?_⟩
      · rw [cs_succ_same s hs]
        exact h0
      · rw [iter_succ']
        exact hx
      · rw [iter_succ']
        exact hq
      · rw [iter_succ']
        exact hr
    · rw [cs_succ_cross t hs] at h
      injection h with h1 h2
      exact ⟨0, t, by omega, rfl, hs, h1, h2⟩

/-! ## Pasting two runs -/

/-- The state and head of `a`, the tape of `a` on the side `S` and the tape
    of `b` on the other. -/
def glue (S : Int → Bool) (a b : PConf m n) : PConf m n :=
  ⟨a.q, a.p, fun x => if S x then a.f x else b.f x⟩

/-- The paste of two configurations whose heads are on the same side: the
    state and head are those of the one that is on its own side. -/
def fin (S : Int → Bool) (a b : PConf m n) : PConf m n :=
  if S a.p then glue S a b else glue (nt S) b a

theorem fin_swap (S : Int → Bool) (a b : PConf m n) (h : S a.p = S b.p) :
    fin (nt S) b a = fin S a b := by
  unfold fin
  cases hb : S b.p with
  | false =>
    rw [h, hb, if_neg Bool.false_ne_true, if_pos (show nt S b.p = true by show (!S b.p) = true; rw [hb]; rfl)]
  | true =>
    rw [h, hb, if_pos rfl, if_neg (show ¬ nt S b.p = true by show ¬ (!S b.p) = true; rw [hb]; decide),
      nt_nt]

/-- With its head on `S`, the paste steps as its first part does. -/
theorem next_glue (M : TM m n) (S : Int → Bool) (a b : PConf m n) (ha : S a.p = true) :
    next M (glue S a b) = glue S (next M a) b := by
  have hsym : (glue S a b).f (glue S a b).p = a.f a.p := by
    show (if S a.p then a.f a.p else b.f a.p) = a.f a.p
    rw [if_pos ha]
  cases hM : M.trans a.q (a.f a.p) with
  | halt =>
    have hG : M.trans (glue S a b).q ((glue S a b).f (glue S a b).p) = .halt := by
      rw [hsym]
      exact hM
    rw [next_of_halt hM, next_of_halt hG]
  | step w d q' =>
    have hG : M.trans (glue S a b).q ((glue S a b).f (glue S a b).p) = .step w d q' := by
      rw [hsym]
      exact hM
    rw [next_of_step hM, next_of_step hG]
    refine ext' rfl rfl fun x => ?_
    show (if x = a.p then w else if S x then a.f x else b.f x) =
      (if S x then (if x = a.p then w else a.f x) else b.f x)
    by_cases hx : x = a.p
    · rw [if_pos hx, hx, if_pos ha, if_pos rfl]
    · rw [if_neg hx]
      by_cases hS : S x = true
      · rw [if_pos hS, if_pos hS, if_neg hx]
      · rw [if_neg hS, if_neg hS]

theorem adj (M : TM m n) (c : PConf m n) (h : (next M c).p ≠ c.p) :
    (next M c).p = c.p - 1 ∨ (next M c).p = c.p + 1 := by
  rcases next_p M c with h1 | h1 | h1
  · exact absurd h1 h
  · exact Or.inl h1
  · exact Or.inr h1

/-- **Cut and paste.** Two runs that start on the side `S` and have the same
    crossing sequence paste into a run: the tape of the first on `S`, the tape
    of the second on the other side. At a cut that lies on one side the paste
    has the crossing sequence of the run it took that side from. -/
theorem paste (M : TM m n) :
    ∀ (N tX tY : Nat), tX + tY ≤ N → ∀ (S : Int → Bool), IsSide S →
      ∀ (cX cY : PConf m n), S cX.p = true → S cY.p = true → cs M S tX cX = cs M S tY cY →
        ∃ tG, iter M tG (glue S cX cY) = fin S (iter M tX cX) (iter M tY cY) ∧
          S (iter M tX cX).p = S (iter M tY cY).p ∧
          ∀ O : Int → Bool,
            ((∀ x y, S x = false → S y = false → O x = O y) →
              cs M O tG (glue S cX cY) = cs M O tX cX) ∧
            ((∀ x y, S x = true → S y = true → O x = O y) →
              cs M O tG (glue S cX cY) = cs M O tY cY) := by
  intro N
  induction N with
  | zero =>
    intro tX tY hN S hS cX cY hX hY hcs
    have e1 : tX = 0 := by omega
    have e2 : tY = 0 := by omega
    subst e1 e2
    refine ⟨0, ?_, ?_, fun O => ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · show glue S cX cY = fin S cX cY
      unfold fin
      rw [if_pos hX]
    · show S cX.p = S cY.p
      rw [hX, hY]
  | succ N ih =>
    intro tX tY hN S hS cX cY hX hY hcs
    cases tX with
    | zero =>
      obtain ⟨s1, s2, s3⟩ := stay M S tY cY hcs.symm
      refine ⟨0, ?_, ?_, fun O => ⟨fun _ => rfl, fun hO => ?_⟩⟩
      · show glue S cX cY = fin S cX (iter M tY cY)
        unfold fin
        rw [if_pos hX]
        refine ext' rfl rfl fun x => ?_
        show (if S x then cX.f x else cY.f x) = (if S x then cX.f x else (iter M tY cY).f x)
        by_cases hx : S x = true
        · rw [if_pos hx, if_pos hx]
        · rw [if_neg hx, if_neg hx, s2 x (by rw [hY]; exact hx)]
      · show S cX.p = S (iter M tY cY).p
        rw [s1, hX, hY]
      · show ([] : List (Fin m)) = cs M O tY cY
        rw [s3 O (fun x y hx hy => hO x y (hx.trans hY) (hy.trans hY))]
    | succ t =>
      by_cases hs : S (next M cX).p = S cX.p
      · -- The first run stays on its side: the paste takes the same step.
        have hX' : S (next M cX).p = true := hs.trans hX
        rw [cs_succ_same t hs] at hcs
        obtain ⟨tG, e1, e2, e3⟩ := ih t tY (by omega) S hS (next M cX) cY hX' hY hcs
        refine ⟨tG + 1, ?_, ?_, fun O => ⟨fun hO => ?_, fun hO => ?_⟩⟩
        · rw [iter_succ', next_glue M S cX cY hX, iter_succ']
          exact e1
        · rw [iter_succ']
          exact e2
        · have hg := (e3 O).1 hO
          by_cases ho : O (next M cX).p = O cX.p
          · rw [cs_succ_same tG (show O (next M (glue S cX cY)).p = O (glue S cX cY).p by
              rw [next_glue M S cX cY hX]; exact ho), cs_succ_same t ho, next_glue M S cX cY hX]
            exact hg
          · rw [cs_succ_cross tG (show ¬ O (next M (glue S cX cY)).p = O (glue S cX cY).p by
              rw [next_glue M S cX cY hX]; exact ho), cs_succ_cross t ho,
              next_glue M S cX cY hX, hg]
            rfl
        · have hg := (e3 O).2 hO
          have ho : O (next M cX).p = O cX.p := hO _ _ hX' hX
          rw [cs_succ_same tG (show O (next M (glue S cX cY)).p = O (glue S cX cY).p by
            rw [next_glue M S cX cY hX]; exact ho), next_glue M S cX cY hX]
          exact hg
      · -- The first run leaves its side: so does the second, and they change roles.
        have hX' : S (next M cX).p = false := eq_false_of_ne hs hX
        rw [cs_succ_cross t hs] at hcs
        obtain ⟨s, r, rfl, h0, hx, hq, hr⟩ := first_cross M S tY cY _ _ hcs.symm
        obtain ⟨s1, s2, s3⟩ := stay M S s cY h0
        have hYs : S (iter M s cY).p = true := s1.trans hY
        have hY' : S (next M (iter M s cY)).p = false := eq_false_of_ne hx hYs
        have hp : (next M cX).p = (next M (iter M s cY)).p :=
          hS.exit hX hX' (adj M cX (fun e => hs (by rw [e]))) hYs hY'
            (adj M _ (fun e => hx (by rw [e])))
        have hG : glue S (next M cX) cY = glue (nt S) (next M (iter M s cY)) (next M cX) := by
          refine ext' hq.symm hp fun x => ?_
          show (if S x then (next M cX).f x else cY.f x) =
            (if nt S x then (next M (iter M s cY)).f x else (next M cX).f x)
          cases hxS : S x with
          | true =>
            rw [if_pos rfl, if_neg (show ¬ nt S x = true by show ¬ (!S x) = true; rw [hxS]; decide)]
          | false =>
            rw [if_neg Bool.false_ne_true,
              if_pos (show nt S x = true by show (!S x) = true; rw [hxS]; rfl),
              next_f_of_ne M _ (fun e => by rw [e, hYs] at hxS; exact Bool.noConfusion hxS)]
            exact (s2 x (by rw [hY, hxS]; decide)).symm
        have hcs' : cs M (nt S) r (next M (iter M s cY)) = cs M (nt S) t (next M cX) := by
          rw [cs_nt, cs_nt]
          exact hr
        obtain ⟨tG, e1, e2, e3⟩ := ih r t (by omega) (nt S) hS.nt (next M (iter M s cY))
          (next M cX) (by show (!S _) = true; rw [hY']; rfl) (by show (!S _) = true; rw [hX']; rfl)
          hcs'
        have eY : iter M r (next M (iter M s cY)) = iter M (s + (r + 1)) cY := by
          rw [Nat.add_comm s (r + 1), iter_add, iter_succ']
        have eX : iter M t (next M cX) = iter M (t + 1) cX := (iter_succ' M t cX).symm
        rw [eY, eX] at e1 e2
        have hside : S (iter M (t + 1) cX).p = S (iter M (s + (r + 1)) cY).p :=
          (not_eq_not.1 e2).symm
        refine ⟨tG + 1, ?_, hside, fun O => ⟨fun hO => ?_, fun hO => ?_⟩⟩
        · rw [iter_succ', next_glue M S cX cY hX, hG, e1]
          exact fin_swap S _ _ hside
        · have hg := (e3 O).2 (fun x y hx hy => hO x y (not_eq_not.1 (hx.trans (by rfl : true = !false)))
            (not_eq_not.1 (hy.trans (by rfl : true = !false))))
          by_cases ho : O (next M cX).p = O cX.p
          · rw [cs_succ_same tG (show O (next M (glue S cX cY)).p = O (glue S cX cY).p by
              rw [next_glue M S cX cY hX]; exact ho), cs_succ_same t ho, next_glue M S cX cY hX, hG]
            exact hg
          · rw [cs_succ_cross tG (show ¬ O (next M (glue S cX cY)).p = O (glue S cX cY).p by
              rw [next_glue M S cX cY hX]; exact ho), cs_succ_cross t ho,
              next_glue M S cX cY hX, hG, hg]
            exact congrArg (· :: cs M O t (next M cX)) hq
        · have hg := (e3 O).1 (fun x y hx hy => hO x y (not_eq_not.1 (hx.trans (by rfl : false = !true)))
            (not_eq_not.1 (hy.trans (by rfl : false = !true))))
          rw [cs_add M O (r + 1) s cY, s3 O (fun x y hx hy => hO x y (hx.trans hY) (hy.trans hY)),
            List.nil_append]
          by_cases ho : O (next M cX).p = O cX.p
          · have ho' : O (next M (iter M s cY)).p = O (iter M s cY).p := by
              rw [← hp, ho]
              exact hO _ _ hX hYs
            rw [cs_succ_same tG (show O (next M (glue S cX cY)).p = O (glue S cX cY).p by
              rw [next_glue M S cX cY hX]; exact ho), cs_succ_same r ho', next_glue M S cX cY hX, hG]
            exact hg
          · have ho' : ¬ O (next M (iter M s cY)).p = O (iter M s cY).p := by
              rw [← hp, ← hO _ _ hX hYs]
              exact ho
            rw [cs_succ_cross tG (show ¬ O (next M (glue S cX cY)).p = O (glue S cX cY).p by
              rw [next_glue M S cX cY hX]; exact ho), cs_succ_cross r ho', next_glue M S cX cY hX,
              hG, hg]
            rfl

/-! ## Shifting a configuration -/

/-- The configuration moved `d` cells to the right. -/
def shift (d : Int) (c : PConf m n) : PConf m n :=
  ⟨c.q, c.p + d, fun x => c.f (x - d)⟩

theorem next_shift' (M : TM m n) (d : Int) (c : PConf m n) :
    next M (shift d c) = shift d (next M c) := by
  have hsym : (shift d c).f (shift d c).p = c.f c.p := by
    show c.f (c.p + d - d) = c.f c.p
    rw [Int.add_sub_cancel]
  cases hM : M.trans c.q (c.f c.p) with
  | halt =>
    have hG : M.trans (shift d c).q ((shift d c).f (shift d c).p) = .halt := by
      rw [hsym]
      exact hM
    rw [next_of_halt hM, next_of_halt hG]
  | step w dir q' =>
    have hG : M.trans (shift d c).q ((shift d c).f (shift d c).p) = .step w dir q' := by
      rw [hsym]
      exact hM
    rw [next_of_step hM, next_of_step hG]
    refine ext' rfl ?_ fun x => ?_
    · show c.p + d + dir.delta = c.p + dir.delta + d
      omega
    · show (if x = c.p + d then w else c.f (x - d)) = (if x - d = c.p then w else c.f (x - d))
      by_cases hx : x = c.p + d
      · rw [if_pos hx, if_pos (by omega)]
      · rw [if_neg hx, if_neg (by omega)]

theorem iter_shift (M : TM m n) (d : Int) (c : PConf m n) :
    ∀ t, iter M t (shift d c) = shift d (iter M t c)
  | 0 => rfl
  | t + 1 => by
    show next M (iter M t (shift d c)) = shift d (next M (iter M t c))
    rw [iter_shift M d c t, next_shift']

theorem cs_shift (M : TM m n) (S : Int → Bool) (d : Int) :
    ∀ (t : Nat) (c : PConf m n), cs M S t (shift d c) = cs M (fun x => S (x + d)) t c
  | 0, _ => rfl
  | t + 1, c => by
    by_cases h : S ((next M c).p + d) = S (c.p + d)
    · rw [cs_succ_same (S := S) t (show S (next M (shift d c)).p = S (shift d c).p by
        rw [next_shift']; exact h), cs_succ_same (S := fun x => S (x + d)) t h, next_shift',
        cs_shift M S d t]
    · rw [cs_succ_cross (S := S) t (show ¬ S (next M (shift d c)).p = S (shift d c).p by
        rw [next_shift']; exact h), cs_succ_cross (S := fun x => S (x + d)) t h, next_shift',
        cs_shift M S d t]
      rfl

/-! ## Repeating a stretch -/

/-- `c` with the `l` cells after `γ` written `j + 1` times in place of once:
    up to `γ + l` it is `c`, and beyond it is the same with one repetition
    fewer, moved `l` cells to the right. -/
def pump (c : PConf m n) (γ l : Int) : Nat → PConf m n
  | 0 => c
  | j + 1 => glue (upTo (γ + l)) c (shift l (pump c γ l j))

/-- The same made from the configuration `e` a run ends in: its state and
    head are those of `e`, moved with the cells beyond the stretch if the head
    of `e` is there. -/
def pumpEnd (e : PConf m n) (γ l : Int) : Nat → PConf m n
  | 0 => e
  | j + 1 => fin (upTo (γ + l)) e (shift l (pumpEnd e γ l j))

theorem pump_p (c : PConf m n) (γ l : Int) : ∀ j, (pump c γ l j).p = c.p
  | 0 => rfl
  | _ + 1 => rfl

/-- **Lemma P.** A run whose head starts at or before the cell `γ` and that
    has the same crossing sequence at the cut after `γ` and at the cut after
    `γ + l` is still a run when the `l` cells between the cuts are repeated:
    the repeated configuration runs to the repeated end, and its crossing
    sequence at the cut after `γ` is the one it was. -/
theorem pump_run (M : TM m n) (c : PConf m n) (γ l : Int) (hl : 0 < l) (T : Nat) (hc : c.p ≤ γ)
    (h : cs M (upTo γ) T c = cs M (upTo (γ + l)) T c) :
    ∀ j, ∃ t, iter M t (pump c γ l j) = pumpEnd (iter M T c) γ l j ∧
      cs M (upTo γ) t (pump c γ l j) = cs M (upTo γ) T c
  | 0 => ⟨T, rfl, rfl⟩
  | j + 1 => by
    obtain ⟨t, e1, e2⟩ := pump_run M c γ l hl T hc h j
    have hside : (fun x => upTo (γ + l) (x + l)) = upTo γ := by
      funext x
      show decide (x + l ≤ γ + l) = decide (x ≤ γ)
      by_cases hx : x ≤ γ
      · rw [decide_eq_true hx, decide_eq_true (by omega)]
      · rw [decide_eq_false hx, decide_eq_false (by omega)]
    have hcs : cs M (upTo (γ + l)) T c = cs M (upTo (γ + l)) t (shift l (pump c γ l j)) := by
      rw [cs_shift, hside, e2, h]
    obtain ⟨tG, g1, _, g3⟩ := paste M (T + t) T t (Nat.le_refl _) (upTo (γ + l))
      (isSide_upTo _) c (shift l (pump c γ l j)) (decide_eq_true (by omega))
      (by
        show decide ((pump c γ l j).p + l ≤ γ + l) = true
        rw [pump_p]
        exact decide_eq_true (by omega)) hcs
    refine ⟨tG, ?_, ?_⟩
    · show iter M tG (glue (upTo (γ + l)) c (shift l (pump c γ l j))) =
        fin (upTo (γ + l)) (iter M T c) (shift l (pumpEnd (iter M T c) γ l j))
      rw [g1, iter_shift, e1]
    · refine (g3 (upTo γ)).1 fun x y hx hy => ?_
      have h1 : ¬ x ≤ γ + l := of_decide_eq_false hx
      have h2 : ¬ y ≤ γ + l := of_decide_eq_false hy
      show decide (x ≤ γ) = decide (y ≤ γ)
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]

/-- Where the head of the repeated end is: where it was, if that is at or
    before the second cut, and beyond every repetition otherwise. -/
theorem pumpEnd_p (e : PConf m n) (γ l : Int) (hl : 0 < l) :
    ∀ j, (e.p ≤ γ + l → (pumpEnd e γ l j).p = e.p) ∧ (γ + l < e.p → γ + l < (pumpEnd e γ l j).p)
  | 0 => ⟨fun _ => rfl, fun h => h⟩
  | j + 1 => by
    constructor
    · intro h
      show (fin (upTo (γ + l)) e (shift l (pumpEnd e γ l j))).p = e.p
      unfold fin
      rw [if_pos (show upTo (γ + l) e.p = true from decide_eq_true h)]
      rfl
    · intro h
      have ih := (pumpEnd_p e γ l hl j).2 h
      show γ + l < (fin (upTo (γ + l)) e (shift l (pumpEnd e γ l j))).p
      unfold fin
      rw [if_neg (show ¬ upTo (γ + l) e.p = true by
        rw [show upTo (γ + l) e.p = false from decide_eq_false (by omega)]; decide)]
      show γ + l < (pumpEnd e γ l j).p + l
      omega

/-- If the run ends on a halting instruction, so does the repeated one. -/
theorem pump_halting (M : TM m n) (e : PConf m n) (γ l : Int) (hl : 0 < l) (he : halting M e) :
    ∀ j, halting M (pumpEnd e γ l j)
  | 0 => he
  | j + 1 => by
    have ih := pump_halting M e γ l hl he j
    show M.trans (fin (upTo (γ + l)) e (shift l (pumpEnd e γ l j))).q
      ((fin (upTo (γ + l)) e (shift l (pumpEnd e γ l j))).f
        (fin (upTo (γ + l)) e (shift l (pumpEnd e γ l j))).p) = .halt
    by_cases hp : e.p ≤ γ + l
    · have hS : upTo (γ + l) e.p = true := decide_eq_true hp
      unfold fin
      rw [if_pos hS]
      show M.trans e.q (if upTo (γ + l) e.p then e.f e.p else _) = .halt
      rw [if_pos hS]
      exact he
    · have hS : upTo (γ + l) e.p = false := decide_eq_false hp
      have hq := (pumpEnd_p e γ l hl j).2 (by omega)
      have hZ : nt (upTo (γ + l)) ((pumpEnd e γ l j).p + l) = true := by
        show (!decide ((pumpEnd e γ l j).p + l ≤ γ + l)) = true
        rw [decide_eq_false (by omega)]
        rfl
      unfold fin
      rw [if_neg (by rw [hS]; decide)]
      show M.trans (pumpEnd e γ l j).q
        (if nt (upTo (γ + l)) ((pumpEnd e γ l j).p + l) then
          (pumpEnd e γ l j).f ((pumpEnd e γ l j).p + l - l) else _) = .halt
      rw [if_pos hZ, Int.add_sub_cancel]
      exact ih

end Paste

end Utmost
