import Utmost.Extent

/-!
# Extent certificates with keys whose visits never come back

The extent family (`Utmost.Extent`) shows that every visit ends, by halting,
escaping or coming back as its table says, by induction on a measure that
falls at each sub-visit on a tail (`vOK`). Some machines push a word of
unbounded length ahead of them: a visit from `q` on a word `W` makes, nested
inside it, another visit from `q` on all of `W`, which does the same, so that
neither ever comes back or halts. The key of such a visit calls itself and no
measure falls.

The table covers every visit that comes back or halts, by induction on the
length of that visit and whatever the measure: the outcomes of a key contain
what its cell processes compute from the outcomes of the keys they look up
(`tableOK`). So a key of the table with no outcomes describes only words whose
visits never come back and never halt. The certificate here lists such keys,
`E` (`emptyOK`). The check of the measure lets a sub-visit through when the
full key of its word is listed (`trefs`), and the decider stops at the start
of a visit on such a word as it stops at an escape (`escE`).

Nothing there halts (`empty_runs`). The visit from such a configuration ends
as the cell process of its first cell says (`cellAt`), and the table covers
that (`coverC`): it halts or comes back only as the key's outcomes say, and
there are none, so it reaches an escape or another such configuration after
at least one step. By induction on the time a halt would take, no halt comes.

The rest is `Utmost.Extent` with this one more kind of escape, `Esc`, and with
`LandsC` asking for at least one step before an escape as well as before a
come-back.
-/

namespace Utmost

namespace ExtentEsc

open Extent hiding decide decided check
open Walk (cell pre ez BT code entR entL cell_nil cell_cons_zero cell_cons_succ cell_tail
  headD_eq_cell ez_iff ez_trans ez_head ez_tail ez_cons ez_refl pre_ez ez_nil pre_take pre_cons
  entR_of entL_of step_left step_right step_halt)

variable {m n : Nat} [NeZero n]

variable (M : TM m n) (c : Extent.Cert m n) (E : BT (Fin m × AW n))

/-! ## The listed keys -/

/-- `(q, a)` is a listed key, at its code. -/
def inE (q : Fin m) (a : AW n) : Bool :=
  match E.find? (acode c.dfa.nc q a) with
  | some e => decide (e.1 = q) && decide (e.2 = a)
  | none => false

/-- The configuration in state `q` on `t` starts a visit on a word whose full
    key is listed. -/
def emptyB (q : Fin m) (t : Tape n) : Bool := inE c E q (full c.dfa c.K (t.head :: t.left))

/-- An escape of `Utmost.Walk`, or the start of a visit on a word whose full
    key is listed. -/
def escE (q : Fin m) (t : Tape n) : Bool := Walk.escB c.toWalk q t || emptyB c E q t

/-- The listed keys are keys of the table, not the blank word's, with no
    outcomes. -/
def emptyOK : Bool :=
  E.toList.all fun e => has c e.1 e.2 && !isBlankA e.2 && (get c e.1 e.2).toList.isEmpty

/-- `Extent.trefs`, letting a sub-visit through when the full key of its word
    is listed. -/
def trefs (k v l : Nat) (mf : Int) : Nat → Fin m → Fin n → AW n → Nat → Option Int → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, q, x, a, g, z =>
    match M.trans q x with
    | .step w .L q2 => has c q2 a && inR c (clsA c.dfa a) &&
        refine c.dfa c.K (fun f' => edgeOK c k v l q2 g (wdl c a mf z) f' || inE c E q2 f') a &&
        (get c q2 a).toList.all fun od =>
          match od.1 with
          | none => true
          | some (r, a', g') => trefs k v l mf f r w a' (gadd c.cap g g') (WalkW.wadd z od.2)
    | _ => true

/-- `Extent.keyT` through `trefs`. -/
def keyT (q : Fin m) (f : AW n) : Bool :=
  (headsA c.dfa f).all fun xa => trefs M c E (rkAt c q f) (potAt c q f) (lo f)
    (muFrom c.dfa c.wt f.1 f.2) c.fuel q xa.1 xa.2 0 (some (hw c.wt f xa.1 xa.2))

/-- `Extent.keyV` through `trefs`. -/
def keyV (q : Fin m) (f : AW n) : Bool := cond (isSimA c f) (simAt M c q f.1) (keyT M c E q f)

/-- `Extent.vOK` through `trefs`. -/
def vOK : Bool := (List.finRange m).all fun q => !entL M q ||
  (List.range c.dfa.nc).all fun l => decide (l = 0) || !inR c l ||
    allRef c.dfa (keyV M c E q) c.K [] l

/-- `Extent.checkL` with `vOK` through `trefs`, and the listed keys checked. -/
def checkL : Bool :=
  Walk.escOK M c.toWalk && procOK M c && blankOK M c && tableOK M c && vOK M c E &&
    gliderOK M c && nodesOK M c && startOK M c && rOK c && closedOK c && emptyOK c E

variable {c E} in
omit [NeZero n] in
theorem inE_spec {q : Fin m} {a : AW n} (h : inE c E q a = true) :
    ∃ e ∈ E.toList, e.1 = q ∧ e.2 = a := by
  unfold inE at h
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨e, BT.find?_mem _ _ _ he, h⟩
  · exact absurd h Bool.false_ne_true

/-! ## How a visit ends -/

/-- The run from `s` reaches an escape. -/
def Esc (s : Config m n) : Prop :=
  ∃ q' t', Reaches M s (.running q' t') ∧ escE c E q' t' = true

/-- The run from `s` reaches an escape after at least one step. -/
def EscC (s : Config m n) : Prop :=
  ∃ q' t' j, run M (j + 1) s = .running q' t' ∧ escE c E q' t' = true

/-- How the run from `s`, a visit with `R` on its right, ends: it escapes;
    or it halts, and `H` holds; or it comes back onto `R`, in a state a move
    to the right enters, leaving a word of which `B` holds. -/
def Lands (s : Config m n) (R : List (Fin n)) (H : Prop) (B : Fin m → List (Fin n) → Prop) :
    Prop :=
  Esc M c E s ∨ ((∃ t', Reaches M s (.halted t')) ∧ H) ∨
    (∃ r L', Reaches M s (.running r (Tape.atR L' R)) ∧ entR M r = true ∧ B r L')

/-- `Lands`, escaping or coming back after at least one step. -/
def LandsC (s : Config m n) (R : List (Fin n)) (H : Prop) (B : Fin m → List (Fin n) → Prop) :
    Prop :=
  EscC M c E s ∨ ((∃ t', Reaches M s (.halted t')) ∧ H) ∨
    (∃ r L' j, run M (j + 1) s = .running r (Tape.atR L' R) ∧ entR M r = true ∧ B r L')


/-- The visit from `q` on `L` ends, as the table says. -/
def VisitAt (q : Fin m) (L : List (Fin n)) : Prop :=
  ∀ R, Lands M c E (.running q (Tape.atL L R)) R (CovH c q L) (CovB c q L)


variable {M c E}

theorem Esc.pre {s s' : Config m n} (h : Reaches M s s') (h' : Esc M c E s') : Esc M c E s := by
  obtain ⟨q', t', h1, h2⟩ := h'
  exact ⟨q', t', h.trans h1, h2⟩

theorem EscC.pre {s s' : Config m n} (h : Reaches M s s') (h' : EscC M c E s') : EscC M c E s := by
  obtain ⟨q', t', j, h1, h2⟩ := h'
  obtain ⟨k, rfl⟩ := h
  exact ⟨q', t', k + j, by rw [show k + j + 1 = k + (j + 1) by omega, run_add, h1], h2⟩

theorem EscC.of_step {s s' : Config m n} (h : step M s = s') (h' : Esc M c E s') : EscC M c E s := by
  obtain ⟨q', t', ⟨j, h1⟩, h2⟩ := h'
  refine ⟨q', t', j, ?_, h2⟩
  show run M j (step M s) = _
  rw [h, h1]

theorem EscC.esc {s : Config m n} (h : EscC M c E s) : Esc M c E s := by
  obtain ⟨q', t', j, h1, h2⟩ := h
  exact ⟨q', t', ⟨j + 1, h1⟩, h2⟩

/-- An escape of `Utmost.Walk` is one here. -/
theorem Esc.of_walk {s : Config m n} (h : Extent.Esc M c s) : Esc M c E s := by
  obtain ⟨q', t', h1, h2⟩ := h
  exact ⟨q', t', h1, by simp [escE, h2]⟩

/-- A visit on a nonblank word whose full key is listed escapes at once. -/
theorem start_esc {q : Fin m} {L : List (Fin n)} (hL : ¬ ext L = 0)
    (he : inE c E q (full c.dfa c.K L) = true) (R : List (Fin n)) :
    Esc M c E (.running q (Tape.atL L R)) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x u =>
    refine ⟨q, Tape.atL (x :: u) R, ⟨0, rfl⟩, ?_⟩
    simp only [escE, emptyB, Bool.or_eq_true]
    exact Or.inr he

theorem LandsC.pre {s s' : Config m n} {R : List (Fin n)} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : Reaches M s s') (h' : LandsC M c E s' R H B) :
    LandsC M c E s R H B := by
  rcases h' with h1 | ⟨⟨t', h1⟩, h2⟩ | ⟨r, L', j, h1, h2, h3⟩
  · exact Or.inl (EscC.pre h h1)
  · exact Or.inr (Or.inl ⟨⟨t', h.trans h1⟩, h2⟩)
  · obtain ⟨k, rfl⟩ := h
    refine Or.inr (Or.inr ⟨r, L', k + j, ?_, h2, h3⟩)
    rw [show k + j + 1 = k + (j + 1) by omega, run_add, h1]

theorem LandsC.mono {s : Config m n} {R : List (Fin n)} {H H' : Prop}
    {B B' : Fin m → List (Fin n) → Prop} (h : LandsC M c E s R H B) (hH : H → H')
    (hB : ∀ r L, B r L → B' r L) : LandsC M c E s R H' B' := by
  rcases h with h | ⟨h1, h2⟩ | ⟨r, L, j, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, hH h2⟩)
  · exact Or.inr (Or.inr ⟨r, L, j, h1, h2, hB _ _ h3⟩)

theorem LandsC.lands {s : Config m n} {R : List (Fin n)} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : LandsC M c E s R H B) : Lands M c E s R H B := by
  rcases h with h | h | ⟨r, L, j, h1, h2, h3⟩
  · exact Or.inl h.esc
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨r, L, ⟨j + 1, h1⟩, h2, h3⟩)

theorem Lands.mono {s : Config m n} {R : List (Fin n)} {H : Prop}
    {B B' : Fin m → List (Fin n) → Prop} (h : Lands M c E s R H B)
    (hB : ∀ r L, B r L → B' r L) : Lands M c E s R H B' := by
  rcases h with h | h | ⟨r, L, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨r, L, h1, h2, hB _ _ h3⟩)

/-! ## Cells -/

/-- A run onto a cell holding `x`, with `Lb` below, ends as the cell process
    says, given that the sub-visits it makes end: by induction on the fuel of
    `T`, a check that follows the cell process through the table (`refs`, or
    `trefs`) and holds at a word describing `Lb`, with the word's growth
    since `b0` bounded; an invariant `I` of the word below that the
    sub-visits keep holds of the word below at the end. -/
theorem cell_gen (b0 : Nat) (w0 : Int) (T : Nat → Fin m → Fin n → AW n → Nat → Option Int → Bool)
    (I : List (Fin n) → Prop)
    (h0 : ∀ q x a g z, T 0 q x a g z = false)
    (hs : ∀ f q x a g z w q2, M.trans q x = .step w .L q2 → T (f + 1) q x a g z = true →
      has c q2 a = true ∧ ∀ r a' g' d, (some (r, a', g'), d) ∈ (get c q2 a).toList →
        T f r w a' (gadd c.cap g g') (WalkW.wadd z d) = true)
    (hsub : ∀ f q x a g z w q2 Lb, M.trans q x = .step w .L q2 → T (f + 1) q x a g z = true →
      ma c.dfa a Lb = true → GB c.cap g (ext Lb) b0 →
      WalkW.Ok (muW c.dfa c.wt (Lb.drop a.1.length)) w0 z → I Lb → ∀ R,
        Lands M c E (.running q2 (Tape.atL Lb R)) R (CovH c q2 Lb)
          (fun r L' => CovB c q2 Lb r L' ∧ I L')) :
    ∀ f q x Lb R, I Lb →
      (∃ a0 g0 z0, ma c.dfa a0 Lb = true ∧ GB c.cap g0 (ext Lb) b0 ∧
        WalkW.Ok (muW c.dfa c.wt (Lb.drop a0.1.length)) w0 z0 ∧ T f q x a0 g0 z0 = true) →
      LandsC M c E (.running q ⟨Lb, x, R⟩) R (PH M c f q x Lb)
        (fun r L' => PB M c f q x Lb r L' ∧ I L'.tail)
  | 0, q, x, _, _, _, ⟨a0, g0, z0, _, _, _, h⟩ => by
    rw [h0 q x a0 g0 z0] at h; exact absurd h Bool.false_ne_true
  | f + 1, q, x, Lb, R, hI, ⟨a0, g0, z0, hm0, hg0, hz0, hT⟩ => by
    cases hT' : M.trans q x with
    | halt =>
      refine Or.inr (Or.inl ⟨⟨_, Reaches.of_step (step_halt hT' _ _)⟩, fun a g _ _ => ⟨none, ?_⟩⟩)
      simp [proc, hT']
    | step w d q2 =>
      cases d with
      | R =>
        refine Or.inr (Or.inr ⟨q2, w :: Lb, 0, step_right hT' _ _, entR_of hT',
          ⟨fun a g b hm _ hg => ⟨consA c.dfa c.K w a, g, some (cutW c.dfa c.wt c.K w a),
            by simp [proc, hT'], ma_consA c.K w hm, hg, ?_⟩, hI⟩⟩)
        simp only [WB, WalkW.Ok]
        rw [cut_spec c.K w hm]
        push_cast
        omega
      | L =>
        have s1 := Reaches.of_step (step_left (M := M) hT' Lb R)
        obtain ⟨hh0, hrec⟩ := hs f q x a0 g0 z0 w q2 hT' hT
        rcases hsub f q x a0 g0 z0 w q2 Lb hT' hT hm0 hg0 hz0 hI (w :: R) with he | ⟨⟨t', hh⟩, hc⟩ |
            ⟨r, L1, hr, _, hc, hI1⟩
        · exact Or.inl (EscC.of_step (step_left (M := M) hT' Lb R) he)
        · refine Or.inr (Or.inl ⟨⟨t', s1.trans hh⟩, fun a g hm hrefs => ?_⟩)
          simp only [refs, hT', Bool.and_eq_true] at hrefs
          obtain ⟨d0, hd0⟩ := hc a hrefs.1 hm
          refine ⟨none, ?_⟩
          simp only [proc, hT', List.mem_flatMap]
          exact ⟨(none, d0), hd0, List.mem_singleton_self _⟩
        · obtain ⟨A1, g1, d1, hm1, hA1, hg1, hw1⟩ := hc a0 hh0 hm0
          have ih := cell_gen b0 w0 T I h0 hs hsub f r w L1 R hI1
            ⟨A1, gadd c.cap g0 g1, WalkW.wadd z0 d1, hA1, hg0.add hg1, WalkW.Ok.trans hz0 hw1,
              hrec r A1 g1 d1 hm1⟩
          refine LandsC.pre (s1.trans hr) (LandsC.mono ih ?_ ?_)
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

/-! ## Visits -/

/-- What `checkL` checks, one by one. -/
structure Spec (M : TM m n) (c : Extent.Cert m n) (E : BT (Fin m × AW n)) : Prop where
  esc : Walk.escOK M c.toWalk = true
  proc : procOK M c = true
  blank : blankOK M c = true
  table : tableOK M c = true
  v : vOK M c E = true
  glider : gliderOK M c = true
  nodes : nodesOK M c = true
  start : startOK M c = true
  r : rOK c = true
  closed : closedOK c = true
  empty : emptyOK c E = true

theorem checkL_spec (h : checkL M c E = true) : Spec M c E := by
  simp only [checkL, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Visits on the blank word end as the table says: by the kernel's
    simulation. -/
theorem blank_visit (h : checkL M c E = true) {q : Fin m} (hq : entL M q = true)
    {L : List (Fin n)} (hL : ext L = 0) : VisitAt M c E q L := by
  intro R
  have hb := List.all_eq_true.mp (checkL_spec h).blank q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at hb
  have hez : ez [] L = true := ez_nil_of_ext hL
  have hspec := Walk.bsim_spec (M := M) (c := c.toWalk) c.bfuel q ⟨[], blank n, []⟩ L.tail R
    (Walk.ez_nil_tail hez)
  have htape : Tape.atL L R = ⟨L.tail, blank n, [] ++ R⟩ := by
    simp only [Tape.atL, List.nil_append, headD_eq_cell, ez_nil hez 0]
  have hma : ∀ A : AW n, ma c.dfa A [] = ma c.dfa A L := fun A => ma_ez hez
  rw [htape]
  unfold blankAt at hb
  generalize Walk.bsim M c.toWalk c.bfuel q ⟨[], blank n, []⟩ = b at hb hspec
  cases b with
  | fail => exact absurd hb Bool.false_ne_true
  | esc => exact Or.inl (Esc.of_walk hspec)
  | halt =>
    refine Or.inr (Or.inl ⟨hspec, fun A hA hm => ?_⟩)
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h1
    obtain ⟨d', hd', -⟩ := memW_spec c h1
    exact ⟨d', hd'⟩
  | back r w =>
    obtain ⟨w', hw, hreach, hent⟩ := hspec
    refine Or.inr (Or.inr ⟨r, w', hreach, hent, fun A hA hm => ?_⟩)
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
    (hb : simAt M c q p = true) : VisitAt M c E q L := by
  intro R
  have hspec := Walk.bsim_spec (M := M) (c := c.toWalk) c.bfuel q ⟨p.tail, p.headD (blank n), []⟩
    L.tail R (ez_tail hez)
  have htape : Tape.atL L R = ⟨L.tail, p.headD (blank n), [] ++ R⟩ := by
    simp only [Tape.atL, List.nil_append, headD_eq_cell, ez_head hez]
  have hma : ∀ A : AW n, ma c.dfa A p = ma c.dfa A L := fun A => ma_ez hez
  rw [htape]
  unfold simAt at hb
  generalize Walk.bsim M c.toWalk c.bfuel q ⟨p.tail, p.headD (blank n), []⟩ = b at hb hspec
  cases b with
  | fail => exact absurd hb Bool.false_ne_true
  | esc => exact Or.inl (Esc.of_walk hspec)
  | halt =>
    refine Or.inr (Or.inl ⟨hspec, fun A hA hm => ?_⟩)
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h1
    obtain ⟨d', hd', -⟩ := memW_spec c h1
    exact ⟨d', hd'⟩
  | back r w =>
    obtain ⟨w', hw, hreach, hent⟩ := hspec
    refine Or.inr (Or.inr ⟨r, w', hreach, hent, fun A hA hm => ?_⟩)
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
theorem sim_case (h : checkL M c E = true) {q : Fin m} (hq : entL M q = true) {L : List (Fin n)}
    (hL : 0 < ext L) (hR : inR c (c.dfa.cls L) = true)
    (hs : isSimA c (full c.dfa c.K L) = true) : VisitAt M c E q L := by
  have hv := List.all_eq_true.mp (checkL_spec h).v q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at hv
  have hc0 : c.dfa.cls L ≠ 0 := DFA.cls_pos.2 hL
  have hv2 := List.all_eq_true.mp hv (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt L))
  simp only [hc0, hR, decide_false, Bool.not_true, Bool.false_or] at hv2
  have hk : keyV M c E q (full c.dfa c.K L) = true :=
    allRef_spec c.K [] L (c.dfa.cls L) (by simp) (by simp [pre]) (by simp) hc0 hv2
  have hf := ma_full (D := c.dfa) c.K L
  unfold keyV at hk
  rw [hs] at hk
  generalize full c.dfa c.K L = F at hf hs hk
  obtain ⟨p, e⟩ := F
  simp only [isSimA, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨he, -⟩ := hs
  subst he
  exact word_visit hf hk

theorem trefs_step {k v l : Nat} {mf : Int} {f : Nat} {q : Fin m} {x : Fin n} {a : AW n}
    {g : Nat} {z : Option Int} {w : Fin n} {q2 : Fin m} (hT : M.trans q x = .step w .L q2)
    (h : trefs M c E k v l mf (f + 1) q x a g z = true) :
    has c q2 a = true ∧ inR c (clsA c.dfa a) = true ∧
      refine c.dfa c.K (fun f' => edgeOK c k v l q2 g (wdl c a mf z) f' || inE c E q2 f') a = true ∧
      ∀ r a' g' d, (some (r, a', g'), d) ∈ (get c q2 a).toList →
        trefs M c E k v l mf f r w a' (gadd c.cap g g') (WalkW.wadd z d) = true := by
  simp only [trefs, hT, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun r a' g' d hm => h.2 _ hm⟩


/-- A sub-visit that the check lets through is in a lower stratum, or in the
    same or a lower one with a smaller measure. -/
theorem edge_cases {k v l g : Nat} {q2 : Fin m} {L Lb : List (Fin n)}
    {dl : Option Int} (hl : l ≤ ext L) (hL : 0 < ext L) (hb : isSimA c (full c.dfa c.K Lb) = false)
    (hg : GB c.cap g (ext Lb) (ext L.tail))
    (hd : WalkW.Ok (muW c.dfa c.wt Lb) (muW c.dfa c.wt L) dl)
    (he : edgeOK c k v l q2 g dl (full c.dfa c.K Lb) = true) :
    rkAt c q2 (full c.dfa c.K Lb) < k ∨
      (rkAt c q2 (full c.dfa c.K Lb) ≤ k ∧ wm c Lb < wm c L) ∨
      (rkAt c q2 (full c.dfa c.K Lb) ≤ k ∧ wm c Lb ≤ wm c L ∧ mu c q2 Lb < ext L * c.B + v) := by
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


theorem inR_tail (h : checkL M c E = true) {L : List (Fin n)} (hL : inR c (c.dfa.cls L) = true) :
    inR c (c.dfa.cls L.tail) = true := by
  cases L with
  | nil => exact hL
  | cons x u =>
    have hr := List.all_eq_true.mp (List.all_eq_true.mp (checkL_spec h).r (c.dfa.cls u)
      (List.mem_range.mpr (DFA.cls_lt u))) x (List.mem_finRange x)
    simp only [DFA.cls] at hL
    simp only [hL, Bool.not_true, Bool.false_or] at hr
    exact hr


/-- The visit on a tail from a key the table has comes back with a tail. -/
theorem back_inR (h : checkL M c E = true) {q : Fin m} {a A' : AW n} {g : Nat} {r : Fin m}
    {d : Option Int} (ha : has c q a = true) (hR : inR c (clsA c.dfa a) = true)
    (ho : (some (r, A', g), d) ∈ (get c q a).toList) : inR c (clsA c.dfa A') = true := by
  obtain ⟨e, he, rfl, rfl, hg⟩ := has_spec c ha
  have hc := List.all_eq_true.mp (checkL_spec h).closed e he
  simp only [hR, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  rw [hg] at ho
  exact hc _ ho

/-- How the visit from `q` on a nonblank word `L` ends, after at least one step, from the cell process
    of its first cell over `a0`, given that the table covers it at `L`. -/
theorem coverC (h : checkL M c E = true) {q : Fin m} {L : List (Fin n)} (hL : 0 < ext L) {R : List (Fin n)}
    {I : List (Fin n) → Prop}
    (hc : LandsC M c E (.running q ⟨L.tail, cell L 0, R⟩) R (PH M c c.fuel q (cell L 0) L.tail)
      (fun r L' => PB M c c.fuel q (cell L 0) L.tail r L' ∧ I L'.tail)) :
    LandsC M c E (.running q (Tape.atL L R)) R (CovH c q L) (fun r L' => CovB c q L r L' ∧ I L'.tail) := by
  have hs := checkL_spec h
  have htape : Tape.atL L R = ⟨L.tail, cell L 0, R⟩ := by
    simp only [Tape.atL, headD_eq_cell]
  rw [htape]
  refine LandsC.mono hc (fun hph A hA hm => ?_) (fun r L' hpb => ⟨fun A hA hm => ?_, hpb.2⟩)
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

/-- `coverC`, as `Lands`. -/
theorem cover (h : checkL M c E = true) {q : Fin m} {L : List (Fin n)} (hL : 0 < ext L) {R : List (Fin n)}
    {I : List (Fin n) → Prop}
    (hc : LandsC M c E (.running q ⟨L.tail, cell L 0, R⟩) R (PH M c c.fuel q (cell L 0) L.tail)
      (fun r L' => PB M c c.fuel q (cell L 0) L.tail r L' ∧ I L'.tail)) :
    Lands M c E (.running q (Tape.atL L R)) R (CovH c q L) (fun r L' => CovB c q L r L' ∧ I L'.tail) :=
  (coverC h hL hc).lands

/-- Every visit on a tail of stratum at most `ρ` ends as the table says, given
    that those of lower strata do: by induction on the measure. -/
theorem visitR_in (h : checkL M c E = true) (ρ ω : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c E q L)
    (ihw : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L < ω → VisitAt M c E q L) :
    ∀ N q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L ≤ ω → mu c q L < N → VisitAt M c E q L
  | 0, _, _, _, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, q, L, hq, hR, hρ, hω, hN => by
    by_cases hL0 : ext L = 0
    · exact blank_visit h hq hL0
    have hL : 0 < ext L := by omega
    have hs := checkL_spec h
    have hv := List.all_eq_true.mp hs.v q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or] at hv
    have hc0 : c.dfa.cls L ≠ 0 := DFA.cls_pos.2 hL
    have hv2 := List.all_eq_true.mp hv (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt L))
    simp only [hc0, hR, decide_false, Bool.not_true, Bool.false_or] at hv2
    have hkv : keyV M c E q (full c.dfa c.K L) = true :=
      allRef_spec c.K [] L (c.dfa.cls L) (by simp) (by simp [pre]) (by simp) hc0 hv2
    by_cases hsim : isSimA c (full c.dfa c.K L) = true
    · exact sim_case h hq hL hR hsim
    have hk : keyT M c E q (full c.dfa c.K L) = true := by
      unfold keyV at hkv
      rw [Bool.eq_false_iff.mpr hsim] at hkv
      exact hkv
    obtain ⟨a0, hmem, hm0⟩ := headsA_spec (ma_full (D := c.dfa) c.K L)
    have ht := List.all_eq_true.mp hk _ hmem
    simp only at ht
    intro R
    have hmL : (muW c.dfa c.wt L : Int) = (muFrom c.dfa c.wt (full c.dfa c.K L).1 (full c.dfa c.K L).2 : Int) +
        (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length) : Int) := by
      exact_mod_cast muW_ma (W := c.wt) (ma_full (D := c.dfa) c.K L)
    have hz0 : WalkW.Ok (muW c.dfa c.wt (L.tail.drop a0.1.length))
        (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length))
        (some (hw c.wt (full c.dfa c.K L) (cell L 0) a0)) := by
      simp only [WalkW.Ok]
      rw [hw_spec (W := c.wt) hmem hm0]
      exact Int.le_refl _
    have hc := cell_gen (E := E) (ext L.tail) (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length))
      (trefs M c E (rkAt c q (full c.dfa c.K L)) (potAt c q (full c.dfa c.K L)) (lo (full c.dfa c.K L))
        (muFrom c.dfa c.wt (full c.dfa c.K L).1 (full c.dfa c.K L).2))
      (fun _ => True)
      (fun _ _ _ _ _ => rfl)
      (fun f q x a g z w q2 hT h => let t := trefs_step hT h; ⟨t.1, t.2.2.2⟩)
      (fun f q' x a g z w q2 Lb hT ht hm hg hz _ R' => by
        refine Lands.mono ?_ fun r L' h => ⟨h, trivial⟩
        by_cases hLb : ext Lb = 0
        · exact blank_visit h (entL_of hT) hLb R'
        have hRb := inR_cls hm (trefs_step hT ht).2.1
        by_cases hsb : isSimA c (full c.dfa c.K Lb) = true
        · exact sim_case h (entL_of hT) (by omega) hRb hsb R'
        have he := refine_spec hm (trefs_step hT ht).2.2.1
        by_cases hE : inE c E q2 (full c.dfa c.K Lb) = true
        · exact Or.inl (start_esc hLb hE R')
        rw [Bool.not_eq_true] at hE
        simp only [hE, Bool.or_false] at he
        have hd := wdl_spec hm hz hmL
        rcases edge_cases (lo_le (ma_full (D := c.dfa) c.K L)) hL (Bool.eq_false_iff.mpr hsb) hg hd
            he with hlt | ⟨hle, hwm⟩ | ⟨hle, hwm, hmu⟩
        · exact ih q2 Lb (entL_of hT) hRb (by omega) R'
        · exact ihw q2 Lb (entL_of hT) hRb (by omega) (by omega) R'
        · refine visitR_in h ρ ω ih ihw N q2 Lb (entL_of hT) hRb (by omega) (by omega) ?_ R'
          unfold mu at hN
          omega)
      c.fuel q (cell L 0) L.tail R trivial
      ⟨a0, 0, some (hw c.wt (full c.dfa c.K L) (cell L 0) a0), hm0, GB.zero, hz0, ht⟩
    exact (cover (I := fun _ => True) h hL hc).mono fun r L' h => h.1

/-- Every visit on a tail of stratum at most `ρ` and weight below `ω` ends as
    the table says, given that those of lower strata do: by induction on the
    weight. -/
theorem visitRW (h : checkL M c E = true) (ρ : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c E q L) :
    ∀ ω q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L < ω → VisitAt M c E q L
  | 0, _, _, _, _, _, hω => absurd hω (Nat.not_lt_zero _)
  | ω + 1, q, L, hq, hR, hρ, hω =>
    visitR_in h ρ ω ih (visitRW h ρ ih ω) _ q L hq hR hρ (by omega) (Nat.lt_succ_self _)

/-- Every visit on a tail ends as the table says: by induction on the stratum. -/
theorem visitR (h : checkL M c E = true) : ∀ ρ q L, entL M q = true → inR c (c.dfa.cls L) = true →
    rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c E q L
  | 0, _, _, _, _, hρ => absurd hρ (Nat.not_lt_zero _)
  | ρ + 1, q, L, hq, hR, hρ =>
    visitRW h ρ (visitR h ρ) _ q L hq hR (by omega) (Nat.lt_succ_self _)

variable (M c E) in
/-- The visit from `q` on `L` ends as the table says, and leaves a word with no
    more cells before its tail. -/
def VisitV (q : Fin m) (L : List (Fin n)) : Prop :=
  ∀ R, Lands M c E (.running q (Tape.atL L R)) R (CovH c q L)
    (fun r L' => CovB c q L r L' ∧ vlen c L' ≤ vlen c L)

/-- A sub-visit, through a key the table has, on a word with at most `j` cells
    before its tail leaves a word with at most `j`, given that the visits on
    words with fewer than `j` cells before their tail do. -/
theorem sub_vlen (h : checkL M c E = true) {j : Nat}
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = false → vlen c L ≤ j → VisitV M c E q L)
    {q2 : Fin m} {a : AW n} {Lb : List (Fin n)} (hq : entL M q2 = true) (ha : has c q2 a = true)
    (hm : ma c.dfa a Lb = true) (hj : vlen c Lb ≤ j) (R : List (Fin n)) :
    Lands M c E (.running q2 (Tape.atL Lb R)) R (CovH c q2 Lb)
      (fun r L' => CovB c q2 Lb r L' ∧ vlen c L' ≤ vlen c Lb) := by
  cases hR : inR c (c.dfa.cls Lb)
  · exact ih q2 Lb hq hR hj R
  · refine (visitR h _ q2 Lb hq hR (Nat.lt_succ_self _) R).mono fun r L' hb => ⟨hb, ?_⟩
    obtain ⟨A', g, d, ho, hA', -, -⟩ := hb a ha hm
    rw [cls_ma hm] at hR
    rw [vlen_of_inR (inR_cls hA' (back_inR h ha hR ho))]
    exact Nat.zero_le _

/-- Every visit on a word that is not a tail ends as the table says: by
    induction on the cells before its tail, which no visit adds to. -/
theorem visitV (h : checkL M c E = true) : ∀ j q L, entL M q = true → inR c (c.dfa.cls L) = false →
    vlen c L ≤ j → VisitV M c E q L
  | j, q, L, hq, hR, hj => by
    have hv := vlen_of_not_inR hR
    have hL : 0 < ext L := by
      have : c.dfa.cls L ≠ 0 := fun h0 => by rw [h0, inR_zero] at hR; exact absurd hR (by decide)
      exact DFA.cls_pos.1 this
    have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (checkL_spec h).proc q
      (List.mem_finRange q)) (cell L 0) (List.mem_finRange _)) (c.dfa.cls L.tail)
      (List.mem_range.mpr (DFA.cls_lt _))
    intro R
    have hc := cell_gen (E := E) (ext L.tail) 0 (fun f q x a _ _ => refs M c f q x a)
      (fun Lb => vlen c Lb ≤ vlen c L.tail)
      (fun _ _ _ _ _ => rfl)
      (fun f q x a g z w q2 hT h => refs_step hT h)
      (fun f q' x a g z w q2 Lb hT hr hm _ _ hI R' => by
        cases j with
        | zero => exfalso; omega
        | succ j =>
          refine (sub_vlen h (visitV h j) (entL_of hT) (refs_step hT hr).1 hm (by omega) R').mono
            fun r L' hb => ⟨hb.1, Nat.le_trans hb.2 hI⟩)
      c.fuel q (cell L 0) L.tail R (Nat.le_refl _)
      ⟨([], c.dfa.cls L.tail), 0, none, ma_nil_cls _, GB.zero, trivial, hp⟩
    refine (cover (I := fun Lb => vlen c Lb ≤ vlen c L.tail) h hL hc).mono fun r L' hb => ⟨hb.1, ?_⟩
    have := vlen_le_tail (c := c) L'
    omega

theorem visit (h : checkL M c E = true) {q : Fin m} (hq : entL M q = true) (L : List (Fin n)) :
    VisitAt M c E q L := by
  cases hR : inR c (c.dfa.cls L)
  · intro R
    exact (visitV h _ q L hq hR (Nat.le_refl _) R).mono fun r L' h => h.1
  · exact visitR h _ q L hq hR (Nat.lt_succ_self _)

/-- A run onto any cell, with any word on its left, ends as the cell process
    says. -/
theorem cellAt (h : checkL M c E = true) (q : Fin m) (x : Fin n) (L R : List (Fin n)) :
    LandsC M c E (.running q ⟨L, x, R⟩) R (PH M c c.fuel q x L) (PB M c c.fuel q x L) := by
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (checkL_spec h).proc q
    (List.mem_finRange q)) x (List.mem_finRange x)) (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt _))
  refine LandsC.mono (cell_gen (ext L) 0 (fun f q x a _ _ => refs M c f q x a) (fun _ => True)
    (fun _ _ _ _ _ => rfl)
    (fun f q x a g z w q2 hT h => refs_step hT h)
    (fun f q x a g z w q2 Lb hT _ _ _ _ _ R' => (visit h (entL_of hT) Lb R').mono fun r L' h => ⟨h, trivial⟩)
    c.fuel q x L R trivial ⟨([], c.dfa.cls L), 0, none, ma_nil_cls _, GB.zero, trivial, hp⟩) id
    fun r L' h => h.1

/-! ## The walk -/

/-- Where the decider stops: an escape, the start of a visit on a word whose
    full key is listed, or the glider. -/
def stopE (c : Extent.Cert m n) (E : BT (Fin m × AW n)) (q : Fin m) (t : Tape n) : Bool :=
  escE c E q t || glideB c q t

variable (M c E)

/-- The run from `s` halts, escapes (`escE`) or meets the glider. -/
abbrev Settles (s : Config m n) : Prop := Rank.Reaches M (stopAt (stopE c E)) s

variable {M c E}

theorem settles_of_landsC {s : Config m n} {R : List (Fin n)} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : LandsC M c E s R H B)
    (hb : ∀ r L', entR M r = true → B r L' → Settles M c E (.running r (Tape.atR L' R))) :
    Settles M c E s := by
  rcases h with ⟨q', t', j, h1, h2⟩ | ⟨⟨t', h1⟩, -⟩ | ⟨r, L', j, h1, h2, h3⟩
  · exact Rank.reaches_of_reaches ⟨j + 1, h1⟩ ⟨0, by simp [stopAt, stopE, h2, run]⟩
  · exact reaches_stop_of_halts _ M s (h1.halts rfl)
  · exact Rank.reaches_of_reaches ⟨j + 1, h1⟩ (hb r L' h2 h3)


theorem glide_settles {q : Fin m} {a : AW n} {L : List (Fin n)} (hg : inG c q a = true)
    (hm : ma c.dfa a L = true) : Settles M c E (.running q ⟨L, blank n, []⟩) := by
  refine ⟨0, ?_⟩
  obtain ⟨g, hgm, rfl, rfl⟩ := inG_spec hg
  show stopE c E g.1 ⟨L, blank n, []⟩ = true
  simp only [stopE, glideB, Bool.or_eq_true, Bool.and_eq_true, decide_true, true_and,
    List.any_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨g, hgm, rfl, hm⟩

/-- Over blanks the walk meets the glider, or halts or escapes: by induction
    on the level, and along a level on `scale * weight + φ`, the weight past
    the node's prefix. -/
theorem walk_blank (h : checkL M c E = true) : ∀ (l μ : Nat) (q : Fin m) (a : AW n) (L : List (Fin n))
    (l0 φ : Nat), nodeAt c q a = some (l0, φ) → l0 ≤ l →
    c.scale * muW c.dfa c.wt (L.drop a.1.length) + φ ≤ μ → ma c.dfa a L = true →
    Settles M c E (.running q ⟨L, blank n, []⟩) := by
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
  refine settles_of_landsC (cellAt h e.1 (blank n) L []) fun r L' _ hpb => ?_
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

/-- A head that has just stepped right onto the first cell of `R` halts,
    escapes or meets the glider: by induction on `R`. -/
theorem arrive (h : checkL M c E = true) : ∀ (R : List (Fin n)) (q : Fin m) (L : List (Fin n)),
    entR M q = true → Settles M c E (.running q (Tape.atR L R))
  | [], q, L, hq => by
    have hs := List.all_eq_true.mp (checkL_spec h).start q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true] at hs
    have key : ∀ a : AW n, ma c.dfa a L = true → (inG c q a = true ∨ (nodeAt c q a).isSome = true) →
        Settles M c E (.running q (Tape.atR L [])) := by
      intro a hm hs
      rcases hs with hg | hn
      · exact glide_settles hg hm
      · cases hna : nodeAt c q a with
        | none => rw [hna] at hn; exact absurd hn (by simp)
        | some e =>
          exact walk_blank h e.1 _ q a L e.1 e.2 hna (Nat.le_refl _) (Nat.le_refl _) hm
    exact key _ (ma_nil_cls L) (hs _ (List.mem_range.mpr (DFA.cls_lt L)))
  | x :: R, q, L, _ =>
    settles_of_landsC (cellAt h q x L R) fun r L' hr _ => arrive h R r L' hr

/-- Every run halts, escapes or meets the glider. -/
theorem settles (h : checkL M c E = true) : ∀ s : Config m n, Settles M c E s
  | .halted _ => ⟨0, rfl⟩
  | .running q ⟨L, x, R⟩ =>
    settles_of_landsC (cellAt h q x L R) fun r L' hr _ => arrive h R r L' hr

/-! ## Nothing at a listed key halts -/

/-- From the start of a visit on a word whose full key is listed the machine
    never halts: the visit reaches an escape or another such start after at
    least one step, since the table's outcomes for the key, which are none,
    cover its halting or coming back. By induction on the time. -/
theorem empty_runs (h : checkL M c E = true) : ∀ (T : Nat) (q : Fin m) (t : Tape n),
    emptyB c E q t = true → (run M T (.running q t)).isHalted = false := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
  intro q t he
  obtain ⟨L', x, R'⟩ := t
  have hs := checkL_spec h
  obtain ⟨e, hmem, rfl, hA⟩ := inE_spec he
  have hk := List.all_eq_true.mp hs.empty e hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hk
  obtain ⟨⟨hhas, hnb⟩, hnil⟩ := hk
  have hm : ma c.dfa e.2 (x :: L') = true := by rw [hA]; exact ma_full c.K _
  have hL : 0 < ext (x :: L') := pos_of_not_isBlankA hm hnb
  have hc := coverC (I := fun _ => True) h hL
    ((cellAt h e.1 x L' R').mono id fun r L'' hb => ⟨hb, trivial⟩)
  change LandsC M c E (.running e.1 ⟨L', x, R'⟩) R' _ _ at hc
  cases hT : (run M T (.running e.1 ⟨L', x, R'⟩)).isHalted with
  | false => rfl
  | true =>
    exfalso
    rcases hc with ⟨q', t', j, hj, hesc⟩ | ⟨-, hcov⟩ | ⟨r, L'', j, -, -, hcov, -⟩
    · by_cases hjT : T ≤ j + 1
      · have := isHalted_run_mono M hjT hT
        rw [hj] at this
        exact Bool.false_ne_true this
      · obtain ⟨i, rfl⟩ : ∃ i, T = j + 1 + i := ⟨T - (j + 1), by omega⟩
        rw [run_add, hj] at hT
        simp only [escE, Bool.or_eq_true] at hesc
        rcases hesc with hesc | hesc
        · exact Walk.esc_not_halts hs.esc q' t' hesc ⟨i, hT⟩
        · rw [ih i (by omega) q' t' hesc] at hT
          exact Bool.false_ne_true hT
    · obtain ⟨d, hd⟩ := hcov e.2 hhas hm
      rw [hnil] at hd
      exact absurd hd List.not_mem_nil
    · obtain ⟨A', g, d, hd, -⟩ := hcov e.2 hhas hm
      rw [hnil] at hd
      exact absurd hd List.not_mem_nil

/-- Nothing at an escape here halts. -/
theorem esc_not_halts (h : checkL M c E = true) (q : Fin m) (t : Tape n)
    (he : escE c E q t = true) : ¬ HaltsFrom M q t := by
  simp only [escE, Bool.or_eq_true] at he
  rcases he with he | he
  · exact Walk.esc_not_halts (checkL_spec h).esc q t he
  · rintro ⟨k, hk⟩
    rw [empty_runs h k q t he] at hk
    exact Bool.false_ne_true hk

/-! ## Nothing in the glider halts -/

theorem glider_runs (h : checkL M c E = true) : ∀ (T : Nat) (q : Fin m) (L : List (Fin n)),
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
      rcases cellAt h g.1 (blank n) L [] with ⟨q', t', j, hj, he⟩ | ⟨-, hph⟩ |
          ⟨r, L', j, hj, -, hpb⟩
      · by_cases hjT : T ≤ j + 1
        · have := isHalted_run_mono M hjT hT
          rw [hj] at this
          exact Bool.false_ne_true this
        · obtain ⟨i, rfl⟩ : ∃ i, T = j + 1 + i := ⟨T - (j + 1), by omega⟩
          rw [run_add, hj] at hT
          exact esc_not_halts h q' t' he ⟨i, hT⟩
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

theorem stop_not_halts (h : checkL M c E = true) (q : Fin m) (t : Tape n)
    (hs : stopE c E q t = true) : ¬ HaltsFrom M q t := by
  simp only [stopE, Bool.or_eq_true] at hs
  rcases hs with he | hg
  · exact esc_not_halts h q t he
  · obtain ⟨L, x, R⟩ := t
    simp only [glideB, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨rfl, rfl⟩, hg⟩ := hg
    rintro ⟨k, hk⟩
    rw [glider_runs h k q L hg] at hk
    exact Bool.false_ne_true hk

/-! ## The decider -/

variable (M c E)

/-- With the checks passed, simulate until the machine halts, escapes, starts
    a visit on a word whose full key is listed, or meets the glider. -/
def decideL (h : checkL M c E = true) : Fin m → Tape n → Bool :=
  decideByStop M (stopE c E) (settles h)

variable {M c E}

theorem decidedL (h : checkL M c E = true) : MachineDecidedBy M (decideL M c E h) :=
  machineDecidedBy_of_stop (stop_not_halts h) (settles h)

variable (M c E)

/-- The checks, on the machine or on its mirror image. -/
def check : Bool := if c.mirror then checkL M.reflect c E else checkL M c E

/-- The decider of a certificate that passes its checks. -/
def decide (h : check M c E = true) : Fin m → Tape n → Bool :=
  if hm : c.mirror = true then
    fun q t => decideL M.reflect c E (by rw [check, if_pos hm] at h; exact h) q t.reflect
  else decideL M c E (by rw [check, if_neg hm] at h; exact h)

variable {M c E}

/-- A machine with an extent certificate and a list of keys without outcomes
    that pass the checks is decided. -/
theorem decided (h : check M c E = true) : MachineDecidedBy M (decide M c E h) := by
  intro q t
  unfold decide
  by_cases hm : c.mirror = true
  · rw [dif_pos hm]
    exact (decidedL _ q t.reflect).trans (haltsFrom_reflect M q t)
  · rw [dif_neg hm]
    exact decidedL _ q t

end ExtentEsc

end Utmost