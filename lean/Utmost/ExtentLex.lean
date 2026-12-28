import Utmost.Extent

/-!
# The extent family with a second stratification

`decidability/targets/4x2-rounds.md`; certificates come from
`decidability/docket4x2/lexcert.py`. This is `Utmost/Extent.lean` with one
change, in how visits on tails are shown to end (V'), and with everything
else (the table, the blank word's visits, the simulated short words, the
walk) read from an extent certificate and checked as there.

Extent ends a visit on a tail by induction on its stratum, then the weight
of its word (`muW`, with `wv`), then `ext * B + pot`. A sub-visit in the same
stratum has to be on a lighter word, or on one no heavier with a smaller
`ext * B + pot`; a sub-visit after the word below has grown past every bound
(`g = cap`) on a word no heavier has only the first way, so it has to go to
a lower stratum. In a rounds bouncer or a nested counter it cannot: the
visit on `1 X` visits `X`, which grows by a count, and then visits what that
left, and the chain of sub-visits comes back to the same key a few cells
further down. The weight (the 0s, say) does not fall on that edge, but it
never rises along the cycle and falls on another edge of it.

So here the measure is lexicographic in four parts: the stratum (`rkAt`),
the weight of the word, a second stratum (`rk2At`, from the certificate's
`rk2`), and `ext * B + pot`. A sub-visit (`edgeOK2`) goes to a lower
stratum; or to the same or a lower one on a word at least one lighter; or
to the same or a lower one on a word no heavier and to a lower second
stratum; or to the same or a lower one on a word no heavier, in the same or
a lower second stratum, with the smaller `ext * B + pot` that Extent's
`muOK` asks for. The certificate generator ranks the second strata by the
components of the graph of the edges that keep the weight, so an edge of
unbounded growth on such a word goes down a second stratum, and the edges
where the weight falls are free. With every `rk2` zero this is Extent's
check with `wv`.

`checkL2` is `Extent.checkL` with `vOK` replaced by `vOK2`. The proofs of the
visits (`visit_in2` and the inductions above it) follow Extent's, and the
walk part is Extent's, read through `visit2`. `decided` is the theorem: a
machine whose certificate passes `check` is decided by `decide`, which
simulates until the run halts, escapes or meets the glider. The decider's
proof term rests on `propext` and `Quot.sound`.
-/

namespace Utmost

namespace ExtentLex

open Walk (cell pre ez BT code entR entL cell_nil cell_cons_zero cell_cons_succ cell_tail
  headD_eq_cell ez_iff ez_trans ez_head ez_tail ez_cons ez_refl pre_ez ez_nil pre_take pre_cons
  entR_of entL_of step_left step_right step_halt)

variable {m n : Nat} [NeZero n]

section Checks

open Extent

variable (M : TM m n) (c : Extent.Cert m n) (s : BT (Fin m × AW n × Nat))

/-- The second stratum of a full key; `0` for a key left out. -/
def rk2At (q : Fin m) (a : AW n) : Nat :=
  match s.find? (acode c.dfa.nc q a) with
  | some e => cond (decide (e.1 = q) && decide (e.2.1 = a)) e.2.2 0
  | none => 0

/-- A sub-visit from `q2` after growth `g`, on a word with full key `f` and a
    weight at most `dl` more than the visit's, comes before a visit of
    stratum `k`, second stratum `k2` and potential `v` on a word of extent at
    least `l`: in a lower stratum; or in the same or a lower one on a lighter
    word; or on a word no heavier in a lower second stratum, or in the same or
    a lower one with a smaller `ext * B + pot`. -/
def edgeOK2 (k v l k2 : Nat) (q2 : Fin m) (g : Nat) (dl : Option Int) (f : AW n) : Bool :=
  isSimA c f || decide (rkAt c q2 f < k) || (decide (rkAt c q2 f ≤ k) &&
    (WalkW.wle dl (some (-1)) || (WalkW.wle dl (some 0) &&
      (decide (rk2At c s q2 f < k2) || (decide (rk2At c s q2 f ≤ k2) && muOK c v l q2 g f)))))

/-- Extent's `trefs` with `edgeOK2`: the cell process read through the table
    makes sub-visits on tails, each before the visit of stratum `k`, second
    stratum `k2` and potential `v` on a word of extent at least `l`, whose
    key's prefix weighs `mf`. -/
def trefs2 (k v l k2 : Nat) (mf : Int) : Nat → Fin m → Fin n → AW n → Nat → Option Int → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, q, x, a, g, z =>
    match M.trans q x with
    | .step w .L q2 => has c q2 a && inR c (clsA c.dfa a) &&
        refine c.dfa c.K (edgeOK2 c s k v l k2 q2 g (wdl c a mf z)) a &&
        (get c q2 a).toList.all fun od =>
          match od.1 with
          | none => true
          | some (r, a', g') => trefs2 k v l k2 mf f r w a' (gadd c.cap g g') (WalkW.wadd z od.2)
    | _ => true

/-- The visit from `q` on a tail with full key `f` ends: the cell processes of
    its first cell make sub-visits on tails that come before it only. -/
def keyT2 (q : Fin m) (f : AW n) : Bool :=
  (headsA c.dfa f).all fun xa => trefs2 M c s (rkAt c q f) (potAt c q f) (lo f) (rk2At c s q f)
    (muFrom c.dfa c.wt f.1 f.2) c.fuel q xa.1 xa.2 0 (some (hw c.wt f xa.1 xa.2))

/-- The full key of a word of extent at most `sim` is simulated (`simAt`);
    every other full key of a tail meets `keyT2`. -/
def keyV2 (q : Fin m) (f : AW n) : Bool := cond (isSimA c f) (simAt M c q f.1) (keyT2 M c s q f)

/-- Every full key of a nonblank tail, in every state a move to the left
    enters. -/
def vOK2 : Bool := (List.finRange m).all fun q => !entL M q ||
  (List.range c.dfa.nc).all fun l => decide (l = 0) || !inR c l || allRef c.dfa (keyV2 M c s q) c.K [] l

/-- `Extent.checkL` with `vOK2` in place of `vOK`. -/
def checkL2 : Bool :=
  Walk.escOK M c.toWalk && procOK M c && blankOK M c && tableOK M c && vOK2 M c s &&
    gliderOK M c && nodesOK M c && startOK M c && rOK c && closedOK c

/-- What `checkL2` checks, one by one. -/
structure Spec2 : Prop where
  esc : Walk.escOK M c.toWalk = true
  proc : procOK M c = true
  blank : blankOK M c = true
  table : tableOK M c = true
  v : vOK2 M c s = true
  glider : gliderOK M c = true
  nodes : nodesOK M c = true
  start : startOK M c = true
  r : rOK c = true
  closed : closedOK c = true

variable {M c s}

theorem checkL2_spec (h : checkL2 M c s = true) : Spec2 M c s := by
  simp only [checkL2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ## Visits -/

/-- Visits on the blank word end as the table says: by the kernel's
    simulation. -/
theorem blank_visit2 (h : checkL2 M c s = true) {q : Fin m} (hq : entL M q = true)
    {L : List (Fin n)} (hL : ext L = 0) : VisitAt M c q L := by
  intro R
  have hb := List.all_eq_true.mp (checkL2_spec h).blank q (List.mem_finRange q)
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
  | esc => exact Or.inl hspec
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

/-- A visit on a tail whose full key is simulated ends as the table says. -/
theorem sim_case2 (h : checkL2 M c s = true) {q : Fin m} (hq : entL M q = true) {L : List (Fin n)}
    (hL : 0 < ext L) (hR : inR c (c.dfa.cls L) = true)
    (hs : isSimA c (full c.dfa c.K L) = true) : VisitAt M c q L := by
  have hv := List.all_eq_true.mp (checkL2_spec h).v q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at hv
  have hc0 : c.dfa.cls L ≠ 0 := DFA.cls_pos.2 hL
  have hv2 := List.all_eq_true.mp hv (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt L))
  simp only [hc0, hR, decide_false, Bool.not_true, Bool.false_or] at hv2
  have hk : keyV2 M c s q (full c.dfa c.K L) = true :=
    allRef_spec c.K [] L (c.dfa.cls L) (by simp) (by simp [pre]) (by simp) hc0 hv2
  have hf := ma_full (D := c.dfa) c.K L
  unfold keyV2 at hk
  rw [hs] at hk
  generalize full c.dfa c.K L = F at hf hs hk
  obtain ⟨p, e⟩ := F
  simp only [isSimA, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨he, -⟩ := hs
  subst he
  exact word_visit hf hk

theorem trefs2_step {k v l k2 : Nat} {mf : Int} {f : Nat} {q : Fin m} {x : Fin n} {a : AW n}
    {g : Nat} {z : Option Int} {w : Fin n} {q2 : Fin m} (hT : M.trans q x = .step w .L q2)
    (h : trefs2 M c s k v l k2 mf (f + 1) q x a g z = true) :
    has c q2 a = true ∧ inR c (clsA c.dfa a) = true ∧
      refine c.dfa c.K (edgeOK2 c s k v l k2 q2 g (wdl c a mf z)) a = true ∧
      ∀ r a' g' d, (some (r, a', g'), d) ∈ (get c q2 a).toList →
        trefs2 M c s k v l k2 mf f r w a' (gadd c.cap g g') (WalkW.wadd z d) = true := by
  simp only [trefs2, hT, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun r a' g' d hm => h.2 _ hm⟩

/-- Extent's `muOK` at the full key of `Lb`: a smaller `ext * B + pot`. -/
theorem mu_of_muOK {v l g : Nat} {q2 : Fin m} {L Lb : List (Fin n)}
    (hl : l ≤ ext L) (hL : 0 < ext L) (hg : GB c.cap g (ext Lb) (ext L.tail))
    (he : muOK c v l q2 g (full c.dfa c.K Lb) = true) : mu c q2 Lb < ext L * c.B + v := by
  simp only [muOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
  unfold mu
  rcases he with ⟨hg1, h2⟩ | ⟨hx, h2⟩
  · have h3 := hg hg1
    have h4 : ext Lb * c.B ≤ (ext L.tail + g) * c.B := Nat.mul_le_mul_right _ h3
    rw [Nat.add_mul] at h4
    have h5 : ext L * c.B = ext L.tail * c.B + c.B := by
      rw [ext_tail_pos hL, Nat.add_mul, Nat.one_mul]
    omega
  · have hf := ma_full (D := c.dfa) c.K Lb
    generalize full c.dfa c.K Lb = f at hf hx h2 ⊢
    obtain ⟨p, e⟩ := f
    simp only at hx h2
    subst hx
    rw [ext_of_ma_zero hf]
    have h4 : l * c.B ≤ ext L * c.B := Nat.mul_le_mul_right _ hl
    omega

/-- A sub-visit that the check lets through is in a lower stratum; or in the
    same or a lower one, on a lighter word; or on a word no heavier, in a
    lower second stratum, or in the same or a lower one with a smaller
    measure. -/
theorem edge_cases2 {k v l k2 g : Nat} {q2 : Fin m} {L Lb : List (Fin n)} {a : AW n}
    {dl : Option Int} (hl : l ≤ ext L) (hL : 0 < ext L) (hb : isSimA c (full c.dfa c.K Lb) = false)
    (hm : ma c.dfa a Lb = true) (hg : GB c.cap g (ext Lb) (ext L.tail))
    (hd : WalkW.Ok (muW c.dfa c.wt Lb) (muW c.dfa c.wt L) dl)
    (hr : refine c.dfa c.K (edgeOK2 c s k v l k2 q2 g dl) a = true) :
    rkAt c q2 (full c.dfa c.K Lb) < k ∨
      (rkAt c q2 (full c.dfa c.K Lb) ≤ k ∧ muW c.dfa c.wt Lb < muW c.dfa c.wt L) ∨
      (rkAt c q2 (full c.dfa c.K Lb) ≤ k ∧ muW c.dfa c.wt Lb ≤ muW c.dfa c.wt L ∧
        rk2At c s q2 (full c.dfa c.K Lb) < k2) ∨
      (rkAt c q2 (full c.dfa c.K Lb) ≤ k ∧ muW c.dfa c.wt Lb ≤ muW c.dfa c.wt L ∧
        rk2At c s q2 (full c.dfa c.K Lb) ≤ k2 ∧ mu c q2 Lb < ext L * c.B + v) := by
  have he := refine_spec hm hr
  simp only [edgeOK2, hb, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at he
  rcases he with hlt | ⟨hle, hw | ⟨hw, hk2 | ⟨hk2, he⟩⟩⟩
  · exact Or.inl hlt
  · have h1 := WalkW.Ok.mono hd hw
    simp only [WalkW.Ok] at h1
    exact Or.inr (Or.inl ⟨hle, by omega⟩)
  · have h1 := WalkW.Ok.mono hd hw
    simp only [WalkW.Ok] at h1
    exact Or.inr (Or.inr (Or.inl ⟨hle, by omega, hk2⟩))
  · have h1 := WalkW.Ok.mono hd hw
    simp only [WalkW.Ok] at h1
    exact Or.inr (Or.inr (Or.inr ⟨hle, by omega, hk2, mu_of_muOK hl hL hg he⟩))

/-- The visit on a tail from a key the table has comes back with a tail. -/
theorem back_inR2 (h : checkL2 M c s = true) {q : Fin m} {a A' : AW n} {g : Nat} {r : Fin m}
    {d : Option Int} (ha : has c q a = true) (hR : inR c (clsA c.dfa a) = true)
    (ho : (some (r, A', g), d) ∈ (get c q a).toList) : inR c (clsA c.dfa A') = true := by
  obtain ⟨e, he, rfl, rfl, hg⟩ := has_spec c ha
  have hc := List.all_eq_true.mp (checkL2_spec h).closed e he
  simp only [hR, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  rw [hg] at ho
  exact hc _ ho

/-- How the visit from `q` on a nonblank word `L` ends, from the cell process
    of its first cell over `a0`, given that the table covers it at `L`. -/
theorem cover2 (h : checkL2 M c s = true) {q : Fin m} {L : List (Fin n)} (hL : 0 < ext L)
    {R : List (Fin n)} {I : List (Fin n) → Prop}
    (hc : LandsC M c (.running q ⟨L.tail, cell L 0, R⟩) R (PH M c c.fuel q (cell L 0) L.tail)
      (fun r L' => PB M c c.fuel q (cell L 0) L.tail r L' ∧ I L'.tail)) :
    Lands M c (.running q (Tape.atL L R)) R (CovH c q L) (fun r L' => CovB c q L r L' ∧ I L'.tail) := by
  have hs := checkL2_spec h
  have htape : Tape.atL L R = ⟨L.tail, cell L 0, R⟩ := by
    simp only [Tape.atL, headD_eq_cell]
  rw [htape]
  refine (LandsC.mono hc (fun hph A hA hm => ?_) (fun r L' hpb => ⟨fun A hA hm => ?_, hpb.2⟩)).lands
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

/-- Every visit on a tail of stratum at most `ρ`, weight at most `ω` and second
    stratum at most `σ` ends as the table says, given that those of lower
    strata, lighter words, or the weight `ω` and a lower second stratum do:
    by induction on `ext * B + pot`. -/
theorem visit_in2 (h : checkL2 M c s = true) (ρ ω σ : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c q L)
    (ihw : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → muW c.dfa c.wt L < ω → VisitAt M c q L)
    (ihs : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → muW c.dfa c.wt L ≤ ω →
      rk2At c s q (full c.dfa c.K L) < σ → VisitAt M c q L) :
    ∀ N q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → muW c.dfa c.wt L ≤ ω →
      rk2At c s q (full c.dfa c.K L) ≤ σ → mu c q L < N → VisitAt M c q L
  | 0, _, _, _, _, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, q, L, hq, hR, hρ, hω, hσ, hN => by
    by_cases hL0 : ext L = 0
    · exact blank_visit2 h hq hL0
    have hL : 0 < ext L := by omega
    have hs := checkL2_spec h
    have hv := List.all_eq_true.mp hs.v q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or] at hv
    have hc0 : c.dfa.cls L ≠ 0 := DFA.cls_pos.2 hL
    have hv2 := List.all_eq_true.mp hv (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt L))
    simp only [hc0, hR, decide_false, Bool.not_true, Bool.false_or] at hv2
    have hkv : keyV2 M c s q (full c.dfa c.K L) = true :=
      allRef_spec c.K [] L (c.dfa.cls L) (by simp) (by simp [pre]) (by simp) hc0 hv2
    by_cases hsim : isSimA c (full c.dfa c.K L) = true
    · exact sim_case2 h hq hL hR hsim
    have hk : keyT2 M c s q (full c.dfa c.K L) = true := by
      unfold keyV2 at hkv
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
    have hc := cell_gen (ext L.tail) (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length))
      (trefs2 M c s (rkAt c q (full c.dfa c.K L)) (potAt c q (full c.dfa c.K L)) (lo (full c.dfa c.K L))
        (rk2At c s q (full c.dfa c.K L))
        (muFrom c.dfa c.wt (full c.dfa c.K L).1 (full c.dfa c.K L).2))
      (fun _ => True)
      (fun _ _ _ _ _ => rfl)
      (fun f q x a g z w q2 hT h => let t := trefs2_step hT h; ⟨t.1, t.2.2.2⟩)
      (fun f q' x a g z w q2 Lb hT ht hm hg hz _ R' => by
        refine Lands.mono ?_ fun r L' h => ⟨h, trivial⟩
        by_cases hLb : ext Lb = 0
        · exact blank_visit2 h (entL_of hT) hLb R'
        have hRb := inR_cls hm (trefs2_step hT ht).2.1
        by_cases hsb : isSimA c (full c.dfa c.K Lb) = true
        · exact sim_case2 h (entL_of hT) (by omega) hRb hsb R'
        have hd := wdl_spec hm hz hmL
        rcases edge_cases2 (lo_le (ma_full (D := c.dfa) c.K L)) hL (Bool.eq_false_iff.mpr hsb) hm hg hd
            (trefs2_step hT ht).2.2.1 with hlt | ⟨hle, hwm⟩ | ⟨hle, hwm, hk2⟩ | ⟨hle, hwm, hk2, hmu⟩
        · exact ih q2 Lb (entL_of hT) hRb (by omega) R'
        · exact ihw q2 Lb (entL_of hT) hRb (by omega) (by omega) R'
        · by_cases hwo : muW c.dfa c.wt Lb < ω
          · exact ihw q2 Lb (entL_of hT) hRb (by omega) hwo R'
          · exact ihs q2 Lb (entL_of hT) hRb (by omega) (by omega) (by omega) R'
        · by_cases hwo : muW c.dfa c.wt Lb < ω
          · exact ihw q2 Lb (entL_of hT) hRb (by omega) hwo R'
          · refine visit_in2 h ρ ω σ ih ihw ihs N q2 Lb (entL_of hT) hRb (by omega) (by omega)
              (by omega) ?_ R'
            unfold mu at hN
            omega)
      c.fuel q (cell L 0) L.tail R trivial
      ⟨a0, 0, some (hw c.wt (full c.dfa c.K L) (cell L 0) a0), hm0, GB.zero, hz0, ht⟩
    exact (cover2 (I := fun _ => True) h hL hc).mono fun r L' h => h.1

/-- By induction on the second stratum. -/
theorem visitS2 (h : checkL2 M c s = true) (ρ ω : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c q L)
    (ihw : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → muW c.dfa c.wt L < ω → VisitAt M c q L) :
    ∀ σ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → muW c.dfa c.wt L ≤ ω →
      rk2At c s q (full c.dfa c.K L) < σ → VisitAt M c q L
  | 0, _, _, _, _, _, _, hσ => absurd hσ (Nat.not_lt_zero _)
  | σ + 1, q, L, hq, hR, hρ, hω, hσ =>
    visit_in2 h ρ ω σ ih ihw (visitS2 h ρ ω ih ihw σ) _ q L hq hR hρ hω (by omega)
      (Nat.lt_succ_self _)

/-- By induction on the weight. -/
theorem visitW2 (h : checkL2 M c s = true) (ρ : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c q L) :
    ∀ ω q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → muW c.dfa c.wt L < ω → VisitAt M c q L
  | 0, _, _, _, _, _, hω => absurd hω (Nat.not_lt_zero _)
  | ω + 1, q, L, hq, hR, hρ, hω =>
    visitS2 h ρ ω ih (visitW2 h ρ ih ω) _ q L hq hR hρ (by omega) (Nat.lt_succ_self _)

/-- Every visit on a tail ends as the table says: by induction on the stratum. -/
theorem visitR2 (h : checkL2 M c s = true) : ∀ ρ q L, entL M q = true →
    inR c (c.dfa.cls L) = true → rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c q L
  | 0, _, _, _, _, hρ => absurd hρ (Nat.not_lt_zero _)
  | ρ + 1, q, L, hq, hR, hρ =>
    visitW2 h ρ (visitR2 h ρ) _ q L hq hR (by omega) (Nat.lt_succ_self _)

/-- A sub-visit, through a key the table has, on a word with at most `j` cells
    before its tail leaves a word with at most `j`, given that the visits on
    words with fewer than `j` cells before their tail do. -/
theorem sub_vlen2 (h : checkL2 M c s = true) {j : Nat}
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = false → vlen c L ≤ j → VisitV M c q L)
    {q2 : Fin m} {a : AW n} {Lb : List (Fin n)} (hq : entL M q2 = true) (ha : has c q2 a = true)
    (hm : ma c.dfa a Lb = true) (hj : vlen c Lb ≤ j) (R : List (Fin n)) :
    Lands M c (.running q2 (Tape.atL Lb R)) R (CovH c q2 Lb)
      (fun r L' => CovB c q2 Lb r L' ∧ vlen c L' ≤ vlen c Lb) := by
  cases hR : inR c (c.dfa.cls Lb)
  · exact ih q2 Lb hq hR hj R
  · refine (visitR2 h _ q2 Lb hq hR (Nat.lt_succ_self _) R).mono fun r L' hb => ⟨hb, ?_⟩
    obtain ⟨A', g, d, ho, hA', -, -⟩ := hb a ha hm
    rw [cls_ma hm] at hR
    rw [vlen_of_inR (inR_cls hA' (back_inR2 h ha hR ho))]
    exact Nat.zero_le _

/-- Every visit on a word that is not a tail ends as the table says: by
    induction on the cells before its tail, which no visit adds to. -/
theorem visitV2 (h : checkL2 M c s = true) : ∀ j q L, entL M q = true →
    inR c (c.dfa.cls L) = false → vlen c L ≤ j → VisitV M c q L
  | j, q, L, hq, hR, hj => by
    have hv := vlen_of_not_inR hR
    have hL : 0 < ext L := by
      have : c.dfa.cls L ≠ 0 := fun h0 => by rw [h0, inR_zero] at hR; exact absurd hR (by decide)
      exact DFA.cls_pos.1 this
    have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (checkL2_spec h).proc q
      (List.mem_finRange q)) (cell L 0) (List.mem_finRange _)) (c.dfa.cls L.tail)
      (List.mem_range.mpr (DFA.cls_lt _))
    intro R
    have hc := cell_gen (ext L.tail) 0 (fun f q x a _ _ => refs M c f q x a)
      (fun Lb => vlen c Lb ≤ vlen c L.tail)
      (fun _ _ _ _ _ => rfl)
      (fun f q x a g z w q2 hT h => refs_step hT h)
      (fun f q' x a g z w q2 Lb hT hr hm _ _ hI R' => by
        cases j with
        | zero => exfalso; omega
        | succ j =>
          refine (sub_vlen2 h (visitV2 h j) (entL_of hT) (refs_step hT hr).1 hm (by omega) R').mono
            fun r L' hb => ⟨hb.1, Nat.le_trans hb.2 hI⟩)
      c.fuel q (cell L 0) L.tail R (Nat.le_refl _)
      ⟨([], c.dfa.cls L.tail), 0, none, ma_nil_cls _, GB.zero, trivial, hp⟩
    refine (cover2 (I := fun Lb => vlen c Lb ≤ vlen c L.tail) h hL hc).mono fun r L' hb => ⟨hb.1, ?_⟩
    have := vlen_le_tail (c := c) L'
    omega

theorem visit2 (h : checkL2 M c s = true) {q : Fin m} (hq : entL M q = true) (L : List (Fin n)) :
    VisitAt M c q L := by
  cases hR : inR c (c.dfa.cls L)
  · intro R
    exact (visitV2 h _ q L hq hR (Nat.le_refl _) R).mono fun r L' h => h.1
  · exact visitR2 h _ q L hq hR (Nat.lt_succ_self _)

/-- A run onto any cell, with any word on its left, ends as the cell process
    says. -/
theorem cellAt2 (h : checkL2 M c s = true) (q : Fin m) (x : Fin n) (L R : List (Fin n)) :
    LandsC M c (.running q ⟨L, x, R⟩) R (PH M c c.fuel q x L) (PB M c c.fuel q x L) := by
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (checkL2_spec h).proc q
    (List.mem_finRange q)) x (List.mem_finRange x)) (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt _))
  refine LandsC.mono (cell_gen (ext L) 0 (fun f q x a _ _ => refs M c f q x a) (fun _ => True)
    (fun _ _ _ _ _ => rfl)
    (fun f q x a g z w q2 hT h => refs_step hT h)
    (fun f q x a g z w q2 Lb hT _ _ _ _ _ R' => (visit2 h (entL_of hT) Lb R').mono fun r L' h => ⟨h, trivial⟩)
    c.fuel q x L R trivial ⟨([], c.dfa.cls L), 0, none, ma_nil_cls _, GB.zero, trivial, hp⟩) id
    fun r L' h => h.1

/-! ## The walk -/

/-- Over blanks the walk meets the glider, or halts or escapes: by induction
    on the level, and along a level on `scale * weight + φ`, the weight past
    the node's prefix. -/
theorem walk_blank2 (h : checkL2 M c s = true) : ∀ (l μ : Nat) (q : Fin m) (a : AW n)
    (L : List (Fin n)) (l0 φ : Nat), nodeAt c q a = some (l0, φ) → l0 ≤ l →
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
  have hn := List.all_eq_true.mp (checkL2_spec h).nodes e he
  simp only [Bool.and_eq_true, List.all_eq_true] at hn
  refine settles_of_landsC (cellAt2 h e.1 (blank n) L []) fun r L' _ hpb => ?_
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
theorem arrive2 (h : checkL2 M c s = true) : ∀ (R : List (Fin n)) (q : Fin m) (L : List (Fin n)),
    entR M q = true → Settles M c (.running q (Tape.atR L R))
  | [], q, L, hq => by
    have hs := List.all_eq_true.mp (checkL2_spec h).start q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true] at hs
    have key : ∀ a : AW n, ma c.dfa a L = true → (inG c q a = true ∨ (nodeAt c q a).isSome = true) →
        Settles M c (.running q (Tape.atR L [])) := by
      intro a hm hs
      rcases hs with hg | hn
      · exact glide_settles hg hm
      · cases hna : nodeAt c q a with
        | none => rw [hna] at hn; exact absurd hn (by simp)
        | some e =>
          exact walk_blank2 h e.1 _ q a L e.1 e.2 hna (Nat.le_refl _) (Nat.le_refl _) hm
    exact key _ (ma_nil_cls L) (hs _ (List.mem_range.mpr (DFA.cls_lt L)))
  | x :: R, q, L, _ =>
    settles_of_landsC (cellAt2 h q x L R) fun r L' hr _ => arrive2 h R r L' hr

/-- Every run halts, escapes or meets the glider. -/
theorem settles2 (h : checkL2 M c s = true) : ∀ t : Config m n, Settles M c t
  | .halted _ => ⟨0, rfl⟩
  | .running q ⟨L, x, R⟩ =>
    settles_of_landsC (cellAt2 h q x L R) fun r L' hr _ => arrive2 h R r L' hr

/-! ## Nothing in the glider halts -/

theorem glider_runs2 (h : checkL2 M c s = true) : ∀ (T : Nat) (q : Fin m) (L : List (Fin n)),
    (c.glider.toList.any fun g => decide (g.1 = q) && ma c.dfa g.2 L) = true →
    (run M T (.running q ⟨L, blank n, []⟩)).isHalted = false := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro q L hg
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨g, hgm, rfl, hm⟩ := hg
    have hs := checkL2_spec h
    have hgl := List.all_eq_true.mp hs.glider g hgm
    simp only [Bool.and_eq_true, List.all_eq_true] at hgl
    cases hT : (run M T (.running g.1 ⟨L, blank n, []⟩)).isHalted with
    | false => rfl
    | true =>
      exfalso
      rcases cellAt2 h g.1 (blank n) L [] with ⟨q', t', ⟨j, hj⟩, he⟩ | ⟨-, hph⟩ |
          ⟨r, L', j, hj, -, hpb⟩
      · by_cases hjT : T ≤ j
        · have := isHalted_run_mono M hjT hT
          rw [hj] at this
          exact Bool.false_ne_true this
        · obtain ⟨i, rfl⟩ : ∃ i, T = j + i := ⟨T - j, by omega⟩
          rw [run_add, hj] at hT
          exact Walk.esc_not_halts hs.esc q' t' he ⟨i, hT⟩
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

theorem stop_not_halts2 (h : checkL2 M c s = true) (q : Fin m) (t : Tape n)
    (hs : stopB c q t = true) : ¬ HaltsFrom M q t := by
  simp only [stopB, Bool.or_eq_true] at hs
  rcases hs with he | hg
  · exact Walk.esc_not_halts (checkL2_spec h).esc q t he
  · obtain ⟨L, x, R⟩ := t
    simp only [glideB, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨rfl, rfl⟩, hg⟩ := hg
    rintro ⟨k, hk⟩
    rw [glider_runs2 h k q L hg] at hk
    exact Bool.false_ne_true hk

variable (M c s)

/-- With the checks passed, simulate until the machine halts, escapes or
    meets the glider. -/
def decideL2 (h : checkL2 M c s = true) : Fin m → Tape n → Bool :=
  decideByStop M (stopB c) (settles2 h)

variable {M c s}

theorem decidedL2 (h : checkL2 M c s = true) : MachineDecidedBy M (decideL2 M c s h) :=
  machineDecidedBy_of_stop (stop_not_halts2 h) (settles2 h)

end Checks

/-! ## The decider -/

/-- A certificate: an extent certificate, and the second stratum of each full
    key of a tail (`0` for a key left out). -/
structure Cert (m n : Nat) where
  base : Extent.Cert m n
  rk2 : BT (Fin m × Extent.AW n × Nat)

variable (M : TM m n) (c : Cert m n)

/-- The checks, on the machine or on its mirror image. -/
def check : Bool :=
  if c.base.mirror then checkL2 M.reflect c.base c.rk2 else checkL2 M c.base c.rk2

/-- The decider of a certificate that passes its checks. -/
def decide (h : check M c = true) : Fin m → Tape n → Bool :=
  if hm : c.base.mirror = true then
    fun q t => decideL2 M.reflect c.base c.rk2 (by rw [check, if_pos hm] at h; exact h) q t.reflect
  else decideL2 M c.base c.rk2 (by rw [check, if_neg hm] at h; exact h)

variable {M c}

/-- A machine with a certificate that passes its checks is decided. -/
theorem decided (h : check M c = true) : MachineDecidedBy M (decide M c h) := by
  intro q t
  unfold decide
  by_cases hm : c.base.mirror = true
  · rw [dif_pos hm]
    exact (decidedL2 _ q t.reflect).trans (haltsFrom_reflect M q t)
  · rw [dif_neg hm]
    exact decidedL2 _ q t

end ExtentLex

end Utmost
