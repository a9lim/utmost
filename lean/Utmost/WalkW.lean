import Utmost.Walk

/-!
# The walk family with a ranking

`decidability/targets/4x2-walk-precision.md`; the prototype is
`decidability/docket4x2/walkw.py` and certificates come from
`decidability/docket4x2/walkwcert.py`. This is `Utmost.Walk` with one change:
the abstract walk over blanks may have cycles outside the glider, as long as
every round of one takes non-blank cells out of the part of the left word
below the node's prefix, of which there are finitely many.

- **Weights.** Every outcome in the table carries a bound `d` (`none`: no
  bound) on how the number of non-blank cells below the prefix (`cnt` of the
  word past the prefix) changes: the cells of the word the visit leaves past
  the outcome's prefix number at most those of the word it found past the
  key's prefix, plus `d` (`Ok`). The cell process adds the bounds of its
  sub-visits (each sub-visit's part below is the parent's, since the sub-key
  is the rest of the parent's prefix), a step right that cuts a cell off the
  prefix adds that cell (`cnt` of what lies past `K`), and reading the first
  cell of an empty prefix takes one off if it is not blank (`hw`).
- **The walk.** `nodes` carry a level and a potential. A step of the walk
  goes into the glider, to a node of lower level, or to a node of the same
  level with a bound `d` and a potential `φ'` such that `φ' + scale * d < φ`
  (`stepOK`). So `scale * cnt + φ` falls along a level, and the walk meets
  the glider, halts or escapes (`walk_blank`, by induction on the level and
  then on that measure).

Everything else is `Utmost.Walk`'s: the escapes, translated cyclers, tails,
glider and the decider come from `base`, whose `table` and `nodes` are not
read. The decider's proof term rests on `propext` and `Quot.sound`.
-/

namespace Utmost

namespace WalkW

open Walk

variable {m n : Nat} [NeZero n]

/-! ## Counting -/

/-- The non-blank cells of a word. -/
def cnt : List (Fin n) → Nat
  | [] => 0
  | x :: l => (if x = blank n then 0 else 1) + cnt l

theorem cnt_eq_cell (L : List (Fin n)) :
    cnt L = (if cell L 0 = blank n then 0 else 1) + cnt L.tail := by
  cases L with
  | nil => simp [cnt, cell_nil]
  | cons x l => simp [cnt, cell_cons_zero]

theorem cnt_nil_ez {l : List (Fin n)} (h : ez [] l = true) : cnt l = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [ez, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [cnt, h.1, if_true, Nat.zero_add]
    exact ih (by simpa [ez] using h.2)

theorem cnt_ez : ∀ (a b : List (Fin n)), ez a b = true → cnt a = cnt b
  | [], b, h => by rw [cnt_nil_ez h]; rfl
  | x :: t, b, h => by
    simp only [ez, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [cnt_eq_cell b, cnt, cnt_ez t b.tail h.2, h.1]

theorem ez_drop : ∀ (j : Nat) {a b : List (Fin n)}, ez a b = true → ez (a.drop j) (b.drop j) = true
  | 0, _, _, h => by simpa using h
  | j + 1, a, b, h => by
    have := ez_drop j (ez_tail h)
    rwa [List.drop_tail, List.drop_tail] at this

theorem cnt_ez_drop (j : Nat) {a b : List (Fin n)} (h : ez a b = true) :
    cnt (a.drop j) = cnt (b.drop j) :=
  cnt_ez _ _ (ez_drop j h)

/-- Below a known prefix, the count splits at any cut inside it. -/
theorem cnt_drop_pre : ∀ (p L : List (Fin n)) (j : Nat), pre p L = true → j ≤ p.length →
    cnt (L.drop j) = cnt (p.drop j) + cnt (L.drop p.length)
  | [], L, j, _, hj => by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp [cnt]
  | x :: p, L, j, h, hj => by
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero =>
      have ih := cnt_drop_pre p L.tail 0 h.2 (Nat.zero_le _)
      simp only [List.drop_zero] at ih ⊢
      rw [cnt_eq_cell L, ih, ← h.1, cnt, List.length_cons, ← List.drop_tail]
      omega
    | succ j =>
      have ih := cnt_drop_pre p L.tail j h.2 (by simpa using hj)
      rw [List.drop_tail] at ih
      simpa [List.length_cons, List.drop_succ_cons, ← List.drop_tail] using ih

omit [NeZero n] in
theorem drop_take_length (l : List (Fin n)) (K : Nat) : l.drop (l.take K).length = l.drop K := by
  rw [List.length_take]
  by_cases hK : K ≤ l.length
  · rw [Nat.min_eq_left hK]
  · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]

/-! ## Bounds -/

/-- Adding bounds; `none` is no bound. -/
def wadd : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

/-- `b` is at most `a` plus the bound. -/
def Ok (b a : Int) : Option Int → Prop
  | none => True
  | some d => b ≤ a + d

/-- `Ok`, computed. -/
def okB (b a : Int) : Option Int → Bool
  | none => true
  | some d => decide (b ≤ a + d)

/-- One bound is at most another. -/
def wle : Option Int → Option Int → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b)

theorem ok_of_okB {b a : Int} {d : Option Int} (h : okB b a d = true) : Ok b a d := by
  cases d with
  | none => trivial
  | some d => simpa [okB, Ok] using h

theorem Ok.trans {a b c : Int} {d1 d2 : Option Int} (h1 : Ok b a d1) (h2 : Ok c b d2) :
    Ok c a (wadd d1 d2) := by
  cases d1 <;> cases d2 <;> simp only [wadd, Ok] at h1 h2 ⊢ <;> omega

theorem Ok.mono {a b : Int} {d d' : Option Int} (h : Ok b a d) (hd : wle d d' = true) :
    Ok b a d' := by
  cases d <;> cases d' <;> simp only [wle, Ok, decide_eq_true_eq] at h hd ⊢ <;> try omega
  exact absurd hd Bool.false_ne_true

/-- A shift of the starting count moves into the bound. -/
theorem Ok.shift {a b : Int} (s : Int) {d : Option Int} (h : Ok b (a + s) d) :
    Ok b a (wadd (some s) d) := by
  cases d <;> simp only [wadd, Ok] at h ⊢; omega

/-! ## Certificates -/

/-- Outcomes with their bounds, each at its outcome's `ocode`. -/
abbrev WOuts (m n : Nat) := BT (Outcome m n × Option Int)

/-- Keys with their outcomes, at the key's `code`. -/
abbrev WTable (m n : Nat) := BT (Fin m × List (Fin n) × WOuts m n)

def wget (S : WTable m n) (q : Fin m) (p : List (Fin n)) : WOuts m n :=
  match S.find? (code q p) with
  | some e => e.2.2
  | none => .leaf

def whas (S : WTable m n) (q : Fin m) (p : List (Fin n)) : Bool :=
  match S.find? (code q p) with
  | some e => decide (e.1 = q) && decide (e.2.1 = p)
  | none => false

omit [NeZero n] in
theorem whas_spec {S : WTable m n} {q : Fin m} {p : List (Fin n)} (h : whas S q p = true) :
    ∃ e ∈ S.toList, e.1 = q ∧ e.2.1 = p := by
  unfold whas at h
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨e, BT.find?_mem _ _ _ he, h⟩
  · exact absurd h Bool.false_ne_true

/-- `o` is in `t`; unless it is a halt, with a bound at least `d`. -/
def memW (o : Outcome m n) (d : Option Int) (t : WOuts m n) : Bool :=
  match t.find? (ocode o) with
  | some e => decide (e.1 = o) && (o.isNone || wle d e.2)
  | none => false

omit [NeZero n] in
theorem memW_spec {o : Outcome m n} {d : Option Int} {t : WOuts m n} (h : memW o d t = true) :
    ∃ d', (o, d') ∈ t.toList ∧ (o.isNone = true ∨ wle d d' = true) := by
  unfold memW at h
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨e.2, by rw [← h1]; exact BT.find?_mem _ _ _ he, h2⟩
  · exact absurd h Bool.false_ne_true

/-- A walk certificate whose walk is ranked. -/
structure Cert (m n : Nat) where
  /-- Mirror, `K`, escapes, translated cyclers, tails and glider; its `table`
      and `nodes` are not read. -/
  base : Walk.Cert m n
  /-- How visits end, by key, with bounds. -/
  table : WTable m n
  /-- The walk nodes outside the glider, each with a level and a potential. -/
  nodes : BT (Fin m × List (Fin n) × Nat × Nat)
  /-- What one non-blank cell below a node's prefix weighs against its
      potential. -/
  scale : Nat

variable (M : TM m n) (c : Cert m n)

/-- What reading the first cell `x` of a word with prefix `p` does to the
    count below: it moves into the prefix if `p` is empty. -/
def hw (p : List (Fin n)) (x : Fin n) : Int :=
  match p with
  | [] => if x = blank n then 0 else -1
  | _ :: _ => 0

theorem hw_spec {p rest V : List (Fin n)} {x : Fin n} (hm : (x, rest) ∈ heads p)
    (hp : pre p (x :: V) = true) :
    (cnt (V.drop rest.length) : Int) = cnt ((x :: V).drop p.length) + hw p x := by
  cases p with
  | nil =>
    simp only [heads, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at hm
    obtain ⟨y, rfl, rfl⟩ := hm
    by_cases hx : y = blank n <;> simp [hw, cnt, hx] <;> omega
  | cons y r =>
    simp only [heads, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp [hw]

/-- The cell process with bounds. -/
def proc : Nat → Fin m → Fin n → List (Fin n) → List (Outcome m n × Option Int)
  | 0, _, _, _ => []
  | f + 1, q, x, p =>
    match M.trans q x with
    | .halt => [(none, some 0)]
    | .step w .R q2 => [(some (q2, (w :: p).take c.base.K), some (cnt ((w :: p).drop c.base.K)))]
    | .step w .L q2 => (wget c.table q2 p).toList.flatMap fun od =>
        match od.1 with
        | none => [(none, some 0)]
        | some (r, u) => (proc f r w u).map fun e => (e.1, wadd od.2 e.2)

/-- The keys `proc` looks up are in the table. -/
def refs : Nat → Fin m → Fin n → List (Fin n) → Bool
  | 0, _, _, _ => false
  | f + 1, q, x, p =>
    match M.trans q x with
    | .step w .L q2 => whas c.table q2 p && (wget c.table q2 p).toList.all fun od =>
        match od.1 with
        | none => true
        | some (r, u) => refs f r w u
    | _ => true

def procOK : Bool :=
  (List.finRange m).all fun q => (List.finRange n).all fun x => refs M c (m * n + 1) q x []

/-- The visit from `q` on the tail `t`, simulated: it ends, a come-back
    leaves a tail, and every key that is a prefix of `t` covers how it ends,
    a come-back with a bound it meets. -/
def tailAt (q : Fin m) (t : List (Fin n)) : Bool :=
  match bsim M c.base c.base.bfuel q ⟨t.tail, cell t 0, []⟩ with
  | .fail => false
  | .esc => true
  | .halt => c.table.toList.all fun e =>
      !(decide (e.1 = q) && pre e.2.1 t) || memW none none (wget c.table q e.2.1)
  | .back r w => inR c.base w && c.table.toList.all fun e =>
      !(decide (e.1 = q) && pre e.2.1 t) || (wget c.table q e.2.1).toList.any fun od =>
        match od.1 with
        | some (r', v) => decide (r' = r) && pre v w &&
            okB (cnt (w.drop v.length)) (cnt (t.drop e.2.1.length)) od.2
        | none => false

def tailOK : Bool :=
  inR c.base [] && c.base.tails.all fun t => (List.finRange m).all fun q =>
    !entL M q || tailAt M c q t

/-- A key is closed: the keys it looks up are there, and its outcomes hold
    what the cell process computes, with bounds at least as large. -/
def keyOK (q : Fin m) (p : List (Fin n)) : Bool :=
  (heads p).all fun xr => refs M c (m * n + 1) q xr.1 xr.2 &&
    (proc M c (m * n + 1) q xr.1 xr.2).all fun od =>
      memW od.1 (wadd (some (hw p xr.1)) od.2) (wget c.table q p)

def tableOK : Bool := c.table.toList.all fun e => keyOK M c e.1 e.2.1

/-- From the glider, the walk over blanks neither halts nor leaves it. -/
def gliderOK : Bool :=
  c.base.glider.toList.all fun g => refs M c (m * n + 1) g.1 (blank n) g.2 &&
    (proc M c (m * n + 1) g.1 (blank n) g.2).all fun od =>
      match od.1 with
      | none => false
      | some (r, u) => inG c.base r u

/-- The level and potential of a walk node. -/
def nodeAt (q : Fin m) (p : List (Fin n)) : Option (Nat × Nat) :=
  match c.nodes.find? (code q p) with
  | some e => cond (decide (e.1 = q) && decide (e.2.1 = p)) (some e.2.2) none
  | none => none

/-- A step of the walk from a node of level `l` and potential `φ` to `(r, u)`
    with bound `d`: into the glider, down a level, or along the level with
    the measure falling. -/
def stepOK (l φ : Nat) (r : Fin m) (u : List (Fin n)) (d : Option Int) : Bool :=
  inG c.base r u || match nodeAt c r u with
    | some (l', φ') => decide (l' < l) || (decide (l' = l) && match d with
        | some d => decide ((φ' : Int) + c.scale * d < φ)
        | none => false)
    | none => false

def nodesOK : Bool :=
  c.nodes.toList.all fun e => refs M c (m * n + 1) e.1 (blank n) e.2.1 &&
    (proc M c (m * n + 1) e.1 (blank n) e.2.1).all fun od =>
      match od.1 with
      | none => true
      | some (r, u) => stepOK c e.2.2.1 e.2.2.2 r u od.2

def startOK : Bool :=
  (List.finRange m).all fun q => !entR M q || inG c.base q [] || (nodeAt c q []).isSome

def checkL : Bool :=
  escOK M c.base && procOK M c && tailOK M c && tableOK M c && gliderOK M c && nodesOK M c &&
    startOK M c

/-! ## Visits -/

/-- The table covers a halt of the visit from `q` on `L`. -/
def CovH (q : Fin m) (L : List (Fin n)) : Prop :=
  ∀ p, whas c.table q p = true → pre p L = true → ∃ d, (none, d) ∈ (wget c.table q p).toList

/-- The table covers the visit from `q` on `L` coming back in `r` and
    leaving `L'`, with a bound it meets. -/
def CovB (q : Fin m) (L : List (Fin n)) (r : Fin m) (L' : List (Fin n)) : Prop :=
  ∀ p, whas c.table q p = true → pre p L = true →
    ∃ p' d, (some (r, p'), d) ∈ (wget c.table q p).toList ∧ pre p' L' = true ∧
      Ok (cnt (L'.drop p'.length)) (cnt (L.drop p.length)) d

def PH (f : Nat) (q : Fin m) (x : Fin n) (L : List (Fin n)) : Prop :=
  ∀ p, pre p L = true → refs M c f q x p = true → ∃ d, (none, d) ∈ proc M c f q x p

/-- The cell process on `x`, with `L` below, covers coming back in `r` and
    leaving `L'` (the cell itself and what is below it). -/
def PB (f : Nat) (q : Fin m) (x : Fin n) (L : List (Fin n)) (r : Fin m)
    (L' : List (Fin n)) : Prop :=
  ∀ p, pre p L = true → refs M c f q x p = true →
    ∃ p' d, (some (r, p'), d) ∈ proc M c f q x p ∧ pre p' L' = true ∧
      Ok (cnt (L'.drop p'.length)) (cnt (L.drop p.length)) d

def Visit (k : Nat) : Prop :=
  ∀ q, entL M q = true → ∀ v u R, v.length = k → inR c.base u = true →
    Lands M c.base (.running q (Tape.atL (v ++ u) R)) R k (CovH c q (v ++ u)) (CovB c q (v ++ u))

variable {M c}

omit [NeZero n] in
theorem procOK_spec (h : procOK M c = true) (q : Fin m) (x : Fin n) :
    refs M c (m * n + 1) q x [] = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) x (List.mem_finRange x)

theorem cell_lands {k : Nat} (hV : Visit M c k) :
    ∀ f q x v u R, (∃ p0, pre p0 (v ++ u) = true ∧ refs M c f q x p0 = true) →
      v.length = k → inR c.base u = true →
      Lands M c.base (.running q ⟨v ++ u, x, R⟩) R (k + 1) (PH M c f q x (v ++ u))
        (PB M c f q x (v ++ u))
  | 0, _, _, _, _, _, ⟨_, _, h⟩, _, _ => absurd h (by simp [refs])
  | f + 1, q, x, v, u, R, ⟨p0, hp0, hr0⟩, hv, hu => by
    cases hT : M.trans q x with
    | halt =>
      refine Or.inr (Or.inl ⟨⟨_, Reaches.of_step (step_halt hT _ _)⟩, fun p _ _ => ⟨some 0, ?_⟩⟩)
      simp [proc, hT]
    | step w d q2 =>
      cases d with
      | R =>
        refine Or.inr (Or.inr ⟨q2, w :: v, u, Reaches.of_step (step_right hT _ _), entR_of hT,
          by simp [hv], hu, fun p hp _ => ⟨(w :: p).take c.base.K,
            some (cnt ((w :: p).drop c.base.K)), by simp [proc, hT],
            pre_take _ _ _ (pre_cons hp), ?_⟩⟩)
        have hwp : pre (w :: p) (w :: (v ++ u)) = true := pre_cons hp
        have e1 := cnt_drop_pre (w :: p) (w :: (v ++ u)) ((w :: p).take c.base.K).length hwp
          (by rw [List.length_take]; exact Nat.min_le_right _ _)
        rw [drop_take_length, List.length_cons, List.drop_succ_cons] at e1
        show (cnt ((w :: v ++ u).drop ((w :: p).take c.base.K).length) : Int) ≤
          cnt ((v ++ u).drop p.length) + cnt ((w :: p).drop c.base.K)
        rw [List.cons_append, e1]
        omega
      | L =>
        have s1 := Reaches.of_step (step_left (M := M) hT (v ++ u) R)
        rcases hV q2 (entL_of hT) v u (w :: R) hv hu with he | ⟨hh, hc⟩ |
            ⟨r, w', u', hr, hent, hlen, hu', hc⟩
        · exact Lands.pre s1 (Or.inl he)
        · refine Lands.pre s1 (Or.inr (Or.inl ⟨hh, fun p hp hrefs => ?_⟩))
          simp only [refs, hT, Bool.and_eq_true] at hrefs
          obtain ⟨d0, hd0⟩ := hc p hrefs.1 hp
          refine ⟨some 0, ?_⟩
          simp only [proc, hT, List.mem_flatMap]
          exact ⟨(none, d0), hd0, List.mem_singleton_self _⟩
        · simp only [refs, hT, Bool.and_eq_true, List.all_eq_true] at hr0
          obtain ⟨p1, d1, hm1, hp1, -⟩ := hc p0 hr0.1 hp0
          have ih := cell_lands hV f r w w' u' R ⟨p1, hp1, hr0.2 _ hm1⟩ hlen hu'
          refine Lands.pre (s1.trans hr) (Lands.mono ih ?_ ?_)
          · intro hph p hp hrefs
            simp only [refs, hT, Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨p'', d1, hm, hp'', -⟩ := hc p hrefs.1 hp
            obtain ⟨d2, hd2⟩ := hph p'' hp'' (hrefs.2 _ hm)
            refine ⟨wadd d1 d2, ?_⟩
            simp only [proc, hT, List.mem_flatMap]
            exact ⟨(some (r, p''), d1), hm, List.mem_map.mpr ⟨(none, d2), hd2, rfl⟩⟩
          · intro r' L' hpb p hp hrefs
            simp only [refs, hT, Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨p'', d1, hm, hp'', hok1⟩ := hc p hrefs.1 hp
            obtain ⟨p', d2, hm', hp', hok2⟩ := hpb p'' hp'' (hrefs.2 _ hm)
            refine ⟨p', wadd d1 d2, ?_, hp', hok1.trans hok2⟩
            simp only [proc, hT, List.mem_flatMap]
            exact ⟨(some (r, p''), d1), hm, List.mem_map.mpr ⟨(some (r', p'), d2), hm', rfl⟩⟩

theorem tailOK_spec (h : tailOK M c = true) : inR c.base [] = true ∧
    ∀ t ∈ c.base.tails, ∀ q, entL M q = true → tailAt M c q t = true := by
  simp only [tailOK, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun t ht q hq => ?_⟩
  have h2 := h.2 t ht q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at h2
  exact h2

theorem tail_lands (h : tailOK M c = true) {q : Fin m} (hq : entL M q = true)
    {u : List (Fin n)} (hu : inR c.base u = true) (R : List (Fin n)) :
    Lands M c.base (.running q (Tape.atL u R)) R 0 (CovH c q u) (CovB c q u) := by
  simp only [inR, List.any_eq_true] at hu
  obtain ⟨t, ht, hez⟩ := hu
  have hat := (tailOK_spec h).2 t ht q hq
  have hspec := bsim_spec (M := M) (c := c.base) c.base.bfuel q ⟨t.tail, cell t 0, []⟩ u.tail R
    (ez_tail hez)
  have htape : Tape.atL u R = ⟨u.tail, cell t 0, [] ++ R⟩ := by
    simp only [Tape.atL, List.nil_append, headD_eq_cell, ez_head hez]
  rw [htape]
  unfold tailAt at hat
  generalize bsim M c.base c.base.bfuel q ⟨t.tail, cell t 0, []⟩ = b at hat hspec
  cases b with
  | fail => exact absurd hat Bool.false_ne_true
  | esc => exact Or.inl hspec
  | halt =>
    refine Or.inr (Or.inl ⟨hspec, fun p hp hpre => ?_⟩)
    obtain ⟨e, he, rfl, rfl⟩ := whas_spec hp
    have h1 := List.all_eq_true.mp hat e he
    rw [← pre_ez e.2.1 hez] at hpre
    simp only [hpre, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h1
    obtain ⟨d, hd, -⟩ := memW_spec h1
    exact ⟨d, hd⟩
  | back r w =>
    obtain ⟨w', hw, hreach, hent⟩ := hspec
    simp only [Bool.and_eq_true] at hat
    refine Or.inr (Or.inr ⟨r, [], w', hreach, hent, rfl, ?_, fun p hp hpre => ?_⟩)
    · simp only [inR, List.any_eq_true] at hat ⊢
      obtain ⟨t2, ht2, h2⟩ := hat.1
      exact ⟨t2, ht2, ez_trans h2 hw⟩
    · obtain ⟨e, he, rfl, rfl⟩ := whas_spec hp
      have h1 := List.all_eq_true.mp hat.2 e he
      rw [← pre_ez e.2.1 hez] at hpre
      simp only [hpre, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
        List.any_eq_true] at h1
      obtain ⟨⟨o, d⟩, ho, h2⟩ := h1
      cases o with
      | none => exact absurd h2 Bool.false_ne_true
      | some o =>
        obtain ⟨r', v⟩ := o
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨⟨rfl, h3⟩, h4⟩ := h2
        refine ⟨v, d, ho, (pre_ez v hw).symm.trans h3, ?_⟩
        have := ok_of_okB h4
        simp only [List.nil_append]
        rwa [← cnt_ez_drop v.length hw, ← cnt_ez_drop e.2.1.length hez]

theorem checkL_spec (h : checkL M c = true) : escOK M c.base = true ∧ procOK M c = true ∧
    tailOK M c = true ∧ tableOK M c = true ∧ gliderOK M c = true ∧ nodesOK M c = true ∧
    startOK M c = true := by
  simp only [checkL, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem key_of_has (h : tableOK M c = true) {q : Fin m} {p : List (Fin n)}
    (hh : whas c.table q p = true) : keyOK M c q p = true := by
  obtain ⟨e, he, rfl, rfl⟩ := whas_spec hh
  exact List.all_eq_true.mp h e he

theorem visit (h : checkL M c = true) : ∀ k, Visit M c k
  | 0 => fun q hq v u R hv hu => by
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero hv
    exact tail_lands (checkL_spec h).2.2.1 hq hu R
  | k + 1 => fun q hq v u R hv hu => by
    obtain ⟨x, v', rfl⟩ : ∃ x v', v = x :: v' := by
      cases v with
      | nil => exact absurd hv (Nat.succ_ne_zero k).symm
      | cons x v' => exact ⟨x, v', rfl⟩
    have hs := checkL_spec h
    have hc := cell_lands (visit h k) (m * n + 1) q x v' u R
      ⟨[], rfl, procOK_spec hs.2.1 q x⟩ (Nat.succ.inj hv) hu
    refine Lands.mono hc (fun hph p hp hpre => ?_) (fun r L' hpb p hp hpre => ?_)
    · obtain ⟨rest, hmem, hrest⟩ := heads_spec hpre
      have hk := key_of_has hs.2.2.2.1 hp
      simp only [keyOK, List.all_eq_true, Bool.and_eq_true] at hk
      obtain ⟨d, hd⟩ := hph rest hrest (hk _ hmem).1
      obtain ⟨d', hd', -⟩ := memW_spec ((hk _ hmem).2 _ hd)
      exact ⟨d', hd'⟩
    · obtain ⟨rest, hmem, hrest⟩ := heads_spec hpre
      have hk := key_of_has hs.2.2.2.1 hp
      simp only [keyOK, List.all_eq_true, Bool.and_eq_true] at hk
      obtain ⟨p', d, hm, hp', hok⟩ := hpb rest hrest (hk _ hmem).1
      obtain ⟨d', hd', hle⟩ := memW_spec ((hk _ hmem).2 _ hm)
      refine ⟨p', d', hd', hp', ?_⟩
      rcases hle with hle | hle
      · exact absurd hle (by simp)
      · have e := hw_spec (V := v' ++ u) hmem hpre
        rw [e] at hok
        exact (Ok.shift _ hok).mono hle

theorem cellAt (h : checkL M c = true) (q : Fin m) (x : Fin n) (L R : List (Fin n)) :
    Lands M c.base (.running q ⟨L, x, R⟩) R (L.length + 1) (PH M c (m * n + 1) q x L)
      (PB M c (m * n + 1) q x L) := by
  have hs := checkL_spec h
  have hc := cell_lands (visit h L.length) (m * n + 1) q x L [] R
    ⟨[], rfl, procOK_spec hs.2.1 q x⟩ rfl (tailOK_spec hs.2.2.1).1
  simp only [List.append_nil] at hc
  exact hc

/-! ## The walk -/

omit [NeZero n] in
theorem nodeAt_spec {q : Fin m} {p : List (Fin n)} {e : Nat × Nat} (h : nodeAt c q p = some e) :
    ∃ x ∈ c.nodes.toList, x.1 = q ∧ x.2.1 = p ∧ x.2.2 = e := by
  unfold nodeAt at h
  split at h
  · rename_i x hx
    cases hb : (decide (x.1 = q) && decide (x.2.1 = p)) <;> rw [hb] at h
    · exact absurd h (by simp)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      simp only [cond_true, Option.some.injEq] at h
      exact ⟨x, BT.find?_mem _ _ _ hx, hb.1, hb.2, h⟩
  · exact absurd h (by simp)

/-- Over blanks the walk meets the glider, or halts or escapes: by induction
    on the level, and along a level on `scale * cnt + φ`. -/
theorem walk_blank (h : checkL M c = true) : ∀ (l μ : Nat) (q : Fin m) (p L : List (Fin n))
    (l0 φ : Nat), nodeAt c q p = some (l0, φ) → l0 ≤ l →
    c.scale * cnt (L.drop p.length) + φ ≤ μ → pre p L = true →
    Settles M c.base (.running q ⟨L, blank n, []⟩) := by
  intro l
  induction l using Nat.strongRecOn with
  | _ l ihl =>
  intro μ
  induction μ using Nat.strongRecOn with
  | _ μ ihμ =>
  intro q p L l0 φ hna hl hμ hp
  obtain ⟨e, he, rfl, rfl, he2⟩ := nodeAt_spec hna
  have hn := List.all_eq_true.mp (checkL_spec h).2.2.2.2.2.1 e he
  simp only [Bool.and_eq_true, List.all_eq_true] at hn
  refine settles_of_lands (cellAt h e.1 (blank n) L []) fun r w u _ hpb => ?_
  obtain ⟨p', d, hm, hp', hok⟩ := hpb e.2.1 hp hn.1
  have hst : stepOK c e.2.2.1 e.2.2.2 r p' d = true := by
    have := hn.2 _ hm
    simpa using this
  rw [he2] at hst
  unfold stepOK at hst
  simp only [Bool.or_eq_true] at hst
  rcases hst with hg | hst
  · exact glide_settles hg hp'
  · cases hnb : nodeAt c r p' with
    | none => rw [hnb] at hst; exact absurd hst (by simp)
    | some e' =>
      obtain ⟨l', φ'⟩ := e'
      rw [hnb] at hst
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
      rcases hst with hlt | ⟨rfl, hd⟩
      · exact ihl l' (by omega) _ r p' (w ++ u) l' φ' hnb (Nat.le_refl _) (Nat.le_refl _) hp'
      · cases d with
        | none => exact absurd hd (by simp)
        | some d =>
          simp only [decide_eq_true_eq] at hd
          simp only [Ok] at hok
          have hmul : (c.scale : Int) * cnt ((w ++ u).drop p'.length) ≤
              c.scale * (cnt (L.drop e.2.1.length) + d) :=
            Int.mul_le_mul_of_nonneg_left hok (Int.natCast_nonneg _)
          rw [Int.mul_add] at hmul
          have hlt : c.scale * cnt ((w ++ u).drop p'.length) + φ' < μ := by
            have : ((c.scale * cnt ((w ++ u).drop p'.length) + φ' : Nat) : Int) < μ := by
              push_cast
              omega
            omega
          exact ihμ _ hlt r p' (w ++ u) l' φ' hnb hl (Nat.le_refl _) hp'

theorem arrive (h : checkL M c = true) : ∀ (R : List (Fin n)) (q : Fin m) (L : List (Fin n)),
    entR M q = true → Settles M c.base (.running q (Tape.atR L R))
  | [], q, L, hq => by
    have hs := List.all_eq_true.mp (checkL_spec h).2.2.2.2.2.2 q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hs
    rcases hs with hg | hn
    · exact glide_settles hg rfl
    · cases hna : nodeAt c q [] with
      | none => rw [hna] at hn; exact absurd hn (by simp)
      | some e =>
        exact walk_blank h e.1 _ q [] L e.1 e.2 hna (Nat.le_refl _) (Nat.le_refl _) rfl
  | x :: R, q, L, _ =>
    settles_of_lands (cellAt h q x L R) fun r w u hr _ => arrive h R r (w ++ u) hr

theorem settles (h : checkL M c = true) : ∀ s : Config m n, Settles M c.base s
  | .halted _ => ⟨0, rfl⟩
  | .running q ⟨L, x, R⟩ =>
    settles_of_lands (cellAt h q x L R) fun r w u hr _ => arrive h R r (w ++ u) hr

/-! ## Nothing in the glider halts -/

theorem glider_runs (h : checkL M c = true) : ∀ (T : Nat) (q : Fin m) (L : List (Fin n)),
    (c.base.glider.toList.any fun g => decide (g.1 = q) && pre g.2 L) = true →
    (run M T (.running q ⟨L, blank n, []⟩)).isHalted = false := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro q L hg
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨g, hgm, rfl, hp⟩ := hg
    have hs := checkL_spec h
    have hgl := List.all_eq_true.mp hs.2.2.2.2.1 g hgm
    simp only [Bool.and_eq_true, List.all_eq_true] at hgl
    cases hT : (run M T (.running g.1 ⟨L, blank n, []⟩)).isHalted with
    | false => rfl
    | true =>
      exfalso
      rcases cellAt h g.1 (blank n) L [] with ⟨q', t', ⟨j, hj⟩, he⟩ | ⟨-, hph⟩ |
          ⟨r, w, u, ⟨j, hj⟩, -, hlen, -, hpb⟩
      · by_cases hjT : T ≤ j
        · have := isHalted_run_mono M hjT hT
          rw [hj] at this
          exact Bool.false_ne_true this
        · obtain ⟨i, rfl⟩ : ∃ i, T = j + i := ⟨T - j, by omega⟩
          rw [run_add, hj] at hT
          exact esc_not_halts hs.1 q' t' he ⟨i, hT⟩
      · obtain ⟨d, hd⟩ := hph g.2 hp hgl.1
        have := hgl.2 _ hd
        exact Bool.false_ne_true this
      · obtain ⟨p', d, hm, hp', -⟩ := hpb g.2 hp hgl.1
        have hin := hgl.2 _ hm
        obtain ⟨g', hg', rfl, rfl⟩ := inG_spec hin
        have hj0 : j ≠ 0 := by
          rintro rfl
          simp only [run, Config.running.injEq, Tape.atR, Tape.mk.injEq] at hj
          have := congrArg List.length hj.2.1
          simp only [List.length_append] at this
          omega
        by_cases hjT : T < j
        · have := isHalted_run_mono M (Nat.le_of_lt hjT) hT
          rw [hj] at this
          exact Bool.false_ne_true this
        · obtain ⟨i, rfl⟩ : ∃ i, T = j + i := ⟨T - j, by omega⟩
          rw [run_add, hj] at hT
          have := ih i (by omega) g'.1 (w ++ u)
            (List.any_eq_true.mpr ⟨g', hg', by simp [hp']⟩)
          rw [show Tape.atR (w ++ u) [] = ⟨w ++ u, blank n, []⟩ from rfl, this] at hT
          exact Bool.false_ne_true hT

theorem stop_not_halts (h : checkL M c = true) (q : Fin m) (t : Tape n)
    (hs : stopB c.base q t = true) : ¬ HaltsFrom M q t := by
  simp only [stopB, Bool.or_eq_true] at hs
  rcases hs with he | hg
  · exact esc_not_halts (checkL_spec h).1 q t he
  · obtain ⟨L, x, R⟩ := t
    simp only [glideB, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨rfl, rfl⟩, hg⟩ := hg
    rintro ⟨k, hk⟩
    rw [glider_runs h k q L hg] at hk
    exact Bool.false_ne_true hk

/-! ## The decider -/

variable (M c)

def decideL (h : checkL M c = true) : Fin m → Tape n → Bool :=
  decideByStop M (stopB c.base) (settles h)

variable {M c}

theorem decidedL (h : checkL M c = true) : MachineDecidedBy M (decideL M c h) :=
  machineDecidedBy_of_stop (stop_not_halts h) (settles h)

variable (M c)

def check : Bool := if c.base.mirror then checkL M.reflect c else checkL M c

def decide (h : check M c = true) : Fin m → Tape n → Bool :=
  if hm : c.base.mirror = true then
    fun q t => decideL M.reflect c (by rw [check, if_pos hm] at h; exact h) q t.reflect
  else decideL M c (by rw [check, if_neg hm] at h; exact h)

variable {M c}

/-- A machine with a ranked walk certificate that passes its checks is
    decided. -/
theorem decided (h : check M c = true) : MachineDecidedBy M (decide M c h) := by
  intro q t
  unfold decide
  by_cases hm : c.base.mirror = true
  · rw [dif_pos hm]
    exact (decidedL _ q t.reflect).trans (haltsFrom_reflect M q t)
  · rw [dif_neg hm]
    exact decidedL _ q t

end WalkW

end Utmost
