import Utmost.Exempt

/-!
# Linear transition graphs and lexicographic linear ranking functions

A *linear transition graph* is a finite list of edges. Each edge
`n(σ₁, …, σₖ) → m(τ₁, …, τₗ)` has arguments that are affine expressions with
natural coefficients in the edge's own variables `y₀, y₁, …`; it lets the
state `(n, [σ₁ y, …, σₖ y])` move to `(m, [τ₁ y, …, τₗ y])` for every
`y : Nat → Nat`. Side conditions are substitutions (`y + 1` for "at least 1",
`2 y` for "even"), as in the macro rules of `Utmost.Macro`.

A ranking function `Rk` gives node `n` a list of natural weights and a natural
constant, and a state the value `Σ wᵢ vᵢ + b`. Along an edge the source's
value minus the target's is again affine in `y`, so it never becomes
negative exactly when no coefficient of the target's value is larger than the
source's, and it is at least 1 for every `y` exactly when the constant terms
also differ by at least 1 (`Edge.weak`, `Edge.strict`).

A certificate is a list of ranking functions and, for each edge, the index of
the stage at which it falls strictly; at every earlier stage it must not
rise. `check` tests that, and `wf_of_check` concludes that no path in the
graph is infinite: the tuple of values falls lexicographically at every
step (`Utmost.Rank.lexFalls_wf`).

The search is `utmost ltg` (`src/ltg.rs`), one linear program per stage; this
file trusts none of it. `reaches_of_abs` is the bridge to machines: if every
configuration with an abstract state halts, settles, or reaches one whose
abstract state is a successor in the graph, then every such configuration
settles.
-/

namespace Utmost

namespace Ltg

/-- `Σ a[i] * y i`. -/
def dotL : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | k :: ks, y => k * y 0 + dotL ks (fun i => y (i + 1))

/-- `c + Σ a[i] * y i`. -/
structure Aff where
  c : Nat
  a : List Nat
  deriving Repr

def Aff.eval (e : Aff) (y : Nat → Nat) : Nat := e.c + dotL e.a y

/-- One edge. -/
structure Edge where
  src : Nat
  sargs : List Aff
  dst : Nat
  dargs : List Aff
  deriving Repr

/-- A state: a node and its quantities. -/
abbrev State := Nat × List Nat

/-- The moves an edge allows. -/
def Edge.Moves (e : Edge) (s t : State) : Prop :=
  ∃ y : Nat → Nat, s = (e.src, e.sargs.map (·.eval y)) ∧ t = (e.dst, e.dargs.map (·.eval y))

/-- One step of the graph. -/
def Step (G : List Edge) (s t : State) : Prop := ∃ e ∈ G, e.Moves s t

/-- A ranking function: node `n` has weights `ws[n]` and constant `bs[n]`. -/
structure Rk where
  ws : List (List Nat)
  bs : List Nat
  deriving Repr

/-- `Σ w[i] * v[i]`, over the shorter of the two lists. -/
def dot : List Nat → List Nat → Nat
  | w :: ws, v :: vs => w * v + dot ws vs
  | _, _ => 0

def Rk.val (r : Rk) (s : State) : Nat := dot (r.ws.getD s.1 []) s.2 + r.bs.getD s.1 0

/-! ## Affine forms -/

/-- Coefficientwise sum, missing entries as 0. -/
def addL : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: addL as bs
  | [], bs => bs
  | as, [] => as

def scaleL (k : Nat) (a : List Nat) : List Nat := a.map (k * ·)

/-- `Σ w[q] • args[q]` as one affine form, plus the constant `b`. -/
def combine : List Nat → List Aff → Aff
  | w :: ws, e :: es =>
    let r := combine ws es
    ⟨w * e.c + r.c, addL (scaleL w e.a) r.a⟩
  | _, _ => ⟨0, []⟩

/-- Coefficientwise `a ≥ b`, missing entries as 0. -/
def geL : List Nat → List Nat → Bool
  | a :: as, b :: bs => decide (b ≤ a) && geL as bs
  | _, [] => true
  | [], b :: bs => decide (b = 0) && geL [] bs

theorem dotL_addL : ∀ (a b : List Nat) (y : Nat → Nat), dotL (addL a b) y = dotL a y + dotL b y
  | a :: as, b :: bs, y => by
    simp only [addL, dotL]
    rw [dotL_addL as bs]
    rw [Nat.add_mul]
    omega
  | [], bs, y => by simp [addL, dotL]
  | a :: as, [], y => by simp [addL, dotL]

theorem dotL_scaleL : ∀ (k : Nat) (a : List Nat) (y : Nat → Nat), dotL (scaleL k a) y = k * dotL a y
  | k, [], y => by simp [scaleL, dotL]
  | k, a :: as, y => by
    simp only [scaleL, List.map_cons, dotL]
    have := dotL_scaleL k as (fun i => y (i + 1))
    simp only [scaleL] at this
    rw [this, Nat.mul_add, Nat.mul_assoc]

theorem combine_eval : ∀ (w : List Nat) (es : List Aff) (y : Nat → Nat),
    dot w (es.map (·.eval y)) = (combine w es).eval y
  | w :: ws, e :: es, y => by
    simp only [List.map_cons, dot, combine]
    rw [combine_eval ws es y]
    simp only [Aff.eval]
    rw [dotL_addL, dotL_scaleL, Nat.mul_add]
    omega
  | [], es, y => by cases es <;> simp [dot, combine, Aff.eval, dotL]
  | w :: ws, [], y => by simp [dot, combine, Aff.eval, dotL]

theorem dotL_le_of_geL : ∀ (a b : List Nat) (y : Nat → Nat), geL a b = true → dotL b y ≤ dotL a y
  | a :: as, b :: bs, y, h => by
    simp only [geL, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [dotL]
    have := dotL_le_of_geL as bs (fun i => y (i + 1)) h.2
    have := Nat.mul_le_mul_right (y 0) h.1
    omega
  | _, [], y, _ => by simp [dotL]
  | [], b :: bs, y, h => by
    simp only [geL, Bool.and_eq_true, decide_eq_true_eq] at h
    have := dotL_le_of_geL [] bs (fun i => y (i + 1)) h.2
    simp only [dotL] at this ⊢
    rw [h.1]
    omega

/-! ## The check -/

/-- The value of the source of `e` and of its target under `r`, as affine
    forms in the edge's variables. -/
def Edge.srcForm (r : Rk) (e : Edge) : Aff := combine (r.ws.getD e.src []) e.sargs
def Edge.dstForm (r : Rk) (e : Edge) : Aff := combine (r.ws.getD e.dst []) e.dargs

/-- `r` never rises along `e`. -/
def Edge.weak (r : Rk) (e : Edge) : Bool :=
  decide ((e.dstForm r).c + r.bs.getD e.dst 0 ≤ (e.srcForm r).c + r.bs.getD e.src 0) &&
    geL (e.srcForm r).a (e.dstForm r).a

/-- `r` falls by at least 1 along `e`. -/
def Edge.strict (r : Rk) (e : Edge) : Bool :=
  decide ((e.dstForm r).c + r.bs.getD e.dst 0 + 1 ≤ (e.srcForm r).c + r.bs.getD e.src 0) &&
    geL (e.srcForm r).a (e.dstForm r).a

/-- An edge removed at stage `k` of `rs`: weak at the stages before, strict at
    stage `k`. -/
def removedAt (e : Edge) : List Rk → Nat → Bool
  | [], _ => false
  | r :: _, 0 => e.strict r
  | r :: rs, k + 1 => e.weak r && removedAt e rs k

/-- Every edge is removed at the stage `stageOf` gives it. -/
def check (G : List Edge) (rs : List Rk) (stageOf : List Nat) : Bool :=
  (G.zip stageOf).all (fun p => removedAt p.1 rs p.2) && decide (stageOf.length = G.length)

theorem val_src (r : Rk) (e : Edge) (y : Nat → Nat) :
    r.val (e.src, e.sargs.map (·.eval y)) = (e.srcForm r).eval y + r.bs.getD e.src 0 := by
  simp only [Rk.val, Edge.srcForm]
  rw [combine_eval]

theorem val_dst (r : Rk) (e : Edge) (y : Nat → Nat) :
    r.val (e.dst, e.dargs.map (·.eval y)) = (e.dstForm r).eval y + r.bs.getD e.dst 0 := by
  simp only [Rk.val, Edge.dstForm]
  rw [combine_eval]

theorem weak_le {r : Rk} {e : Edge} (h : e.weak r = true) (y : Nat → Nat) :
    r.val (e.dst, e.dargs.map (·.eval y)) ≤ r.val (e.src, e.sargs.map (·.eval y)) := by
  rw [val_src, val_dst]
  simp only [Edge.weak, Bool.and_eq_true, decide_eq_true_eq] at h
  have := dotL_le_of_geL _ _ y h.2
  simp only [Aff.eval]
  omega

theorem strict_lt {r : Rk} {e : Edge} (h : e.strict r = true) (y : Nat → Nat) :
    r.val (e.dst, e.dargs.map (·.eval y)) < r.val (e.src, e.sargs.map (·.eval y)) := by
  rw [val_src, val_dst]
  simp only [Edge.strict, Bool.and_eq_true, decide_eq_true_eq] at h
  have := dotL_le_of_geL _ _ y h.2
  simp only [Aff.eval]
  omega

theorem lexFalls_of_removedAt (e : Edge) (y : Nat → Nat) :
    ∀ (rs : List Rk) (k : Nat), removedAt e rs k = true →
      Rank.LexFalls (fun (r : Rk) (s : State) => r.val s) rs
        (e.dst, e.dargs.map (·.eval y)) (e.src, e.sargs.map (·.eval y))
  | [], _, h => absurd h Bool.false_ne_true
  | r :: _, 0, h => by
    have := strict_lt h y
    exact ⟨Nat.le_of_lt this, Or.inl this⟩
  | r :: rs, k + 1, h => by
    simp only [removedAt, Bool.and_eq_true] at h
    exact ⟨weak_le h.1 y, Or.inr (lexFalls_of_removedAt e y rs k h.2)⟩

theorem removedAt_of_check {G : List Edge} {rs : List Rk} {stageOf : List Nat}
    (h : check G rs stageOf = true) {e : Edge} (he : e ∈ G) : ∃ k, removedAt e rs k = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hall, hlen⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i < stageOf.length := hlen ▸ hi
  refine ⟨stageOf[i], ?_⟩
  have hmem : (G[i], stageOf[i]) ∈ G.zip stageOf := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [List.length_zip]; omega, ?_⟩
    simp [List.getElem_zip]
  exact hall _ hmem

/-- Soundness: a graph with a checked certificate has no infinite path. -/
theorem wf_of_check {G : List Edge} {rs : List Rk} {stageOf : List Nat}
    (h : check G rs stageOf = true) : WellFounded (fun t s => Step G s t) := by
  refine Subrelation.wf ?_ (Rank.lexFalls_wf (fun (r : Rk) (s : State) => r.val s) rs)
  intro t s hst
  obtain ⟨e, he, y, rfl, rfl⟩ := hst
  obtain ⟨k, hk⟩ := removedAt_of_check h he
  exact lexFalls_of_removedAt e y rs k hk

/-! ## Using a graph -/

/-- Edge `k` of `G` at the values `y` of its variables (missing values as 0) is a step. The two
    equations are what an abstraction lemma proves, case by case; `simp +arith` with the graph,
    `Aff.eval` and `dotL` unfolded usually closes both. -/
theorem step_at {G : List Edge} (k : Nat) (hk : k < G.length) (y : List Nat) {s t : State}
    (hs : (G[k].src, G[k].sargs.map (·.eval (fun i => y.getD i 0))) = s)
    (ht : (G[k].dst, G[k].dargs.map (·.eval (fun i => y.getD i 0))) = t) : Step G s t :=
  ⟨G[k], List.getElem_mem hk, _, hs.symm, ht.symm⟩

/-- `ltg_edge k y [G, l₁, …]` proves a goal `Step G s t` by edge `k` of `G` at the values `y`
    (`step_at`), closing both state equations by `simp +arith` with `Aff.eval`, `dotL` and
    the given lemmas, which name the graph's definition and the abstraction's equations. One
    such line per case is the usual shape of an abstraction lemma's step. -/
syntax "ltg_edge " num ppSpace term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| ltg_edge $k $y [$ls,*]) =>
    `(tactic| (refine Utmost.Ltg.step_at $k (by decide) $y ?_ ?_ <;> simp +arith [Utmost.Ltg.Aff.eval, Utmost.Ltg.dotL, $ls,*]))

/-- Induction along a graph with no infinite path. Objects of any type are abstracted by
    `α`; if each object's property follows from the property of every object whose
    abstraction is one step on from its own, every object has the property. With objects the
    frames of a visit map (the map's recursion, unrolled), this is how a certificate becomes
    the termination of the map: `h` is the abstraction lemma, one case per edge. -/
theorem ind {X : Type} {G : List Edge} (hwf : WellFounded (fun t s => Step G s t))
    (α : X → State) (P : X → Prop) (h : ∀ x, (∀ x', Step G (α x) (α x') → P x') → P x) :
    ∀ x, P x := by
  have key : ∀ s x, α x = s → P x := by
    intro s
    induction s using hwf.induction with
    | _ s ih =>
      intro x hx
      exact h x (fun x' hst => ih (α x') (hx ▸ hst) x' rfl)
  exact fun x => key _ x rfl

/-! ## The bridge to machines -/

/-- If every configuration with an abstract state either reaches `stop` or
    reaches a configuration whose abstract state is one step on in a graph with
    no infinite path, then every configuration with an abstract state reaches
    `stop`. -/
theorem reaches_of_abs {m n : Nat} [NeZero n] {M : TM m n} {stop : Config m n → Bool}
    {G : List Edge} (hwf : WellFounded (fun t s => Step G s t))
    (Abs : Config m n → State → Prop)
    (h : ∀ c s, Abs c s →
      Rank.Reaches M stop c ∨ ∃ c' s', Utmost.Reaches M c c' ∧ Abs c' s' ∧ Step G s s') :
    ∀ s c, Abs c s → Rank.Reaches M stop c := by
  intro s
  induction s using hwf.induction with
  | _ s ih =>
    intro c hc
    rcases h c s hc with hr | ⟨c', s', hcc, hc', hst⟩
    · exact hr
    · exact Rank.reaches_of_reaches hcc (ih s' hst c' hc')

end Ltg

end Utmost
