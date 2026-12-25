import Utmost.Rank
import Utmost.Family

/-!
# Reduction along the state graph

A set of states that no transition leaves cuts a machine in two. Inside the
set the machine is a machine on those states alone. Outside it, the machine is
a machine on the other states until it steps into the set, and where it steps
in can be found by running it, once it is known that it does. So a machine
with such a set is decided as soon as two machines with fewer states are.

- `StateMap k m` picks states of an `m`-state machine and numbers them below
  `k`, and `M.sub e` is the machine on the picked states, in which a
  transition to any other state has become a halt.
- `haltsFrom_sub_of_closed`: if no transition leaves the picked states, `M`
  halts from one of them exactly when `M.sub e` does.
- `decideExit_spec`: with a decider for `M.sub e` and one for `M` from the
  states that are not picked, `M` is decided from the picked ones. Nothing is
  assumed closed here: `M.sub e` halts where `M` halts or leaves, and
  `Rank.runUntil` finds the place.
- `Decider.split` puts the two together.

A `Choice m n` is a function that gives, for the machines it knows, a decider
with its proof. It carries the same information as a `Family` of
`Utmost/Family.lean` (`Choice.ofFamily`, `Choice.toFamily`), in the form in
which a decider for a machine can be built from deciders for its parts.
`Choice.reduce` turns a choice for `m`-state machines into the one for the
`(m + 1)`-state machines that have a closed set both of whose sides are in it;
a side is written with `m` states by leaving one state of the other side out
(`StateMap.skip`). `Family.reduce` is the same on families.
`Choice.reduce_complete` says what is left over when the smaller family is a
whole class: the machines with no closed set of states but
the empty one and the full one (`Irreducible`), that is, those whose state
graph is strongly connected. `decidedBy_of_irreducible` is the class
statement.
-/

namespace Utmost

/-! ## Runs -/

theorem step_of_halt {m n : Nat} [NeZero n] {M : TM m n} {q : Fin m} {t : Tape n}
    (h : M.trans q t.head = .halt) : step M (.running q t) = .halted t := by
  simp only [step, h]

theorem step_of_step {m n : Nat} [NeZero n] {M : TM m n} {q q' : Fin m} {t : Tape n}
    {w : Fin n} {d : Dir} (h : M.trans q t.head = .step w d q') :
    step M (.running q t) = .running q' (Tape.move d { t with head := w }) := by
  simp only [step, h]

/-- Halting does not depend on where along the run one starts to look. -/
theorem halts_run_iff' {m n : Nat} [NeZero n] (M : TM m n) (k : Nat) (c : Config m n) :
    Halts M (run M k c) ↔ Halts M c := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨k + j, by rw [run_add]; exact hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [← run_add, Nat.add_comm, run_add]
    cases hc : run M j c with
    | halted t => rw [run_halted]; rfl
    | running q t =>
      rw [hc] at hj
      exact absurd hj Bool.false_ne_true

theorem halts_step_iff {m n : Nat} [NeZero n] (M : TM m n) (c : Config m n) :
    Halts M (step M c) ↔ Halts M c :=
  halts_run_iff' M 1 c

/-! ## Machines on some of the states -/

/-- States of an `m`-state machine, numbered below `k`: `back q` is the number
    of the state `q` if it is picked, and `emb` gives the state back. `emb`
    need not be injective, and a number that `back` never returns stands for a
    state of the smaller machine that no picked state leads to. -/
structure StateMap (k m : Nat) where
  emb : Fin k → Fin m
  back : Fin m → Option (Fin k)
  emb_back : ∀ q i, back q = some i → emb i = q

/-- The machine on the picked states. A transition to a state that is not
    picked becomes a halt. -/
def TM.sub {k m n : Nat} (M : TM m n) (e : StateMap k m) : TM k n where
  trans i s :=
    match M.trans (e.emb i) s with
    | .halt => .halt
    | .step w d q' =>
      match e.back q' with
      | some j => .step w d j
      | none => .halt

section Sub

variable {k m n : Nat} [NeZero n] {M : TM m n} {e : StateMap k m}

omit [NeZero n] in
theorem sub_trans_of_halt {i : Fin k} {s : Fin n} (h : M.trans (e.emb i) s = .halt) :
    (M.sub e).trans i s = .halt := by
  simp only [TM.sub, h]

omit [NeZero n] in
theorem sub_trans_of_inside {i j : Fin k} {s w : Fin n} {d : Dir} {q' : Fin m}
    (h : M.trans (e.emb i) s = .step w d q') (hb : e.back q' = some j) :
    (M.sub e).trans i s = .step w d j := by
  simp only [TM.sub, h, hb]

omit [NeZero n] in
theorem sub_trans_of_exit {i : Fin k} {s w : Fin n} {d : Dir} {q' : Fin m}
    (h : M.trans (e.emb i) s = .step w d q') (hb : e.back q' = none) :
    (M.sub e).trans i s = .halt := by
  simp only [TM.sub, h, hb]

/-- As long as `M.sub e` runs, `M` does the same on the states it stands for. -/
theorem run_sub_running (M : TM m n) (e : StateMap k m) :
    ∀ (K : Nat) (i : Fin k) (t : Tape n) (j : Fin k) (t' : Tape n),
      run (M.sub e) K (.running i t) = .running j t' →
      run M K (.running (e.emb i) t) = .running (e.emb j) t' := by
  intro K
  induction K with
  | zero =>
    intro i t j t' h
    have h' : Config.running (m := k) i t = .running j t' := h
    injection h' with h1 h2
    subst h1 h2
    rfl
  | succ K ih =>
    intro i t j t' h
    have h' : run (M.sub e) K (step (M.sub e) (.running i t)) = .running j t' := h
    show run M K (step M (.running (e.emb i) t)) = .running (e.emb j) t'
    cases hc : M.trans (e.emb i) t.head with
    | halt =>
      rw [step_of_halt (sub_trans_of_halt hc), run_halted] at h'
      nomatch h'
    | step w d q' =>
      cases hb : e.back q' with
      | none =>
        rw [step_of_halt (sub_trans_of_exit hc hb), run_halted] at h'
        nomatch h'
      | some i1 =>
        rw [step_of_step (sub_trans_of_inside hc hb)] at h'
        rw [step_of_step hc, ← e.emb_back q' i1 hb]
        exact ih i1 _ j t' h'

/-- If `M` halts from a picked state, so does `M.sub e`: it halts no later
    than `M` does, since leaving the picked states is a halt for it. -/
theorem halts_sub_of_halts (M : TM m n) (e : StateMap k m) :
    ∀ (K : Nat) (i : Fin k) (t : Tape n),
      (run M K (.running (e.emb i) t)).isHalted = true → Halts (M.sub e) (.running i t) := by
  intro K
  induction K with
  | zero =>
    intro i t h
    exact absurd h Bool.false_ne_true
  | succ K ih =>
    intro i t h
    have h' : (run M K (step M (.running (e.emb i) t))).isHalted = true := h
    cases hc : M.trans (e.emb i) t.head with
    | halt =>
      refine ⟨1, ?_⟩
      show (step (M.sub e) (.running i t)).isHalted = true
      rw [step_of_halt (sub_trans_of_halt hc)]
      rfl
    | step w d q' =>
      cases hb : e.back q' with
      | none =>
        refine ⟨1, ?_⟩
        show (step (M.sub e) (.running i t)).isHalted = true
        rw [step_of_halt (sub_trans_of_exit hc hb)]
        rfl
      | some i1 =>
        rw [step_of_step hc, ← e.emb_back q' i1 hb] at h'
        refine (halts_step_iff (M.sub e) _).mp ?_
        rw [step_of_step (sub_trans_of_inside hc hb)]
        exact ih i1 _ h'

/-- No transition of `M` leads from a picked state to one that is not. -/
def ClosedMap (M : TM m n) (e : StateMap k m) : Prop :=
  ∀ (q : Fin m) (i : Fin k), e.back q = some i →
    ∀ (s w : Fin n) (d : Dir) (q' : Fin m), M.trans q s = .step w d q' → ∃ j, e.back q' = some j

private theorem halts_of_halts_sub (hcl : ClosedMap M e) :
    ∀ (K : Nat) (q : Fin m) (i : Fin k) (t : Tape n), e.back q = some i →
      (run (M.sub e) K (.running i t)).isHalted = true → Halts M (.running q t) := by
  intro K
  induction K with
  | zero =>
    intro q i t _ h
    exact absurd h Bool.false_ne_true
  | succ K ih =>
    intro q i t hq h
    have h' : (run (M.sub e) K (step (M.sub e) (.running i t))).isHalted = true := h
    have hqi := e.emb_back q i hq
    cases hc : M.trans q t.head with
    | halt =>
      refine ⟨1, ?_⟩
      show (step M (.running q t)).isHalted = true
      rw [step_of_halt hc]
      rfl
    | step w d q' =>
      obtain ⟨j, hj⟩ := hcl q i hq _ w d q' hc
      refine (halts_step_iff M _).mp ?_
      rw [step_of_step hc]
      rw [← hqi] at hc
      rw [step_of_step (sub_trans_of_inside hc hj)] at h'
      exact ih q' j _ hj h'

/-- **Inside a closed set of states the machine is the smaller machine.** -/
theorem haltsFrom_sub_of_closed (hcl : ClosedMap M e) {q : Fin m} {i : Fin k}
    (hq : e.back q = some i) (t : Tape n) : HaltsFrom (M.sub e) i t ↔ HaltsFrom M q t := by
  constructor
  · rintro ⟨K, hK⟩
    exact halts_of_halts_sub hcl K q i t hq hK
  · rintro ⟨K, hK⟩
    rw [← e.emb_back q i hq] at hK
    exact halts_sub_of_halts M e K i t hK

end Sub

/-! ## Running until the machine halts or leaves -/

/-- Whether a configuration is halted or about to halt. -/
def atHalt {k n : Nat} (N : TM k n) : Config k n → Bool
  | .halted _ => true
  | .running i t =>
    match N.trans i t.head with
    | .halt => true
    | .step _ _ _ => false

theorem reaches_atHalt_of_halts {k n : Nat} [NeZero n] {N : TM k n} {c : Config k n}
    (h : Halts N c) : Rank.Reaches N (atHalt N) c := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, ?_⟩
  cases hc : run N K c with
  | halted t => rfl
  | running q t =>
    rw [hc] at hK
    exact absurd hK Bool.false_ne_true

/-- From a running configuration, simulation up to `atHalt` stops at a running
    configuration that is on a halting transition. -/
theorem runUntil_atHalt {k n : Nat} [NeZero n] (N : TM k n) :
    ∀ (K : Nat) (c : Config k n) (h : Rank.Reaches N (atHalt N) c), c.isHalted = false →
      atHalt N (run N K c) = true →
      ∃ j t' K', Rank.runUntil N (atHalt N) c h = .running j t' ∧
        run N K' c = .running j t' ∧ N.trans j t'.head = .halt := by
  have here : ∀ (c : Config k n), c.isHalted = false → atHalt N c = true →
      ∃ j t', c = .running j t' ∧ N.trans j t'.head = .halt := by
    intro c hrun hs
    cases c with
    | halted t => exact absurd hrun (by simp [Config.isHalted])
    | running i t =>
      refine ⟨i, t, rfl, ?_⟩
      cases htr : N.trans i t.head with
      | halt => rfl
      | step w d q' =>
        simp only [atHalt, htr] at hs
        exact absurd hs Bool.false_ne_true
  have next : ∀ (c : Config k n), c.isHalted = false → atHalt N c = false →
      (step N c).isHalted = false := by
    intro c hrun hs
    cases c with
    | halted t => exact absurd hrun (by simp [Config.isHalted])
    | running i t =>
      cases htr : N.trans i t.head with
      | halt =>
        simp only [atHalt, htr] at hs
        exact absurd hs (by simp)
      | step w d q' =>
        rw [step_of_step htr]
        rfl
  intro K
  induction K with
  | zero =>
    intro c h hrun hK
    rw [Rank.runUntil]
    split
    · next hs =>
      obtain ⟨j, t', hc, htr⟩ := here c hrun hs
      exact ⟨j, t', 0, hc, hc, htr⟩
    · next hs =>
      have hK' : atHalt N c = true := hK
      rw [hs] at hK'
      exact absurd hK' Bool.false_ne_true
  | succ K ih =>
    intro c h hrun hK
    rw [Rank.runUntil]
    split
    · next hs =>
      obtain ⟨j, t', hc, htr⟩ := here c hrun hs
      exact ⟨j, t', 0, hc, hc, htr⟩
    · next hs =>
      have hreach : Rank.Reaches N (atHalt N) (step N c) := ⟨K, hK⟩
      obtain ⟨j, t', K', h1, h2, h3⟩ := ih (step N c) hreach (next c hrun hs) hK
      exact ⟨j, t', K' + 1, h1, h2, h3⟩

/-- What `M` does from the configuration at which `M.sub e` stopped: it halts,
    or it steps to a state that is not picked, and `rest` says what happens
    from there. -/
def afterExit {k m n : Nat} [NeZero n] (M : TM m n) (e : StateMap k m)
    (rest : Fin m → Tape n → Bool) : Config k n → Bool
  | .halted _ => true
  | .running j t =>
    match M.trans (e.emb j) t.head with
    | .halt => true
    | .step w d q' => rest q' (Tape.move d { t with head := w })

/-- Decide `M` from the picked state number `i`: ask `dT` whether `M.sub e`
    halts; if it does, run it to where it stops and go on from there. -/
def decideExit {k m n : Nat} [NeZero n] (M : TM m n) (e : StateMap k m)
    (dT : Fin k → Tape n → Bool) (hT : MachineDecidedBy (M.sub e) dT)
    (rest : Fin m → Tape n → Bool) (i : Fin k) (t : Tape n) : Bool :=
  if h : dT i t = true then
    afterExit M e rest
      (Rank.runUntil (M.sub e) (atHalt (M.sub e)) (.running i t)
        (reaches_atHalt_of_halts ((hT i t).mp h)))
  else
    false

/-- **A machine is decided from the picked states once the machine on them is
    decided and so is the machine from every other state.** -/
theorem decideExit_spec {k m n : Nat} [NeZero n] (M : TM m n) (e : StateMap k m)
    (dT : Fin k → Tape n → Bool) (hT : MachineDecidedBy (M.sub e) dT)
    (rest : Fin m → Tape n → Bool)
    (hrest : ∀ q t, e.back q = none → (rest q t = true ↔ HaltsFrom M q t))
    (i : Fin k) (t : Tape n) :
    decideExit M e dT hT rest i t = true ↔ HaltsFrom M (e.emb i) t := by
  unfold decideExit
  by_cases h : dT i t = true
  case neg =>
    rw [dif_neg h]
    refine iff_of_false Bool.false_ne_true fun hh => ?_
    obtain ⟨K, hK⟩ := hh
    exact h ((hT i t).mpr (halts_sub_of_halts M e K i t hK))
  case pos =>
    rw [dif_pos h]
    have hH : Halts (M.sub e) (.running i t) := (hT i t).mp h
    obtain ⟨K, hK⟩ := reaches_atHalt_of_halts hH
    obtain ⟨j, t', K', hr, hrun, htr⟩ :=
      runUntil_atHalt (M.sub e) K (.running i t) (reaches_atHalt_of_halts hH) rfl hK
    rw [hr]
    have hM : run M K' (.running (e.emb i) t) = .running (e.emb j) t' :=
      run_sub_running M e K' i t j t' hrun
    have hiff : HaltsFrom M (e.emb i) t ↔ Halts M (.running (e.emb j) t') := by
      rw [← hM]
      exact (halts_run_iff' M K' _).symm
    rw [hiff]
    show (match M.trans (e.emb j) t'.head with
      | .halt => true
      | .step w d q' => rest q' (Tape.move d { t' with head := w })) = true ↔ _
    cases hc : M.trans (e.emb j) t'.head with
    | halt =>
      refine iff_of_true rfl ⟨1, ?_⟩
      show (step M (.running (e.emb j) t')).isHalted = true
      rw [step_of_halt hc]
      rfl
    | step w d q' =>
      have hb : e.back q' = none := by
        cases hb : e.back q' with
        | none => rfl
        | some j' =>
          rw [sub_trans_of_inside hc hb] at htr
          nomatch htr
      rw [← halts_step_iff, step_of_step hc]
      exact hrest q' _ hb

/-! ## Deciders with their proofs -/

/-- A decider for one machine together with the proof that it is one. -/
structure Decider {m n : Nat} [NeZero n] (M : TM m n) where
  d : Fin m → Tape n → Bool
  ok : MachineDecidedBy M d

/-- The answer from a state the first map does not pick: ask the decider of
    the second. -/
def restOf {b m n : Nat} (eS : StateMap b m) (dS : Fin b → Tape n → Bool)
    (q : Fin m) (t : Tape n) : Bool :=
  match eS.back q with
  | some j => dS j t
  | none => false

/-- The decider of a machine cut in two. -/
def splitDecide {a b m n : Nat} [NeZero n] (M : TM m n) (eT : StateMap a m) (eS : StateMap b m)
    (DT : Decider (M.sub eT)) (dS : Fin b → Tape n → Bool) (q : Fin m) (t : Tape n) : Bool :=
  match eT.back q with
  | some i => decideExit M eT DT.d DT.ok (restOf eS dS) i t
  | none => restOf eS dS q t

/-- **The split.** Let the states picked by `eS` be closed under `M`'s
    transitions and let `eT` pick every other state. Then deciders for
    `M.sub eT` and `M.sub eS` give one for `M`. -/
def Decider.split {a b m n : Nat} [NeZero n] (M : TM m n) (eT : StateMap a m) (eS : StateMap b m)
    (hcover : ∀ q, eT.back q = none → ∃ j, eS.back q = some j) (hclosed : ClosedMap M eS)
    (DT : Decider (M.sub eT)) (DS : Decider (M.sub eS)) : Decider M where
  d := splitDecide M eT eS DT DS.d
  ok := by
    have hrest : ∀ q t, eT.back q = none →
        (restOf eS DS.d q t = true ↔ HaltsFrom M q t) := by
      intro q t hq
      obtain ⟨j, hj⟩ := hcover q hq
      unfold restOf
      rw [hj]
      exact (DS.ok j t).trans (haltsFrom_sub_of_closed hclosed hj t)
    intro q t
    unfold splitDecide
    cases hq : eT.back q with
    | none => exact hrest q t hq
    | some i =>
      have h := decideExit_spec M eT DT.d DT.ok (restOf eS DS.d) hrest i t
      rw [eT.emb_back q i hq] at h
      exact h

/-! ## Closed sets of states -/

/-- No transition of `M` leads out of the set `p`. -/
def Closed {m n : Nat} (M : TM m n) (p : Fin m → Bool) : Prop :=
  ∀ (q : Fin m) (s w : Fin n) (d : Dir) (q' : Fin m),
    p q = true → M.trans q s = .step w d q' → p q' = true

/-- `Closed`, computed. -/
def closedB {m n : Nat} (M : TM m n) (p : Fin m → Bool) : Bool :=
  allFin m fun q => !p q || allFin n fun s =>
    match M.trans q s with
    | .halt => true
    | .step _ _ q' => p q'

theorem closedB_iff {m n : Nat} (M : TM m n) (p : Fin m → Bool) :
    closedB M p = true ↔ Closed M p := by
  unfold closedB Closed
  rw [allFin_eq_true_iff]
  constructor
  · intro h q s w d q' hp htr
    have hq := h q
    rw [hp] at hq
    have hs := allFin_eq_true_iff.mp hq s
    rw [htr] at hs
    exact hs
  · intro h q
    cases hp : p q with
    | false => rfl
    | true =>
      show allFin n _ = true
      rw [allFin_eq_true_iff]
      intro s
      cases htr : M.trans q s with
      | halt => rfl
      | step w d q' => exact h q s w d q' hp htr

/-- **Irreducible:** the only sets of states that no transition leaves are the
    empty set and the set of all states. For a machine with at least one state
    this says that the state graph is strongly connected: the states reachable
    from a given one form a closed set that is not empty. -/
def Irreducible {m n : Nat} (M : TM m n) : Prop :=
  ∀ p : Fin m → Bool, Closed M p → (∀ q, p q = true) ∨ (∀ q, p q = false)

/-! ## Leaving one state out -/

/-- The states in `p`, numbered in order with the state `q0` left out of the
    numbering. `q0` is not in `p`, so nothing is lost. -/
def StateMap.skip {m : Nat} (q0 : Fin (m + 1)) (p : Fin (m + 1) → Bool) (h0 : p q0 = false) :
    StateMap m (m + 1) where
  emb i :=
    if i.val < q0.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  back q :=
    if hp : p q = true then
      if hlt : q.val < q0.val then
        some ⟨q.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ q0.isLt)⟩
      else
        some ⟨q.val - 1, by
          have hne : q.val ≠ q0.val := fun he => by
            rw [Fin.ext he, h0] at hp
            exact Bool.false_ne_true hp
          have := q.isLt
          omega⟩
    else none
  emb_back := by
    intro q i h
    by_cases hp : p q = true
    · have hne : q.val ≠ q0.val := fun he => by
        rw [Fin.ext he, h0] at hp
        exact Bool.false_ne_true hp
      by_cases hlt : q.val < q0.val
      · rw [dif_pos hp, dif_pos hlt] at h
        injection h with h
        subst h
        exact Fin.ext (by simp only [if_pos hlt])
      · rw [dif_pos hp, dif_neg hlt] at h
        injection h with h
        subst h
        have h2 : ¬ (q.val - 1 < q0.val) := by omega
        apply Fin.ext
        simp only [if_neg h2]
        omega
    · rw [dif_neg hp] at h
      nomatch h

theorem StateMap.skip_back_isSome {m : Nat} (q0 : Fin (m + 1)) (p : Fin (m + 1) → Bool)
    (h0 : p q0 = false) (q : Fin (m + 1)) (hp : p q = true) :
    ∃ j, (StateMap.skip q0 p h0).back q = some j := by
  by_cases hlt : q.val < q0.val
  · exact ⟨_, show (if hp : p q = true then _ else none) = _ by rw [dif_pos hp, dif_pos hlt]⟩
  · exact ⟨_, show (if hp : p q = true then _ else none) = _ by rw [dif_pos hp, dif_neg hlt]⟩

theorem StateMap.skip_back_some {m : Nat} (q0 : Fin (m + 1)) (p : Fin (m + 1) → Bool)
    (h0 : p q0 = false) (q : Fin (m + 1)) (j : Fin m)
    (h : (StateMap.skip q0 p h0).back q = some j) : p q = true := by
  cases hp : p q with
  | true => rfl
  | false =>
    have hn : ¬ (p q = true) := by rw [hp]; exact Bool.false_ne_true
    have h' : (if hp : p q = true then _ else none) = some j := h
    rw [dif_neg hn] at h'
    nomatch h'

theorem StateMap.skip_back_none {m : Nat} (q0 : Fin (m + 1)) (p : Fin (m + 1) → Bool)
    (h0 : p q0 = false) (q : Fin (m + 1))
    (h : (StateMap.skip q0 p h0).back q = none) : p q = false := by
  cases hp : p q with
  | false => rfl
  | true =>
    obtain ⟨j, hj⟩ := StateMap.skip_back_isSome q0 p h0 q hp
    rw [hj] at h
    nomatch h

/-! ## Choices of deciders -/

/-- Machines that come with deciders: `F M` is a decider for `M`, with its
    proof, when `F` knows `M`. `F.mem` is the membership test, a boolean on the
    machine, and `F.decide` the decider. -/
def Choice (m n : Nat) [NeZero n] : Type :=
  (M : TM m n) → Option (Decider M)

namespace Choice

variable {m n : Nat} [NeZero n]

/-- Whether the family has a decider for `M`. -/
def mem (F : Choice m n) (M : TM m n) : Bool :=
  (F M).isSome

/-- The family's decider; `false` on machines outside it. -/
def decide (F : Choice m n) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  match F M with
  | some D => D.d q t
  | none => false

theorem machineDecidedBy (F : Choice m n) (M : TM m n) (h : F.mem M = true) :
    MachineDecidedBy M (F.decide M) := by
  unfold mem at h
  unfold decide
  cases hF : F M with
  | none =>
    rw [hF] at h
    exact absurd h Bool.false_ne_true
  | some D => exact D.ok

/-- A family that has every machine decides the class. -/
theorem decidedBy (F : Choice m n) (h : ∀ M, F.mem M = true) : DecidedBy F.decide :=
  fun M => F.machineDecidedBy M (h M)

/-- A decided class as a family. -/
def ofClass (d : TM m n → Fin m → Tape n → Bool) (h : DecidedBy d) : Choice m n :=
  fun M => some ⟨d M, h M⟩

theorem mem_ofClass (d : TM m n → Fin m → Tape n → Bool) (h : DecidedBy d) (M : TM m n) :
    (ofClass d h).mem M = true :=
  rfl

/-- A boolean test on machines with a decider that is right wherever the test
    passes. -/
def ofPred (pred : TM m n → Bool) (d : TM m n → Fin m → Tape n → Bool)
    (h : ∀ M, pred M = true → MachineDecidedBy M (d M)) : Choice m n :=
  fun M => if hp : pred M = true then some ⟨d M, h M hp⟩ else none

theorem mem_ofPred (pred : TM m n → Bool) (d : TM m n → Fin m → Tape n → Bool)
    (h : ∀ M, pred M = true → MachineDecidedBy M (d M)) (M : TM m n) :
    (ofPred pred d h).mem M = pred M := by
  unfold mem ofPred
  by_cases hp : pred M = true
  · rw [dif_pos hp, hp]
    rfl
  · rw [dif_neg hp]
    cases hq : pred M with
    | true => exact absurd hq hp
    | false => rfl

/-- The machines with no halting transition: they never halt. -/
def noHalt : Choice m n :=
  ofPred (fun M => !hasHaltTransB M) (fun _ _ _ => false) fun M hp q t => by
    have hh : hasHaltTransB M = false := by
      cases h : hasHaltTransB M with
      | false => rfl
      | true => rw [h] at hp; exact absurd hp Bool.false_ne_true
    exact ⟨fun hf => absurd hf Bool.false_ne_true,
      fun hhalt => absurd hhalt
        (not_halts_of_no_halt_trans M (no_halt_trans_of_hasHaltTransB_false M hh) q t)⟩

/-- The machines of either family, the first one asked first. -/
def orElse (F G : Choice m n) : Choice m n :=
  fun M =>
    match F M with
    | some D => some D
    | none => G M

theorem mem_orElse (F G : Choice m n) (M : TM m n) :
    (F.orElse G).mem M = (F.mem M || G.mem M) := by
  unfold mem orElse
  cases F M <;> rfl

end Choice

/-! ## Every set of states -/

/-- The set that has state `0` according to `b` and state `i + 1` according to
    `p i`. -/
def consPred {m : Nat} (b : Bool) (p : Fin m → Bool) : Fin (m + 1) → Bool :=
  fun q =>
    if h : q.val = 0 then b
    else p ⟨q.val - 1, by have := q.isLt; omega⟩

/-- Every set of states of an `m`-state machine, as a list of `2 ^ m`
    predicates. -/
def allPreds : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun _ => false]
  | m + 1 => (allPreds m).flatMap fun p => [consPred false p, consPred true p]

theorem allPreds_complete : ∀ (m : Nat) (p : Fin m → Bool),
    ∃ p', p' ∈ allPreds m ∧ ∀ q, p' q = p q
  | 0, _ => ⟨fun _ => false, List.mem_singleton.mpr rfl, fun q => q.elim0⟩
  | m + 1, p => by
    obtain ⟨p', hmem, hp'⟩ :=
      allPreds_complete m fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    refine ⟨consPred (p ⟨0, Nat.succ_pos m⟩) p', ?_, ?_⟩
    · show _ ∈ (allPreds m).flatMap _
      rw [List.mem_flatMap]
      refine ⟨p', hmem, ?_⟩
      cases p ⟨0, Nat.succ_pos m⟩ with
      | false => exact List.mem_cons_self
      | true => exact List.mem_cons_of_mem _ List.mem_cons_self
    · intro q
      unfold consPred
      by_cases h : q.val = 0
      · rw [dif_pos h]
        exact congrArg p (Fin.ext h.symm)
      · rw [dif_neg h, hp']
        exact congrArg p (Fin.ext (by show q.val - 1 + 1 = q.val; omega))

/-! ## The reduction -/

section Reduce

variable {m n : Nat} [NeZero n]

/-- The cut of `M` along the set `p`, with `q0` a state outside `p` and `q1` a
    state in it: a decider for `M` if `p` is closed and the family has both
    sides. The side in `p` is written without `q0`, the other side without
    `q1`. -/
def splitAt (F : Choice m n) (M : TM (m + 1) n) (p : Fin (m + 1) → Bool)
    (q0 q1 : Fin (m + 1)) : Option (Decider M) :=
  if h : closedB M p = true ∧ p q0 = false ∧ p q1 = true then
    let eS := StateMap.skip q0 p h.2.1
    let eT := StateMap.skip q1 (fun q => !p q) (by rw [h.2.2]; rfl)
    match F (M.sub eT), F (M.sub eS) with
    | some DT, some DS =>
      some (Decider.split M eT eS
        (fun q hq => StateMap.skip_back_isSome q0 p h.2.1 q (by
          have := StateMap.skip_back_none q1 (fun q => !p q) (by rw [h.2.2]; rfl) q hq
          cases hp : p q with
          | true => rfl
          | false => rw [hp] at this; exact absurd this (by decide)))
        (fun q i hq s w d q' htr => StateMap.skip_back_isSome q0 p h.2.1 q'
          ((closedB_iff M p).mp h.1 q s w d q' (StateMap.skip_back_some q0 p h.2.1 q i hq) htr))
        DT DS)
    | _, _ => none
  else none

/-- **The machines one state larger that a closed set cuts into two machines
    of the family.** Every set of states and every pair of states is tried. -/
def Choice.reduce (F : Choice m n) : Choice (m + 1) n :=
  fun M =>
    (allPreds (m + 1)).findSome? fun p =>
      (List.finRange (m + 1)).findSome? fun q0 =>
        (List.finRange (m + 1)).findSome? fun q1 => splitAt F M p q0 q1

/-- **What the reduction leaves.** If the smaller family is a whole class, the
    machines that `F.reduce` does not take are irreducible. -/
theorem Choice.reduce_complete (F : Choice m n) (hF : ∀ N, F.mem N = true)
    (M : TM (m + 1) n) (h : F.reduce.mem M = false) : Irreducible M := by
  have hnone : F.reduce M = none := by
    unfold Choice.mem at h
    cases hr : F.reduce M with
    | none => rfl
    | some D => rw [hr] at h; exact absurd h (by simp)
  unfold Choice.reduce at hnone
  rw [List.findSome?_eq_none_iff] at hnone
  intro p hp
  obtain ⟨p', hmem, hp'⟩ := allPreds_complete (m + 1) p
  have hcl : closedB M p' = true := by
    rw [closedB_iff]
    intro q s w d q' hq htr
    rw [hp'] at hq ⊢
    exact hp q s w d q' hq htr
  have hall := hnone p' hmem
  rw [List.findSome?_eq_none_iff] at hall
  -- No state outside `p'` together with a state inside it.
  have key : ∀ q0 q1 : Fin (m + 1), p' q0 = false → p' q1 = true → False := by
    intro q0 q1 h0 h1
    have h01 := hall q0 (List.mem_finRange q0)
    rw [List.findSome?_eq_none_iff] at h01
    have hsp := h01 q1 (List.mem_finRange q1)
    unfold splitAt at hsp
    rw [dif_pos ⟨hcl, h0, h1⟩] at hsp
    have hT := hF (M.sub (StateMap.skip q1 (fun q => !p' q) (by rw [h1]; rfl)))
    have hS := hF (M.sub (StateMap.skip q0 p' h0))
    unfold Choice.mem at hT hS
    obtain ⟨DT, hDT⟩ := Option.isSome_iff_exists.mp hT
    obtain ⟨DS, hDS⟩ := Option.isSome_iff_exists.mp hS
    simp only [hDT, hDS] at hsp
    nomatch hsp
  cases h0 : p' ⟨0, Nat.succ_pos m⟩ with
  | true =>
    left
    intro q
    rw [← hp']
    cases hq : p' q with
    | true => rfl
    | false => exact (key q _ hq h0).elim
  | false =>
    right
    intro q
    rw [← hp']
    cases hq : p' q with
    | false => rfl
    | true => exact (key _ q h0 hq).elim

/-! ## The same for the families of `Utmost/Family.lean` -/

/-- A family as a choice: the machines that pass its test. -/
def Choice.ofFamily (F : Family m n) : Choice m n :=
  fun M => if h : F.test M = true then some ⟨F.decide M, F.sound M h⟩ else none

theorem Choice.mem_ofFamily (F : Family m n) (M : TM m n) :
    (Choice.ofFamily F).mem M = F.test M := by
  unfold Choice.mem Choice.ofFamily
  by_cases h : F.test M = true
  · rw [dif_pos h, h]
    rfl
  · rw [dif_neg h]
    cases hq : F.test M with
    | true => exact absurd hq h
    | false => rfl

/-- A choice as a family: its test is `Choice.mem`. -/
def Choice.toFamily (C : Choice m n) : Family m n where
  test := C.mem
  decide := C.decide
  sound := C.machineDecidedBy

/-- **The machines one state larger that a closed set of states cuts into two
    machines of the family**, as a family. -/
def Family.reduce (F : Family m n) : Family (m + 1) n :=
  (Choice.ofFamily F).reduce.toFamily

/-- If the smaller family is a whole class, the machines that `F.reduce` does
    not take are irreducible. -/
theorem Family.reduce_complete (F : Family m n) (hF : ∀ N, F.test N = true)
    (M : TM (m + 1) n) (h : F.reduce.test M = false) : Irreducible M :=
  Choice.reduce_complete (Choice.ofFamily F)
    (fun N => by rw [Choice.mem_ofFamily]; exact hF N) M h

/-- The decider of a class from the class one state smaller and a decider for
    the irreducible machines: a machine with no halting transition does not
    halt, a machine with a closed set of states is cut along it, and `dCore`
    answers for the rest. -/
def reduceDecide (d : TM m n → Fin m → Tape n → Bool) (h : DecidedBy d)
    (dCore : TM (m + 1) n → Fin (m + 1) → Tape n → Bool)
    (M : TM (m + 1) n) (q : Fin (m + 1)) (t : Tape n) : Bool :=
  match hasHaltTransB M with
  | false => false
  | true =>
    match (Choice.ofClass d h).reduce M with
    | some D => D.d q t
    | none => dCore M q t

/-- **A class is decidable if the class with one state fewer is, and so are
    its irreducible machines with a halting transition.** -/
theorem decidedBy_of_irreducible (d : TM m n → Fin m → Tape n → Bool) (h : DecidedBy d)
    (dCore : TM (m + 1) n → Fin (m + 1) → Tape n → Bool)
    (hCore : ∀ M : TM (m + 1) n, Irreducible M → hasHaltTransB M = true →
      MachineDecidedBy M (dCore M)) :
    DecidedBy (reduceDecide d h dCore) := by
  intro M q t
  unfold reduceDecide
  cases hh : hasHaltTransB M with
  | false =>
    exact ⟨fun hf => absurd hf Bool.false_ne_true,
      fun hhalt => absurd hhalt
        (not_halts_of_no_halt_trans M (no_halt_trans_of_hasHaltTransB_false M hh) q t)⟩
  | true =>
    cases hr : (Choice.ofClass d h).reduce M with
    | some D => exact D.ok q t
    | none =>
      have hirr : Irreducible M :=
        Choice.reduce_complete (Choice.ofClass d h) (Choice.mem_ofClass d h) M (by
          unfold Choice.mem
          rw [hr]
          rfl)
      exact hCore M hirr hh q t

end Reduce

end Utmost
