import Utmost.Decidability

/-!
# Symmetries of a machine class

Halting from every start state and every finite-support tape does not see
three relabelings of a machine: a permutation of the states, a permutation of
the symbols that fixes the blank, and reflection of the tape. They generate
the group `S_m × S_{n-1} × Z_2` whose orbits the enumerator in
`src/enumerate.rs` cuts a class down to.

For each of the three this file gives the transformed machine, the matching
map on configurations, the fact that the map commutes with `step` and `run`,
and two consequences: `HaltsFrom` is preserved, and a decider for the machine
becomes a decider for its image. `Symmetry` bundles the three.
`decidedBy_of_representatives` is the form a class theorem uses: a decider
that is correct on a set of representatives, with a function sending each
machine to a symmetry that lands it in the set, decides the whole class.

Tapes are transformed cell by cell as stored. Two zippers that differ only in
trailing blanks stay different terms, and nothing here needs to identify them.
-/

namespace Utmost

/-! ## Maps of configurations that commute with a step -/

/-- Apply `σ` to the state and `τ` to the tape of a configuration. -/
def Config.map {m n m' n' : Nat} (σ : Fin m → Fin m') (τ : Tape n → Tape n') :
    Config m n → Config m' n'
  | .halted t => .halted (τ t)
  | .running q t => .running (σ q) (τ t)

theorem Config.isHalted_map {m n m' n' : Nat} (σ : Fin m → Fin m') (τ : Tape n → Tape n')
    (c : Config m n) : (c.map σ τ).isHalted = c.isHalted := by
  cases c <;> rfl

theorem Config.map_map {m n m' n' m'' n'' : Nat} (σ : Fin m → Fin m') (τ : Tape n → Tape n')
    (σ' : Fin m' → Fin m'') (τ' : Tape n' → Tape n'') (c : Config m n) :
    (c.map σ τ).map σ' τ' = c.map (fun q => σ' (σ q)) (fun t => τ' (τ t)) := by
  cases c <;> rfl

/-- A map of configurations that commutes with one step commutes with every run. -/
theorem run_semiconj {m n m' n' : Nat} [NeZero n] [NeZero n'] (M : TM m n) (M' : TM m' n')
    (f : Config m n → Config m' n') (hstep : ∀ c, step M' (f c) = f (step M c))
    (k : Nat) (c : Config m n) : run M' k (f c) = f (run M k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    show run M' k (step M' (f c)) = f (run M k (step M c))
    rw [hstep, ih]

/-- If the map also keeps halted and running configurations apart, the image
    halts exactly when the original does. -/
theorem halts_semiconj {m n m' n' : Nat} [NeZero n] [NeZero n'] (M : TM m n) (M' : TM m' n')
    (f : Config m n → Config m' n') (hstep : ∀ c, step M' (f c) = f (step M c))
    (hhalt : ∀ c, (f c).isHalted = c.isHalted) (c : Config m n) :
    Halts M' (f c) ↔ Halts M c := by
  constructor
  · rintro ⟨k, hk⟩
    rw [run_semiconj M M' f hstep, hhalt] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [run_semiconj M M' f hstep, hhalt]
    exact hk

/-! ## Permutations -/

/-- A permutation of `Fin k`: a map and its two-sided inverse. -/
structure Perm (k : Nat) where
  toFun : Fin k → Fin k
  invFun : Fin k → Fin k
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace Perm

/-- The identity permutation. -/
def refl (k : Nat) : Perm k where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inverse permutation. -/
def symm {k : Nat} (p : Perm k) : Perm k where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

end Perm

/-- A permutation of the symbols that fixes the blank. -/
structure SymbolPerm (n : Nat) [NeZero n] extends Perm n where
  map_blank : toFun (blank n) = blank n

namespace SymbolPerm

theorem invFun_blank {n : Nat} [NeZero n] (π : SymbolPerm n) :
    π.invFun (blank n) = blank n := by
  have h := π.left_inv (blank n)
  rw [π.map_blank] at h
  exact h

/-- The identity permutation. -/
def refl (n : Nat) [NeZero n] : SymbolPerm n where
  toPerm := Perm.refl n
  map_blank := rfl

/-- The inverse permutation. -/
def symm {n : Nat} [NeZero n] (π : SymbolPerm n) : SymbolPerm n where
  toPerm := π.toPerm.symm
  map_blank := π.invFun_blank

end SymbolPerm

/-! ## Relabeling the states -/

/-- `M` with state `q` renamed to `σ q`. -/
def TM.permStates {m n : Nat} (σ : Perm m) (M : TM m n) : TM m n where
  trans q s :=
    match M.trans (σ.invFun q) s with
    | .halt => .halt
    | .step w d q' => .step w d (σ.toFun q')

theorem step_permStates {m n : Nat} [NeZero n] (σ : Perm m) (M : TM m n) (c : Config m n) :
    step (M.permStates σ) (c.map σ.toFun id) = (step M c).map σ.toFun id := by
  cases c with
  | halted t => rfl
  | running q t =>
    simp only [Config.map, step, TM.permStates, σ.left_inv, id]
    cases M.trans q t.head <;> rfl

theorem run_permStates {m n : Nat} [NeZero n] (σ : Perm m) (M : TM m n) (k : Nat)
    (c : Config m n) :
    run (M.permStates σ) k (c.map σ.toFun id) = (run M k c).map σ.toFun id :=
  run_semiconj M _ _ (step_permStates σ M) k c

/-- Renaming the states renames the start state and changes nothing else. -/
theorem haltsFrom_permStates {m n : Nat} [NeZero n] (σ : Perm m) (M : TM m n)
    (q : Fin m) (t : Tape n) :
    HaltsFrom (M.permStates σ) (σ.toFun q) t ↔ HaltsFrom M q t :=
  halts_semiconj M _ _ (step_permStates σ M) (Config.isHalted_map _ _) (.running q t)

theorem machineDecidedBy_permStates {m n : Nat} [NeZero n] (σ : Perm m) {M : TM m n}
    {d : Fin m → Tape n → Bool} (h : MachineDecidedBy M d) :
    MachineDecidedBy (M.permStates σ) (fun q t => d (σ.invFun q) t) := by
  intro q t
  have hs := haltsFrom_permStates σ M (σ.invFun q) t
  rw [σ.right_inv] at hs
  exact (h _ _).trans hs.symm

/-! ## Relabeling the symbols -/

/-- Apply `f` to every stored cell of a tape. -/
def Tape.map {n n' : Nat} (f : Fin n → Fin n') (t : Tape n) : Tape n' where
  left := t.left.map f
  head := f t.head
  right := t.right.map f

/-- A cellwise map that sends blank to blank commutes with moving the head,
    including onto a cell the zipper does not store. -/
theorem Tape.map_move {n n' : Nat} [NeZero n] [NeZero n'] (f : Fin n → Fin n')
    (hf : f (Utmost.blank n) = Utmost.blank n') (d : Dir) (t : Tape n) :
    (t.move d).map f = (t.map f).move d := by
  obtain ⟨l, x, r⟩ := t
  cases d with
  | L =>
    cases l with
    | nil => exact congrArg (Tape.mk [] · (f x :: r.map f)) hf
    | cons y ys => rfl
  | R =>
    cases r with
    | nil => exact congrArg (Tape.mk (f x :: l.map f) · []) hf
    | cons y ys => rfl

/-- Undoing a cellwise map. -/
theorem Tape.map_map_cancel {n n' : Nat} (f : Fin n → Fin n') (g : Fin n' → Fin n)
    (h : ∀ x, g (f x) = x) (t : Tape n) : (t.map f).map g = t := by
  have hl : ∀ l : List (Fin n), (l.map f).map g = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.map, List.map, h, ih]
  obtain ⟨l, x, r⟩ := t
  show Tape.mk ((l.map f).map g) (g (f x)) ((r.map f).map g) = Tape.mk l x r
  rw [hl, hl, h]

/-- `M` with symbol `s` renamed to `π s`. -/
def TM.permSymbols {m n : Nat} [NeZero n] (π : SymbolPerm n) (M : TM m n) : TM m n where
  trans q s :=
    match M.trans q (π.invFun s) with
    | .halt => .halt
    | .step w d q' => .step (π.toFun w) d q'

theorem step_permSymbols {m n : Nat} [NeZero n] (π : SymbolPerm n) (M : TM m n)
    (c : Config m n) :
    step (M.permSymbols π) (c.map id (Tape.map π.toFun)) =
      (step M c).map id (Tape.map π.toFun) := by
  cases c with
  | halted t => rfl
  | running q t =>
    simp only [Config.map, step, TM.permSymbols, Tape.map, π.left_inv, id]
    cases M.trans q t.head with
    | halt => rfl
    | step w d q' =>
      exact congrArg (Config.running q')
        (Tape.map_move π.toFun π.map_blank d { t with head := w }).symm

theorem run_permSymbols {m n : Nat} [NeZero n] (π : SymbolPerm n) (M : TM m n) (k : Nat)
    (c : Config m n) :
    run (M.permSymbols π) k (c.map id (Tape.map π.toFun)) =
      (run M k c).map id (Tape.map π.toFun) :=
  run_semiconj M _ _ (step_permSymbols π M) k c

/-- Renaming the symbols renames the cells of the start tape and changes
    nothing else. -/
theorem haltsFrom_permSymbols {m n : Nat} [NeZero n] (π : SymbolPerm n) (M : TM m n)
    (q : Fin m) (t : Tape n) :
    HaltsFrom (M.permSymbols π) q (t.map π.toFun) ↔ HaltsFrom M q t :=
  halts_semiconj M _ _ (step_permSymbols π M) (Config.isHalted_map _ _) (.running q t)

theorem machineDecidedBy_permSymbols {m n : Nat} [NeZero n] (π : SymbolPerm n) {M : TM m n}
    {d : Fin m → Tape n → Bool} (h : MachineDecidedBy M d) :
    MachineDecidedBy (M.permSymbols π) (fun q t => d q (t.map π.invFun)) := by
  intro q t
  have hs := haltsFrom_permSymbols π M q (t.map π.invFun)
  rw [Tape.map_map_cancel _ _ π.right_inv] at hs
  exact (h _ _).trans hs.symm

/-! ## Reflecting the tape -/

/-- The other direction. -/
def Dir.flip : Dir → Dir
  | .L => .R
  | .R => .L

/-- The mirror image of a tape about the head. -/
def Tape.reflect {n : Nat} (t : Tape n) : Tape n where
  left := t.right
  head := t.head
  right := t.left

theorem Tape.reflect_move {n : Nat} [NeZero n] (d : Dir) (t : Tape n) :
    (t.move d).reflect = t.reflect.move d.flip := by
  obtain ⟨l, x, r⟩ := t
  cases d with
  | L => cases l <;> rfl
  | R => cases r <;> rfl

/-- `M` with every move turned around. -/
def TM.reflect {m n : Nat} (M : TM m n) : TM m n where
  trans q s :=
    match M.trans q s with
    | .halt => .halt
    | .step w d q' => .step w d.flip q'

theorem step_reflect {m n : Nat} [NeZero n] (M : TM m n) (c : Config m n) :
    step M.reflect (c.map id Tape.reflect) = (step M c).map id Tape.reflect := by
  cases c with
  | halted t => rfl
  | running q t =>
    simp only [Config.map, step, TM.reflect, Tape.reflect, id]
    cases M.trans q t.head with
    | halt => rfl
    | step w d q' =>
      exact congrArg (Config.running q') (Tape.reflect_move d { t with head := w }).symm

theorem run_reflect {m n : Nat} [NeZero n] (M : TM m n) (k : Nat) (c : Config m n) :
    run M.reflect k (c.map id Tape.reflect) = (run M k c).map id Tape.reflect :=
  run_semiconj M _ _ (step_reflect M) k c

/-- The reflected machine does on the reflected tape what `M` does on `t`. -/
theorem haltsFrom_reflect {m n : Nat} [NeZero n] (M : TM m n) (q : Fin m) (t : Tape n) :
    HaltsFrom M.reflect q t.reflect ↔ HaltsFrom M q t :=
  halts_semiconj M _ _ (step_reflect M) (Config.isHalted_map _ _) (.running q t)

theorem machineDecidedBy_reflect {m n : Nat} [NeZero n] {M : TM m n}
    {d : Fin m → Tape n → Bool} (h : MachineDecidedBy M d) :
    MachineDecidedBy M.reflect (fun q t => d q t.reflect) :=
  fun q t => (h _ _).trans (haltsFrom_reflect M q t.reflect).symm

/-! ## The whole group -/

/-- One element of `S_m × S_{n-1} × Z_2`: relabel the states, relabel the
    non-blank symbols, and reflect the tape if `flip` is set. -/
structure Symmetry (m n : Nat) [NeZero n] where
  states : Perm m
  symbols : SymbolPerm n
  flip : Bool

namespace Symmetry

/-- The identity. -/
def refl (m n : Nat) [NeZero n] : Symmetry m n where
  states := Perm.refl m
  symbols := SymbolPerm.refl n
  flip := false

/-- The inverse. -/
def symm {m n : Nat} [NeZero n] (g : Symmetry m n) : Symmetry m n where
  states := g.states.symm
  symbols := g.symbols.symm
  flip := g.flip

/-- The image of a machine. States and symbols are relabeled first, then the
    moves are turned around if `flip` is set. The three act on different parts
    of a table, so the order is a convention; `onTM_trans` is the result. -/
def onTM {m n : Nat} [NeZero n] (g : Symmetry m n) (M : TM m n) : TM m n :=
  match g.flip with
  | false => (M.permStates g.states).permSymbols g.symbols
  | true => ((M.permStates g.states).permSymbols g.symbols).reflect

/-- The image of a tape. -/
def onTape {m n : Nat} [NeZero n] (g : Symmetry m n) (t : Tape n) : Tape n :=
  match g.flip with
  | false => t.map g.symbols.toFun
  | true => (t.map g.symbols.toFun).reflect

/-- The image table, cell by cell. This is `Symmetry::apply` in
    `src/enumerate.rs`: the cell of `(q, s)` lands on `(σ q, π s)` with its
    write and next state relabeled and its move turned around under `flip`. -/
theorem onTM_trans {m n : Nat} [NeZero n] (g : Symmetry m n) (M : TM m n)
    (q : Fin m) (s : Fin n) :
    (g.onTM M).trans (g.states.toFun q) (g.symbols.toFun s) =
      match M.trans q s with
      | .halt => .halt
      | .step w d q' =>
        .step (g.symbols.toFun w) (bif g.flip then d.flip else d) (g.states.toFun q') := by
  obtain ⟨σ, π, b⟩ := g
  cases b <;>
    simp only [onTM, TM.reflect, TM.permSymbols, TM.permStates, σ.left_inv, π.left_inv] <;>
    cases M.trans q s <;> rfl

theorem onTape_symm_onTape {m n : Nat} [NeZero n] (g : Symmetry m n) (t : Tape n) :
    g.onTape (g.symm.onTape t) = t := by
  obtain ⟨σ, π, b⟩ := g
  cases b <;> exact Tape.map_map_cancel _ _ π.right_inv t

theorem step_onTM {m n : Nat} [NeZero n] (g : Symmetry m n) (M : TM m n) (c : Config m n) :
    step (g.onTM M) (c.map g.states.toFun g.onTape) =
      (step M c).map g.states.toFun g.onTape := by
  obtain ⟨σ, π, b⟩ := g
  have h₂ : ∀ c : Config m n,
      step ((M.permStates σ).permSymbols π) (c.map σ.toFun (Tape.map π.toFun)) =
        (step M c).map σ.toFun (Tape.map π.toFun) := by
    intro c
    have h := step_permSymbols π (M.permStates σ) (c.map σ.toFun id)
    rw [step_permStates, Config.map_map, Config.map_map] at h
    exact h
  cases b with
  | false => exact h₂ c
  | true =>
    have h := step_reflect ((M.permStates σ).permSymbols π) (c.map σ.toFun (Tape.map π.toFun))
    rw [h₂, Config.map_map, Config.map_map] at h
    exact h

theorem run_onTM {m n : Nat} [NeZero n] (g : Symmetry m n) (M : TM m n) (k : Nat)
    (c : Config m n) :
    run (g.onTM M) k (c.map g.states.toFun g.onTape) =
      (run M k c).map g.states.toFun g.onTape :=
  run_semiconj M _ _ (g.step_onTM M) k c

/-- A symmetry preserves halting: the image machine from the image start
    state on the image tape halts exactly when `M` does from `(q, t)`. -/
theorem haltsFrom_onTM {m n : Nat} [NeZero n] (g : Symmetry m n) (M : TM m n)
    (q : Fin m) (t : Tape n) :
    HaltsFrom (g.onTM M) (g.states.toFun q) (g.onTape t) ↔ HaltsFrom M q t :=
  halts_semiconj M _ _ (g.step_onTM M) (Config.isHalted_map _ _) (.running q t)

end Symmetry

/-- A decider for `M` gives one for every machine in its orbit, by pulling the
    start configuration back along the symmetry. -/
theorem machineDecidedBy_onTM {m n : Nat} [NeZero n] (g : Symmetry m n) {M : TM m n}
    {d : Fin m → Tape n → Bool} (h : MachineDecidedBy M d) :
    MachineDecidedBy (g.onTM M) (fun q t => d (g.states.invFun q) (g.symm.onTape t)) := by
  intro q t
  have hs := g.haltsFrom_onTM M (g.states.invFun q) (g.symm.onTape t)
  rw [g.states.right_inv, g.onTape_symm_onTape] at hs
  exact (h _ _).trans hs.symm

/-- The same in the direction an orbit reduction uses: a decider for the image
    of `M` gives one for `M`, by pushing the start configuration forward. No
    inverse map is involved. -/
theorem machineDecidedBy_of_onTM {m n : Nat} [NeZero n] (g : Symmetry m n) {M : TM m n}
    {d : Fin m → Tape n → Bool} (h : MachineDecidedBy (g.onTM M) d) :
    MachineDecidedBy M (fun q t => d (g.states.toFun q) (g.onTape t)) :=
  fun q t => (h _ _).trans (g.haltsFrom_onTM M q t)

/-- Reduction of a class to representatives. Let `R` mark a set of machines,
    `d` decide every machine in it, and `norm` choose for each machine a
    symmetry that takes it into the set. Then normalizing and running `d` on
    the image decides the whole class.

    Nothing is asked of `R` or `norm` beyond `hnorm`: the set need not be one
    machine per orbit, and `norm` need not be a canonical form. -/
theorem decidedBy_of_representatives {m n : Nat} [NeZero n]
    (R : TM m n → Prop) (norm : TM m n → Symmetry m n)
    (d : TM m n → Fin m → Tape n → Bool)
    (hnorm : ∀ M, R ((norm M).onTM M))
    (hd : ∀ M, R M → MachineDecidedBy M (d M)) :
    DecidedBy (fun M q t =>
      d ((norm M).onTM M) ((norm M).states.toFun q) ((norm M).onTape t)) :=
  fun M => machineDecidedBy_of_onTM (norm M) (hd _ (hnorm M))

end Utmost
