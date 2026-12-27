import Utmost.Simulation

/-!
# Systems with a partial step function

`Utmost/Simulation.lean` compares two total step functions, each with a
boolean "halted" predicate. A chain of several intermediate systems is easier
to state when a system is a single function `f : α → Option α`, where `none`
is the halt: a simulation is then two facts about related states, and
simulations compose.

- `Opt.Reaches f a b`, `Opt.Reaches₁ f a b`: `b` is reached from `a` in some
  number of steps, or in at least one.
- `Opt.Halts f a`: the run from `a` ends.
- `Opt.Simulates f g R`: from related states, a step of `f` is matched by at
  least one step of `g`, and where `f` has halted `g` halts, perhaps after
  some cleanup. Because `g` is a function, this gives halting equivalence in
  both directions (`Simulates.halts_iff`), and two simulations compose
  (`Simulates.trans`).

`TM.ostep` is a Turing machine as such a system, with `halts_ostep_iff` back
to `Halts`.

The shape is that of `UTMs/Simulation.lean` in `haskallcurry/UTMs`, without
Mathlib's `StateTransition`.
-/

namespace Utmost

namespace Opt

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Take `n` steps; `none` if the run ends before that. -/
def runFor (f : α → Option α) : Nat → α → Option α
  | 0, a => some a
  | n + 1, a => (f a).bind (runFor f n)

theorem runFor_add (f : α → Option α) (m n : Nat) (a : α) :
    runFor f (m + n) a = (runFor f m a).bind (runFor f n) := by
  induction m generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    show (f a).bind (runFor f (m + n)) = ((f a).bind (runFor f m)).bind (runFor f n)
    cases f a with
    | none => rfl
    | some b => exact ih b

/-- `b` is reached from `a` in some number of steps, possibly none. -/
def Reaches (f : α → Option α) (a b : α) : Prop := ∃ n, runFor f n a = some b

/-- `b` is reached from `a` in at least one step. -/
def Reaches₁ (f : α → Option α) (a b : α) : Prop := ∃ n, runFor f (n + 1) a = some b

/-- The run from `a` ends. -/
def Halts (f : α → Option α) (a : α) : Prop := ∃ z, Reaches f a z ∧ f z = none

variable {f : α → Option α} {g : β → Option β} {a b c : α}

namespace Reaches

theorem refl (f : α → Option α) (a : α) : Reaches f a a := ⟨0, rfl⟩

theorem of_eq (h : a = b) : Reaches f a b := h ▸ refl f a

theorem trans (h₁ : Reaches f a b) (h₂ : Reaches f b c) : Reaches f a c := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  exact ⟨m + n, by rw [runFor_add, hm]; exact hn⟩

theorem single (h : f a = some b) : Reaches f a b :=
  ⟨1, by show (f a).bind (runFor f 0) = some b; rw [h]; rfl⟩

theorem head (h : f a = some b) (h' : Reaches f b c) : Reaches f a c :=
  (single h).trans h'

theorem tail (h : Reaches f a b) (h' : f b = some c) : Reaches f a c :=
  h.trans (single h')

end Reaches

namespace Reaches₁

theorem single (h : f a = some b) : Reaches₁ f a b :=
  ⟨0, by show (f a).bind (runFor f 0) = some b; rw [h]; rfl⟩

theorem to_reaches (h : Reaches₁ f a b) : Reaches f a b := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, hn⟩

/-- A first step and then a chain. -/
theorem head (h : f a = some b) (h' : Reaches f b c) : Reaches₁ f a c := by
  obtain ⟨n, hn⟩ := h'
  exact ⟨n, by show (f a).bind (runFor f n) = some c; rw [h]; exact hn⟩

theorem trans_left (h₁ : Reaches₁ f a b) (h₂ : Reaches f b c) : Reaches₁ f a c := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  exact ⟨m + n, by rw [Nat.add_right_comm, runFor_add, hm]; exact hn⟩

theorem trans_right (h₁ : Reaches f a b) (h₂ : Reaches₁ f b c) : Reaches₁ f a c := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  exact ⟨m + n, by rw [Nat.add_assoc, runFor_add, hm]; exact hn⟩

theorem trans (h₁ : Reaches₁ f a b) (h₂ : Reaches₁ f b c) : Reaches₁ f a c :=
  h₁.trans_left h₂.to_reaches

/-- The first step of a chain of at least one. -/
theorem exists_head (h : Reaches₁ f a c) : ∃ b, f a = some b ∧ Reaches f b c := by
  obtain ⟨n, hn⟩ := h
  have hn' : (f a).bind (runFor f n) = some c := hn
  cases hf : f a with
  | none => rw [hf] at hn'; cases hn'
  | some b => rw [hf] at hn'; exact ⟨b, rfl, n, hn'⟩

end Reaches₁

theorem halts_now (h : f a = none) : Halts f a := ⟨a, Reaches.refl f a, h⟩

theorem halts_of_reaches (h : Reaches f a b) (hb : Halts f b) : Halts f a := by
  obtain ⟨z, hz, hn⟩ := hb
  exact ⟨z, h.trans hz, hn⟩

/-- The run is a function of its start: a state reached in `k` steps lies on
    the way to the end reached in `n`. -/
theorem runFor_sub {n k : Nat} {z : α} (hz : runFor f n a = some z) (hn : f z = none)
    (hk : runFor f k a = some b) : k ≤ n ∧ runFor f (n - k) b = some z := by
  induction k generalizing a n with
  | zero =>
    have hab : a = b := Option.some.inj hk
    subst hab
    exact ⟨Nat.zero_le n, hz⟩
  | succ k ih =>
    have hk' : (f a).bind (runFor f k) = some b := hk
    cases hf : f a with
    | none => rw [hf] at hk'; cases hk'
    | some a' =>
      rw [hf] at hk'
      cases n with
      | zero =>
        have haz : a = z := Option.some.inj hz
        subst haz
        rw [hn] at hf
        cases hf
      | succ n =>
        have hz' : (f a).bind (runFor f n) = some z := hz
        rw [hf] at hz'
        obtain ⟨h1, h2⟩ := ih (a := a') (n := n) hz' hk'
        exact ⟨Nat.succ_le_succ h1, by rw [Nat.succ_sub_succ]; exact h2⟩

/-- A state on the way of a run that ends is the start of a run that ends. -/
theorem halts_of_halts_reaches (h : Reaches f a b) (ha : Halts f a) : Halts f b := by
  obtain ⟨z, ⟨n, hz⟩, hn⟩ := ha
  obtain ⟨k, hk⟩ := h
  exact ⟨z, ⟨n - k, (runFor_sub hz hn hk).2⟩, hn⟩

/-- A forward simulation: a step of the source is at least one step of the
    target, and a halt of the source is a halt of the target after finitely
    many steps. -/
structure Simulates (f : α → Option α) (g : β → Option β) (R : α → β → Prop) : Prop where
  step : ∀ {a b a'}, R a b → f a = some a' → ∃ b', R a' b' ∧ Reaches₁ g b b'
  stop : ∀ {a b}, R a b → f a = none → Halts g b

namespace Simulates

variable {R : α → β → Prop}

/-- Related states halt together. -/
theorem halts_iff (h : Simulates f g R) {a : α} {b : β} (hr : R a b) :
    Halts g b ↔ Halts f a := by
  constructor
  · rintro ⟨z, ⟨n, hz⟩, hn⟩
    induction n using Nat.strongRecOn generalizing a b with
    | _ n ih =>
      cases hf : f a with
      | none => exact halts_now hf
      | some a' =>
        obtain ⟨b', hr', k, hk⟩ := h.step hr hf
        obtain ⟨hle, hz'⟩ := runFor_sub hz hn hk
        exact halts_of_reaches (Reaches.single hf) (ih (n - (k + 1)) (by omega) hr' hz')
  · rintro ⟨z, ⟨n, hz⟩, hn⟩
    induction n generalizing a b with
    | zero =>
      have haz : a = z := Option.some.inj hz
      subst haz
      exact h.stop hr hn
    | succ n ih =>
      have hz' : (f a).bind (runFor f n) = some z := hz
      cases hf : f a with
      | none => exact h.stop hr hf
      | some a' =>
        rw [hf] at hz'
        obtain ⟨b', hr', hb⟩ := h.step hr hf
        exact halts_of_reaches hb.to_reaches (ih hr' hz')

/-- A run of at least one step of the source is one of the target. -/
theorem run (h : Simulates f g R) {a a' : α} {b : β} (hr : R a b) (hs : Reaches₁ f a a') :
    ∃ b', R a' b' ∧ Reaches₁ g b b' := by
  obtain ⟨n, hn⟩ := hs
  induction n generalizing a b with
  | zero =>
    have hn' : (f a).bind (runFor f 0) = some a' := hn
    cases hf : f a with
    | none => rw [hf] at hn'; cases hn'
    | some a₁ =>
      rw [hf] at hn'
      have he : a₁ = a' := Option.some.inj hn'
      subst he
      exact h.step hr hf
  | succ n ih =>
    have hn' : (f a).bind (runFor f (n + 1)) = some a' := hn
    cases hf : f a with
    | none => rw [hf] at hn'; cases hn'
    | some a₁ =>
      rw [hf] at hn'
      obtain ⟨b₁, hr₁, hb₁⟩ := h.step hr hf
      obtain ⟨b', hr', hb'⟩ := ih hr₁ hn'
      exact ⟨b', hr', hb₁.trans hb'⟩

/-- Simulations compose. -/
theorem trans {k : γ → Option γ} {S : β → γ → Prop} (h : Simulates f g R)
    (i : Simulates g k S) : Simulates f k (fun a c => ∃ b, R a b ∧ S b c) where
  step := by
    rintro a c a' ⟨b, hab, hbc⟩ ha
    obtain ⟨b', hr, hs⟩ := h.step hab ha
    obtain ⟨c', ht, hu⟩ := i.run hbc hs
    exact ⟨c', ⟨b', hr, ht⟩, hu⟩
  stop := by
    rintro a c ⟨b, hab, hbc⟩ ha
    exact (i.halts_iff hbc).mpr (h.stop hab ha)

end Simulates

end Opt

/-! ## A Turing machine as a partial step function -/

variable {m n : Nat} [NeZero n]

/-- One step of `M`, with `none` on a halted configuration. -/
def TM.ostep (M : TM m n) (c : Config m n) : Option (Config m n) :=
  if c.isHalted then none else some (step M c)

theorem TM.ostep_running (M : TM m n) (q : Fin m) (t : Tape n) :
    M.ostep (.running q t) = some (step M (.running q t)) := rfl

theorem TM.ostep_eq_none {M : TM m n} {c : Config m n} :
    M.ostep c = none ↔ c.isHalted = true := by
  unfold TM.ostep
  cases c.isHalted <;> simp

/-- A run of `ostep` is a run of `step`. -/
theorem run_of_runFor_ostep (M : TM m n) {k : Nat} {c c' : Config m n}
    (h : Opt.runFor M.ostep k c = some c') : run M k c = c' := by
  induction k generalizing c with
  | zero => exact Option.some.inj h
  | succ k ih =>
    have h' : (M.ostep c).bind (Opt.runFor M.ostep k) = some c' := h
    unfold TM.ostep at h'
    cases hc : c.isHalted with
    | true => rw [hc] at h'; cases h'
    | false => rw [hc] at h'; exact ih h'

/-- A run of `step` that ends on a running configuration is a run of
    `ostep`. -/
theorem runFor_ostep_of_run (M : TM m n) {k : Nat} {c c' : Config m n}
    (h : run M k c = c') (hc' : c'.isHalted = false) : Opt.runFor M.ostep k c = some c' := by
  induction k generalizing c with
  | zero =>
    have hcc : c = c' := h
    rw [hcc]
    rfl
  | succ k ih =>
    cases hc : c.isHalted with
    | true =>
      cases c with
      | running q t => exact Bool.noConfusion hc
      | halted t =>
        rw [run_halted] at h
        rw [← h] at hc'
        exact Bool.noConfusion hc'
    | false =>
      show (M.ostep c).bind (Opt.runFor M.ostep k) = some c'
      unfold TM.ostep
      rw [hc]
      exact ih h

/-- A positive number of steps to a running configuration. -/
theorem Opt.reaches₁_ostep (M : TM m n) {c c' : Config m n}
    (h : ∃ k, 0 < k ∧ iter (step M) k c = c') (hc' : c'.isHalted = false) :
    Opt.Reaches₁ M.ostep c c' := by
  obtain ⟨k, hk, hrun⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨j, runFor_ostep_of_run M (by rw [run_eq_iter]; exact hrun) hc'⟩

/-- Any number of steps to a running configuration. -/
theorem Opt.reaches_ostep (M : TM m n) {c c' : Config m n}
    (h : ∃ k, run M k c = c') (hc' : c'.isHalted = false) : Opt.Reaches M.ostep c c' := by
  obtain ⟨k, hrun⟩ := h
  exact ⟨k, runFor_ostep_of_run M hrun hc'⟩

/-- The two notions of halting agree. -/
theorem halts_ostep_iff (M : TM m n) (c : Config m n) : Opt.Halts M.ostep c ↔ Halts M c := by
  constructor
  · rintro ⟨z, ⟨k, hk⟩, hz⟩
    exact ⟨k, by rw [run_of_runFor_ostep M hk]; exact TM.ostep_eq_none.mp hz⟩
  · rintro ⟨k, hk⟩
    induction k generalizing c with
    | zero => exact Opt.halts_now (TM.ostep_eq_none.mpr hk)
    | succ k ih =>
      cases hc : c.isHalted with
      | true => exact Opt.halts_now (TM.ostep_eq_none.mpr hc)
      | false =>
        have hs : M.ostep c = some (step M c) := by
          unfold TM.ostep
          rw [hc]
          rfl
        exact Opt.halts_of_reaches (Opt.Reaches.single hs) (ih (step M c) hk)

end Utmost
