import UTMs.Computability.Halting
import Utmost.OptStep
import Upstream.Join

/-!
# The halting of every machine here is recursively enumerable

A universality theorem that encodes by a function taken from an existence
proof, as `Upstream.M5N4.uniformWitness` does, is not yet a statement about
computation: an encoding could write a halting tape exactly when the
simulated machine halts. Upstream closes this for its own machines with
`UTMs.REComplete` (`UTMs/Computability/Complete.lean`): the halting set is
recursively enumerable and every recursively enumerable set reduces to it by
a primitive recursive map. The second half has to come from a compiler; the
first is a fact about Turing machines, proved here for every `Utmost.TM m n`
on the definitions of Mathlib.

Upstream proves it for its own model (`UTMs.Machine.halting_re`,
`UTMs/Computability/Halting.lean`): a step of a finite machine is a primitive
recursive map on configurations, and the halting set of such a map is the
domain of a partial recursive function. A machine here is the same machine
in upstream's model (`machineOf`): the tape is the same three parts, a halt
here is an instruction without a next state there, and a step here is a step
there (`step_cfg`). Upstream stops at once where this machine takes its halt
as one more step, which changes the count and not the halting
(`halts_cfg`).

- `Utmost.Tape n` is `Primcodable` through its three parts (`components`).
- `halting_re M`: the set of pairs `(q, t)` from which `M` halts is
  recursively enumerable.
- `reaches_opt`, `halts_opt`: upstream's `Reaches` and `Halts`, on
  Mathlib's `StateTransition`, are the ones of `Utmost/OptStep.lean`.
-/

namespace Upstream

open UTMs StateTransition

/-! ## Two notions of halting -/

theorem reaches_opt {α : Type} {f : α → Option α} {a b : α} :
    Reaches f a b ↔ Utmost.Opt.Reaches f a b := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hab _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      show (f _).bind (Utmost.Opt.runFor f n) = some _
      rw [Option.mem_def.mp hab]
      exact hn
  · rintro ⟨n, hn⟩
    induction n generalizing a with
    | zero =>
      have hab : a = b := Option.some.inj hn
      subst hab
      exact .refl
    | succ n ih =>
      have hn' : (f a).bind (Utmost.Opt.runFor f n) = some b := hn
      cases he : f a with
      | none => rw [he] at hn'; cases hn'
      | some c =>
        rw [he] at hn'
        exact .head he (ih hn')

/-- Halting upstream and halting in `../lean/Utmost/OptStep.lean`. -/
theorem halts_opt {α : Type} {f : α → Option α} {a : α} :
    Halts f a ↔ Utmost.Opt.Halts f a := by
  rw [UTMs.halts_iff]
  constructor
  · rintro ⟨z, hz, hn⟩
    exact ⟨z, reaches_opt.mp hz, hn⟩
  · rintro ⟨z, hz, hn⟩
    exact ⟨z, reaches_opt.mpr hz, hn⟩

/-! ## Tapes as data -/

/-- A tape is its left part, its head cell and its right part. -/
def components (n : Nat) : Utmost.Tape n ≃ List (Fin n) × Fin n × List (Fin n) where
  toFun t := (t.left, t.head, t.right)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : Nat) : Primcodable (Utmost.Tape n) := Primcodable.ofEquiv _ (components n)

section Tape

variable {n : Nat} {α : Type} [Primcodable α]

theorem tape_primrec_mk {l r : α → List (Fin n)} {h : α → Fin n} (hl : Primrec l)
    (hh : Primrec h) (hr : Primrec r) : Primrec fun x => (⟨l x, h x, r x⟩ : Utmost.Tape n) :=
  (Primrec.of_equiv_symm (e := components n)).comp (hl.pair (hh.pair hr))

theorem left_primrec : Primrec (Utmost.Tape.left (n := n)) :=
  Primrec.fst.comp (Primrec.of_equiv (e := components n))

theorem head_primrec : Primrec (Utmost.Tape.head (n := n)) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := components n)))

theorem right_primrec : Primrec (Utmost.Tape.right (n := n)) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := components n)))

end Tape

/-! ## A machine here as a machine upstream -/

variable {m n : Nat} [NeZero n]

/-- The same table in upstream's model: a halt is an instruction without a
    next state, whose write and move do not matter. -/
def machineOf (M : Utmost.TM m n) : Machine (Fin n) (Fin m) where
  blank := Utmost.blank n
  table q s := match M.trans q s with
    | .halt => ⟨s, .right, none⟩
    | .step w d q' => ⟨w, undir d, some q'⟩

/-- A running configuration here as a configuration upstream. -/
def cfg (q : Fin m) (t : Utmost.Tape n) : Cfg (Fin n) (Fin m) := ⟨q, ⟨t.left, t.head, t.right⟩⟩

theorem step_cfg (M : Utmost.TM m n) (q : Fin m) (t : Utmost.Tape n) :
    (machineOf M).step (cfg q t) = match M.trans q t.head with
      | .halt => none
      | .step w d q' => some (cfg q' (Utmost.Tape.move d { t with head := w })) := by
  obtain ⟨l, a, r⟩ := t
  cases h : M.trans q a with
  | halt => simp [Machine.step, Machine.tick, machineOf, cfg, h]
  | step w d q' =>
    simp only [Machine.step, Machine.tick, machineOf, cfg, h, Option.map_some]
    cases d <;> cases l <;> cases r <;> rfl

/-- Upstream's run, simulated by the run here: each step is the same step,
    and where upstream stops this machine takes its halt. -/
theorem simulates (M : Utmost.TM m n) :
    Utmost.Opt.Simulates (machineOf M).step M.ostep
      (fun z c => ∃ q t, z = cfg q t ∧ c = .running q t) where
  step := by
    rintro z c z' ⟨q, t, rfl, rfl⟩ hz
    rw [step_cfg] at hz
    cases h : M.trans q t.head with
    | halt => rw [h] at hz; cases hz
    | step w d q' =>
      rw [h] at hz
      cases hz
      refine ⟨_, ⟨q', _, rfl, rfl⟩, Utmost.Opt.Reaches₁.single ?_⟩
      rw [Utmost.TM.ostep_running]
      simp [Utmost.step, h]
  stop := by
    rintro z c ⟨q, t, rfl, rfl⟩ hz
    rw [step_cfg] at hz
    cases h : M.trans q t.head with
    | step w d q' => rw [h] at hz; cases hz
    | halt =>
      refine Utmost.Opt.halts_of_reaches (b := .halted t) (Utmost.Opt.Reaches.single ?_)
        (Utmost.Opt.halts_now rfl)
      rw [Utmost.TM.ostep_running]
      simp [Utmost.step, h]

/-- A machine here and the same machine upstream halt together. -/
theorem halts_cfg (M : Utmost.TM m n) (q : Fin m) (t : Utmost.Tape n) :
    Utmost.HaltsFrom M q t ↔ Halts (machineOf M).step (cfg q t) :=
  (Utmost.halts_ostep_iff M _).symm.trans
    (((simulates M).halts_iff ⟨q, t, rfl, rfl⟩).trans halts_opt.symm)

omit [NeZero n] in
theorem cfg_primrec : Primrec fun x : Fin m × Utmost.Tape n => cfg x.1 x.2 :=
  Cfg.primrec_mk Primrec.fst (left_primrec.comp Primrec.snd) (head_primrec.comp Primrec.snd)
    (right_primrec.comp Primrec.snd)

/-- From which states and finite tapes `M` halts is recursively enumerable. -/
theorem halting_re (M : Utmost.TM m n) :
    REPred fun x : Fin m × Utmost.Tape n => Utmost.HaltsFrom M x.1 x.2 := by
  have h := (machineOf M).halting_re
  have he : (fun x : Fin m × Utmost.Tape n => Utmost.HaltsFrom M x.1 x.2) =
      fun x => Halts (machineOf M).step (cfg x.1 x.2) := funext fun x => propext (halts_cfg M _ _)
  rw [he]
  unfold REPred at h ⊢
  exact h.comp cfg_primrec.to_comp

/-- Halting from one state on a family of tapes given by a primitive recursive
    map. -/
theorem halts_re (M : Utmost.TM m n) (q : Fin m) {α : Type} [Primcodable α]
    {f : α → Utmost.Tape n} (hf : Primrec f) : REPred fun a => Utmost.HaltsFrom M q (f a) := by
  have h := halting_re M
  unfold REPred at h ⊢
  exact h.comp ((Primrec.const q).pair hf).to_comp

end Upstream
