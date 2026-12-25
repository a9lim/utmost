import Utmost.Reduce

/-!
# Tests with their deciders, and no proof attached

A `Utmost.Family` carries its soundness proof, and the proofs of the families
read off the table use `Classical.choice`. A decider for a class that is
assembled from `Family` values therefore lists that axiom under
`#print axioms`, although nothing it computes rests on it. A `Route` is the
same data without the proof: a test on the table and the decider meant for
the machines that pass it. The proofs are given once, for a whole list
(`Route.AllSound`), and stay out of the term that is run.

- `Route.accepts L M`: some route of the list accepts `M`.
- `Route.first L rest`: the decider of the first route that accepts the
  machine, and `rest` for a machine none accepts (`Route.first_sound`).
- `Route.Core L M`: `M` is irreducible, has a halting transition, and no
  route of `L` accepts it. These are the machines a list of routes and the
  reduction of `Utmost/Reduce.lean` leave.
- `Route.decidedBy_of_core`: a class is decided once the class with one state
  fewer is and the machines of its core are.
-/

namespace Utmost

variable {m n : Nat} [NeZero n]

/-- A test on the table and the decider meant for the machines that pass it,
    under the name the tools know it by. -/
structure Route (m n : Nat) [NeZero n] where
  name : String
  test : TM m n → Bool
  decide : TM m n → Fin m → Tape n → Bool

namespace Route

/-- The decider is right on every machine that passes the test. -/
def Sound (R : Route m n) : Prop :=
  ∀ M : TM m n, R.test M = true → MachineDecidedBy M (R.decide M)

/-- Every route of the list is sound. -/
def AllSound : List (Route m n) → Prop
  | [] => True
  | R :: L => R.Sound ∧ AllSound L

/-- Some route of the list accepts the machine. -/
def accepts : List (Route m n) → TM m n → Bool
  | [], _ => false
  | R :: L, M => R.test M || accepts L M

/-- The decider of the first route that accepts the machine, and `rest` for a
    machine that none accepts. -/
def first : List (Route m n) → (TM m n → Fin m → Tape n → Bool) →
    TM m n → Fin m → Tape n → Bool
  | [], rest, M, q, t => rest M q t
  | R :: L, rest, M, q, t => bif R.test M then R.decide M q t else first L rest M q t

/-- A machine that the route at some place of the list accepts is accepted. -/
theorem accepts_of_route (L : List (Route m n)) (k : Nat) (R : Route m n) (M : TM m n)
    (hk : L[k]? = some R) (h : R.test M = true) : accepts L M = true := by
  induction L generalizing k with
  | nil => simp at hk
  | cons R' L ih =>
    show (R'.test M || accepts L M) = true
    cases k with
    | zero =>
      have hR : R' = R := by simpa using hk
      rw [hR, h]
      rfl
    | succ k =>
      have hk' : L[k]? = some R := by simpa using hk
      rw [ih k hk']
      exact Bool.or_true _

/-- The same with the route spelled out, so that the test is stated as it is
    written in the list. -/
theorem accepts_of_getElem? (L : List (Route m n)) (k : Nat) (name : String)
    (test : TM m n → Bool) (dec : TM m n → Fin m → Tape n → Bool) (M : TM m n)
    (hk : L[k]? = some ⟨name, test, dec⟩) (h : test M = true) : accepts L M = true :=
  accepts_of_route L k ⟨name, test, dec⟩ M hk h

/-- `first` decides a machine if the routes are sound and `rest` decides it
    when no route accepts it. -/
theorem first_sound (L : List (Route m n)) (hL : AllSound L)
    (rest : TM m n → Fin m → Tape n → Bool) (M : TM m n)
    (hrest : accepts L M = false → MachineDecidedBy M (rest M)) :
    MachineDecidedBy M (first L rest M) := by
  induction L with
  | nil => exact hrest rfl
  | cons R L ih =>
    intro q t
    show (bif R.test M then R.decide M q t else first L rest M q t) = true ↔ _
    cases hR : R.test M with
    | true => exact hL.1 M hR q t
    | false =>
      refine ih hL.2 (fun h => hrest ?_) q t
      show (R.test M || accepts L M) = false
      rw [hR, h]
      rfl

/-- **The core a list of routes leaves:** the machines whose states all reach
    each other, with a halting transition, that no route accepts. -/
def Core (L : List (Route m n)) (M : TM m n) : Prop :=
  Irreducible M ∧ hasHaltTransB M = true ∧ accepts L M = false

/-- The decider of a class from the class one state smaller, a list of
    routes, and a decider `c` for the core: a machine with no halting
    transition does not halt, a machine with a closed set of states is cut
    along it, the first route that accepts a machine answers for it, and `c`
    answers for the rest. -/
def classDecide (d : TM m n → Fin m → Tape n → Bool) (h : DecidedBy d)
    (L : List (Route (m + 1) n)) (c : TM (m + 1) n → Fin (m + 1) → Tape n → Bool) :
    TM (m + 1) n → Fin (m + 1) → Tape n → Bool :=
  reduceDecide d h (first L c)

/-- **A class is decided once the class with one state fewer is, and the
    machines of its core are.** -/
theorem decidedBy_of_core (d : TM m n → Fin m → Tape n → Bool) (h : DecidedBy d)
    (L : List (Route (m + 1) n)) (hL : AllSound L)
    (c : TM (m + 1) n → Fin (m + 1) → Tape n → Bool)
    (hc : ∀ M : TM (m + 1) n, Core L M → MachineDecidedBy M (c M)) :
    DecidedBy (classDecide d h L c) :=
  decidedBy_of_irreducible d h (first L c) fun M hirr hh =>
    first_sound L hL c M fun hno => hc M ⟨hirr, hh, hno⟩

end Route

end Utmost
