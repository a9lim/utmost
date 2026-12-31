import Decidability.M4N2.Heavy.H63.Context

/-!
# The two alternating families of stacks

Read stacks from the root outwards. X k is aaff(af)^k and Y k is
aaaa(fa)^k. In particular Carry transports X k to Y k, while Tick
transports Y k to X (k+2). Charging the full length of these stacks
would lose the bound needed for the recursive rules.
-/

namespace Decidability.M4N2.Heavy.H63.Context

open Stack

def X : Nat → Stack
  | 0 => f (f (a (a root)))
  | k+1 => f (a (X k))

def Y : Nat → Stack
  | 0 => a (a (a (a root)))
  | k+1 => a (f (Y k))

theorem tickAA : Tick (a (a root)) (X 0) := carryA.tick
theorem tickAAFA : Tick (a (f (a (a root)))) (X 1) := tickAA.carry.tick

theorem carryAA : Carry (a (a root)) (X 1) :=
  carryRoot.pair tickAA tickF tickAAFA

theorem carryAAA : Carry (a (a (a root))) (a (X 1)) :=
  carryA.pair tickF carryAA.tick tickF

theorem carryX (k) : Carry (X k) (Y k) := by
  induction k with
  | zero => exact tickF.carry
  | succ k ih => exact ih.tick.carry

theorem tickY (k) : Tick (Y k) (X (k+2)) := by
  induction k with
  | zero => exact carryAAA.tick
  | succ k ih => exact ih.carry.tick

theorem jumpX (k) : Jump (X (k+1)) (f (f (X (k+2)))) :=
  ((carryX k).jump (tickY k)).pass

theorem jumpY : ∀ k, Jump (Y k) (f (f (Y (k+1))))
  | 0 => carryAAA.jump (carryX 1).tick
  | k+1 => (tickY k).carry.jump (carryX (k+2)).tick

theorem carryY (k) : Carry (Y (k+1)) (X (k+4)) :=
  (jumpY k).carry tickF (tickY (k+1)).carry.tick

theorem carryXA (k) : Carry (a (X (k+1))) (f (Y (k+2))) :=
  ((carryX k).jump (tickY k)).carry tickF (carryX (k+2)).tick

theorem carryYA : ∀ k, Carry (a (Y k)) (f (X (k+4)))
  | 0 => carryAAA.pair (carryX 1).tick tickF (carryY 0).tick
  | k+1 => (tickY k).carry.pair (carryX (k+2)).tick tickF (carryY (k+1)).tick

theorem carryX0A : Carry (a (X 0)) (f (a (f (X 1)))) :=
  (carryA.jump tickF).pass.carry tickF carryAA.tick.carry.tick

theorem carryY0 : Carry (Y 0) (a (f (a (f (X 1))))) :=
  carryAA.pair tickF carryX0A.tick tickF

theorem carryXAA (k) : Carry (a (a (X k))) (f (f (Y (k+2)))) :=
  (carryX k).pair (tickY k) tickF (carryXA k).tick

theorem carryXFA : Carry (a (f (X 1))) (f (a (a (a (X 1))))) :=
  (jumpX 0).carry tickF tickF.carry.tick

theorem carryX0AAA : Carry (a (a (a (X 0)))) (a (f (a (a (a (X 1)))))) :=
  carryX0A.pair tickF carryXFA.tick tickF

/-- Zero-cost prefixes, including the empty stack. A stack can
have several decompositions. We need only one upper bound. -/
inductive Atom : Stack → Prop where
  | nil : Atom root
  | one : Atom (a root)
  | two : Atom (a (a root))
  | three : Atom (a (a (a root)))
  | four : Atom (a (f (a (a root))))
  | x : Atom (X k)
  | y : Atom (Y k)
  | xa : Atom (a (X k))
  | xaa : Atom (a (a (X k)))
  | xaaa : Atom (a (a (a (X k))))
  | xfa : Atom (a (f (X 1)))
  | yf : Atom (f (Y (k+2)))
  | ya : Atom (a (Y (k+2)))

inductive Cost : Stack → Nat → Prop where
  | base : Atom p → Cost p n
  | add : Cost p n → Cost (a p) (n+3)
  | pass : Cost p n → Cost (f p) (n+1)

def Results (p : Stack) (n : Nat) : Prop :=
  (∃ q, Tick p q ∧ Cost q (n+2)) ∧
  (∃ q, Carry p q ∧ Cost q (n+4)) ∧
  (∃ q, Jump p q ∧ Cost q (n+4)) ∧
  (∃ q, Carry (a p) q ∧ Cost q (n+7))

/-- The extra Carry on `a p` handles rules reading two stack
symbols when only one lies outside the zero-cost prefix. -/
theorem Atom.results {p} (z : Atom p) (n) : Results p n := by
  cases z with
  | nil => exact ⟨⟨_, tickRoot, .base .one⟩, ⟨_, carryRoot, .base .two⟩,
      ⟨_, jumpRoot, .base .nil⟩, ⟨_, carryA, .pass (.base .two)⟩⟩
  | one => exact ⟨⟨_, carryRoot.tick, .pass (.base .two)⟩, ⟨_, carryA, .pass (.base .two)⟩,
      ⟨_, carryRoot.jump tickAA, .pass (.base .x)⟩, ⟨_, carryAA, .base .x⟩⟩
  | two => exact ⟨⟨_, tickAA, .base .x⟩, ⟨_, carryAA, .base .x⟩,
      ⟨_, carryA.jump tickF, .pass (.base .three)⟩, ⟨_, carryAAA, .base .xa⟩⟩
  | three => exact ⟨⟨_, carryAA.tick, .pass (.base .x)⟩, ⟨_, carryAAA, .base .xa⟩,
      ⟨_, carryAA.jump tickF, .pass (.base .xaa)⟩, ⟨_, carryY0, .add (.pass (.base .xfa))⟩⟩
  | four => exact ⟨⟨_, tickAAFA, .base .x⟩,
      ⟨_, (carryA.jump tickF).carry tickF (tickY 0), .base .x⟩,
      ⟨_, tickAA.carry.jump (carryX 0).tick, .pass (.pass (.base .y))⟩,
      ⟨_, tickAA.carry.pair (carryX 0).tick tickF carryY0.tick,
        .pass (.add (.pass (.base .xfa)))⟩⟩
  | @x k =>
    cases k with
    | zero => exact ⟨⟨_, tickF, .base .four⟩, ⟨_, carryX 0, .base .y⟩,
        ⟨_, (carryA.jump tickF).pass.pass, .pass (.pass (.pass (.base .three)))⟩,
        ⟨_, carryX0A, .pass (.base .xfa)⟩⟩
    | succ k => exact ⟨⟨_, tickF, .base .xaa⟩, ⟨_, carryX (k+1), .base .y⟩,
        ⟨_, jumpX k, .pass (.pass (.base .x))⟩, ⟨_, carryXA k, .base .yf⟩⟩
  | @y k =>
    refine ⟨⟨_, tickY k, .base .x⟩, ?_, ⟨_, jumpY k, .pass (.pass (.base .y))⟩,
      ⟨_, carryYA k, .pass (.base .x)⟩⟩
    cases k with
    | zero => exact ⟨_, carryY0, .add (.pass (.base .xfa))⟩
    | succ k => exact ⟨_, carryY k, .base .x⟩
  | @xa k =>
    refine ⟨⟨_, (carryX k).tick, .pass (.base .y)⟩, ?_,
      ⟨_, (carryX k).jump (tickY k), .pass (.base .x)⟩,
      ⟨_, carryXAA k, .pass (.base .yf)⟩⟩
    cases k with
    | zero => exact ⟨_, carryX0A, .pass (.base .xfa)⟩
    | succ k => exact ⟨_, carryXA k, .base .yf⟩
  | @xaa k =>
    cases k with
    | zero => exact ⟨⟨_, carryX0A.tick, .pass (.pass (.base .xfa))⟩,
        ⟨_, carryXAA 0, .pass (.base .yf)⟩,
        ⟨_, carryX0A.jump tickF, .pass (.add (.base .xfa))⟩,
        ⟨_, carryX0AAA, .add (.pass (.base .xaaa))⟩⟩
    | succ k => exact ⟨⟨_, (carryXA k).tick, .pass (.base .yf)⟩,
        ⟨_, carryXAA (k+1), .pass (.base .yf)⟩,
        ⟨_, (carryXA k).jump tickF, .pass (.base .ya)⟩,
        ⟨_, (carryXA k).pair tickF (carryY (k+1)).tick tickF, .base .xa⟩⟩
  | @xaaa k =>
    refine ⟨⟨_, (carryXAA k).tick, .pass (.pass (.base .yf))⟩, ?_,
      ⟨_, (carryXAA k).jump tickF, .base .yf⟩,
      ⟨_, (carryXAA k).pair tickF (tickY (k+3)) tickF, .base .xaa⟩⟩
    cases k with
    | zero => exact ⟨_, carryX0AAA, .add (.pass (.base .xaaa))⟩
    | succ k => exact ⟨_, (carryXA k).pair tickF (carryY (k+1)).tick tickF, .base .xa⟩
  | xfa => exact ⟨⟨_, tickF.carry.tick, .pass (.base .xaaa)⟩,
      ⟨_, carryXFA, .pass (.base .xaaa)⟩,
      ⟨_, tickF.carry.jump (carryXAA 0).tick, .pass (.pass (.pass (.base .yf)))⟩,
      ⟨_, tickF.carry.pair (carryXAA 0).tick tickF tickF.carry.tick,
        .pass (.add (.base .ya))⟩⟩
  | @yf k => exact ⟨⟨_, tickF, .base .ya⟩, ⟨_, (tickY (k+2)).carry, .base .xa⟩,
      ⟨_, (jumpY (k+2)).pass, .pass (.pass (.base .yf))⟩, ⟨_, carryY (k+2), .base .x⟩⟩
  | @ya k => exact ⟨⟨_, (carryY (k+1)).tick, .pass (.base .x)⟩,
      ⟨_, carryYA (k+2), .pass (.base .x)⟩,
      ⟨_, (carryY (k+1)).jump tickF, .pass (.base .xaa)⟩,
      ⟨_, (carryY (k+1)).pair tickF (carryXA (k+3)).tick tickF, .base (@Atom.y (k+6))⟩⟩

end Decidability.M4N2.Heavy.H63.Context
