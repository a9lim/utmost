/-!
# The nested counter's shift rule

`1LA0LB_1LC0RD_1LA---_0RB1RD` (`Nested.lean`) goes from one visit in `D` to the right frontier
to the next by a rule on the tape's word. In run-length form the word is a list
`r₀ :: g₀ :: r₁ :: g₁ :: … :: r_k`: runs of `1`s (`rᵢ ≥ 1` cells) alternating with gaps of
`0`s (`gᵢ + 1` cells). The rule (`step`) takes the rightmost run of two or more:

- a gap of one cell (`g = 0`) right of it halts; no such run is the closed set;
- otherwise the run loses two cells, a gap of three cells (value `2`) and the rest follow, and a
  run of one is appended: `… r g … ↦ … (r - 2) 2 g … 1`;
- if the run had exactly two cells it vanishes: its two neighbouring gaps merge with it into one
  gap, `… g r=2 g' … ↦ … (g + 3) g' … 1`, which turns every later gap into a run and every later
  run into a gap. At the left end (`lv`, a *left vanish*) the merged gap is blank.

`step` reads the list from the right by recursion on its tail. `terminates` says the rule has no
infinite chain on run-length lists (odd length, runs at least one cell). The notes are
`decidability/targets/4x2-nested-counter.md` §6.
-/

namespace Decidability.M4N2.Counters.NestedShift

/-- What one application of the rule does. `lv` marks a left vanish. -/
inductive Out where
  | halt
  | closed
  | next (e : List Nat) (lv : Bool)
  deriving Repr, DecidableEq

/-- The rule on run-length lists. -/
def step : List Nat → Out
  | [] => .closed
  | [r] => if 3 ≤ r then .next [r - 2, 2, 1] false else if r = 2 then .next [1] true else .closed
  | r :: g :: e =>
    match step e with
    | .halt => .halt
    | .next e' false => .next (r :: g :: e') false
    | .next e' true => .next (r :: (g + 3) :: e') false
    | .closed =>
      if g = 0 then .halt
      else if 3 ≤ r then .next ((r - 2) :: 2 :: (g :: e ++ [1])) false
      else if r = 2 then .next (g :: e ++ [1]) true
      else .closed

/-- Run-length lists: odd length, every run at least one cell. -/
inductive Valid : List Nat → Prop
  | one (r : Nat) : 1 ≤ r → Valid [r]
  | cons (r g : Nat) (e : List Nat) : 1 ≤ r → Valid e → Valid (r :: g :: e)

/-- `e'` follows `e` under the rule. -/
def Succ (e' e : List Nat) : Prop := ∃ lv, step e = .next e' lv

end Decidability.M4N2.Counters.NestedShift
