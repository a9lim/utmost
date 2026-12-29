import Decidability.M4N2.Counters.Nested

/-!
Root of the Lake target `NestedBatch`: the family `1LA0LB_?LC0RD_?LA---_0RB1RD` of `(4, 2)`
(`decidability/targets/4x2-nested-counter.md`).
- `1LA0LB_1LC0RD_1LA---_0RB1RD` (code 3,757,654,125), the nested counter: a rank with the
  right frontier exempt, and a proof that every frontier configuration halts, enters the closed
  set, or reaches a `D` visit, and that `D` visits follow the rule `Next` on words
  (`v 1 1 y ↦ v 0 0 0 g(y) 1`). `decided_of_terminates` decides the hole from the hypothesis
  that `Next` has no infinite chain, which is open. So this hole is not yet in a proved list.
-/

#print axioms Decidability.M4N2.Counters.Nested.decided_of_terminates
