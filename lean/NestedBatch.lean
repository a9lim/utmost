import Decidability.M4N2.Counters.Nested

/-!
Root of the Lake target `NestedBatch`: the family `1LA0LB_?LC0RD_?LA---_0RB1RD` of `(4, 2)`
(`decidability/targets/4x2-nested-counter.md`).
- `1LA0LB_1LC0RD_1LA---_0RB1RD` (code 3,757,654,125), the nested counter: a rank with the right
  frontier exempt reduces it to the frontier; from there the machine goes from one visit in `D`
  to the right frontier to the next by a rule on the tape's word, which in run-length form is
  `NestedShift.step`, and that rule has no infinite chain (`NestedShift.terminates`, a nested
  recursion on run-length lists with a lexicographic measure).
The modules are in the repository, under `Decidability/M4N2/Counters/`; their theorems are
listed in `decidability/data/4x2-nested-proved.tsv`. The family's other two holes are open.
-/

#print axioms Decidability.M4N2.Counters.Nested.decided
