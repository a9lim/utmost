import Decidability.M4N2.Counters.Nested
import Decidability.M4N2.Counters.NestedAT1

/-!
Root of the Lake target `NestedBatch`: the family `1LA0LB_?LC0RD_?LA---_0RB1RD` of `(4, 2)`
(`decidability/targets/4x2-nested-counter.md`).
- `1LA0LB_1LC0RD_1LA---_0RB1RD` (code 3,757,654,125), the nested counter: a rank with the right
  frontier exempt reduces it to the frontier; from there the machine goes from one visit in `D`
  to the right frontier to the next by a rule on the tape's word, which in run-length form is
  `NestedShift.step`, and that rule has no infinite chain (`NestedShift.terminates`, a nested
  recursion on run-length lists with a lexicographic measure).
- `1LA0LB_0LC0RD_1LA---_0RB1RD` (code 3,746,295,269), AT1: the same certificate reduces it to
  the frontier; from there the machine goes from one turnaround to the next by a nested
  recursion `F` on the tape's word (`F(y 0 0 1 0^k) = F(F(y)) 0 0 1^k`), and `F` has no infinite
  chain (`NestedAT1.acc_all`, by Gemini's potential, non-increasing on reduced words, and the
  padded value).
The modules are in the repository, under `Decidability/M4N2/Counters/`; their theorems are
listed in `decidability/data/4x2-nested-proved.tsv`. The family's third hole is open.
-/

#print axioms Decidability.M4N2.Counters.Nested.decided
#print axioms Decidability.M4N2.Counters.NestedAT1.decided
