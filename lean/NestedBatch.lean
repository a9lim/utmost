import Decidability.M4N2.Counters.Nested
import Decidability.M4N2.Counters.NestedAT1
import Decidability.M4N2.Counters.NestedAT2
import Decidability.M4N2.Counters.NestedAT2Decided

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
- `1LA0LB_1LC0RD_0LA---_0RB1RD` (code 3,757,614,821), AT2: it has a translated cycler
  (`CORE = 1^6 0^7 1 0^3 1 0^2 1^3`) that never reads its left context, so the decider stops on
  the rank's closed set or a frontier visit in the cycler family, and
  `NestedAT2.decided_of_stops` decides the machine given that every frontier orbit stops
  (`NestedAT2.Stops`, a statement about the word map alone). `NestedAT2.stops_all` proves that
  statement (Gemini's proof on paper, in Lean): 1-ending words by closures of a suffix abstraction
  of the word map checked in the kernel (`NestedAT2O1`), 0-ending words by induction on the stem,
  each excursion followed on patterns in the kernel (`NestedAT2O2`). `NestedAT2Decided.decided`
  is the theorem of the hole.
The modules are in the repository, under `Decidability/M4N2/Counters/`; the theorems of the
three holes are listed in `decidability/data/4x2-nested-proved.tsv`. The kernel checks of AT2 take
about three CPU-minutes, most of it in `NestedAT2O1Cc`, `NestedAT2O2Cb` and `NestedAT2O2Cc`.
-/

#print axioms Decidability.M4N2.Counters.Nested.decided
#print axioms Decidability.M4N2.Counters.NestedAT1.decided
#print axioms Decidability.M4N2.Counters.NestedAT2.decided_of_stops
#print axioms Decidability.M4N2.Counters.NestedAT2Decided.decided
