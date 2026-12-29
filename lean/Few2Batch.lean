import Decidability.M4N2.Few2.F15

/-!
Root of the Lake target `Few2Batch`: holes of `(4, 2)` from the few2 lane
(`decidability/targets/4x2-few2.md`), the narrow survey's "few visits" tier.
- `---0LB_0LC1LC_1RD0LA_1RC0RD` (code 53,532,600, #15): a reduction, not a decision. A rank
  over run-class side automata with one exempt class, `C:[0]100.*`, decides the machine given
  that every configuration of that class halts or enters the closed set
  (`Decidability.M4N2.Few2.F15.decided_of_frontier`).
The modules are in the repository, under `Decidability/M4N2/Few2/`.
-/

#print axioms Decidability.M4N2.Few2.F15.decided_of_frontier
