import Decidability.M4N2.Extend.Kind2

/-!
Root of the Lake target `ExtendBatch`: the extend lane's `(4, 2)` holes whose runs lengthen the
tape a bounded number of times (`decidability/targets/4x2-extend.md`).
- Kind 2, `---0LB_1LB0LC_1LA0RD_1RD1RC`: a reduction to its right frontier (a rank with `C` on
  the frontier exempt), the C-walker's two jumps, and the commonest last frontier. The frontier
  claim itself (`FrontierSettles`) is open, so no machine here is decided yet.
The modules are in the repository, under `Decidability/M4N2/Extend/`.
-/

#print axioms Decidability.M4N2.Extend.Kind2.decided_of_frontier
#print axioms Decidability.M4N2.Extend.Kind2.leftJump
#print axioms Decidability.M4N2.Extend.Kind2.rightJump
#print axioms Decidability.M4N2.Extend.Kind2.glide_110111
