import Decidability.M4N2.Bouncers.B1

/-!
Root of the Lake target `BouncersBatch`: N holes of `(4, 2)` that bounce off one frontier and eat
the garbage beyond it, each decided by a rank with that frontier exempt (`utmost rank --exempt`)
and a hand proof that every frontier configuration halts or enters the closed set
(`decidability/targets/4x2-bouncers2.md`).
- B1, `0LA1LB_1RC0LC_0LA0RD_1RB---`: a bounce is a rewrite of the gaps between the 1s, no bounce
  adds a `11`, and the cells up to the first `11` fall (section 1).
The modules are in the repository, under `Decidability/M4N2/Bouncers/`; their theorems are listed
in `decidability/data/4x2-bouncers-proved.tsv`.
-/

#print axioms Decidability.M4N2.Bouncers.B1.decided
