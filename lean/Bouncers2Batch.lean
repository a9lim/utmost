import Decidability.M4N2.Bouncers.B2

/-!
Root of the Lake target `Bouncers2Batch`: N holes of `(4, 2)` that bounce off one frontier and
whose sweeps nest (`decidability/targets/4x2-bouncers4.md`), each decided by a rank with that
frontier exempt (`utmost rank --exempt`) and a hand proof that every frontier configuration halts
or enters the closed set.
- B2, `0LA1LB_1RC0LA_0LA0RD_1RB---` (B1 with `B1 → 0LA`): `B` on a 0 is a frontier of its own,
  whose return to its cell is one of two kinds; in the gaps of the tape the returns are a
  recursion (`BR`) whose nested calls are the nested sweeps. No return adds a zero gap, and past
  the gaps 2 a first gap `≥ 3` shrinks while a first gap 1 comes back behind fewer gaps 2 (or a
  zero gap is lost), so the zero gaps, the regime and the cells or the gaps 2 fall (sections 2-3).
The module is in the repository, under `Decidability/M4N2/Bouncers/`; its theorem is listed in
`decidability/data/4x2-bouncers-proved.tsv`.
-/

#print axioms Decidability.M4N2.Bouncers.B2.decided
