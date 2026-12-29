import Decidability.M4N2.Bouncers.B1
import Decidability.M4N2.Bouncers.B3
import Decidability.M4N2.Bouncers.B4
import Decidability.M4N2.Bouncers.B5
import Decidability.M4N2.Bouncers.B6

/-!
Root of the Lake target `BouncersBatch`: N holes of `(4, 2)` that bounce off one frontier and eat
the garbage beyond it, each decided by a rank with that frontier exempt (`utmost rank --exempt`)
and a hand proof that every frontier configuration halts or enters the closed set
(`decidability/targets/4x2-bouncers2.md`).
- B1, `0LA1LB_1RC0LC_0LA0RD_1RB---`: a bounce is a rewrite of the gaps between the 1s, no bounce
  adds a `11`, and the cells up to the first `11` fall (section 1).
- B3, `---0LB_1RC1LD_1LA0RB_1RC0LC` (right frontier): in zero counts a bounce sends the first
  count out as a block of 1s and reads on through pieces `[k, 0, 1]`; every two bounces add a
  block `[1, 0, 1]`, and past the blocks twice the cells plus one for "pieces, then one count"
  falls (`4x2-bouncers3.md` section 2).
- B4, `0LB---_1LC0RD_1RB0LD_1RB0RA`: a bounce rewrites blocks `1 0^k 1` to `1^k 0 1` and adds a
  block `1 0 1` at the frontier; past the blocks `1 0 1`, twice the cells up to the last 1 plus
  the first cell falls (section 4).
- B5, `0LB---_1LC0RD_1RB0LD_1RB1LA`: in zero counts a bounce turns units `(2, k)` into
  `(1, k + 1)`; past the units `(2, 1)`, six times the cells plus terms for the first two counts
  falls (section 5).
- B6, `0LB---_1LC0RD_1LD0LD_1RB1LA` (B5 with `C0 → 1LD`): a count 3 is a piece `V` that rides
  through like the units `(2, 1)`; past the blocks `(2, 1)` and `3`, twelve times the cells
  after them, eleven times theirs and three local terms fall (`4x2-bouncers3.md` section 1).
The modules are in the repository, under `Decidability/M4N2/Bouncers/`; their theorems are listed
in `decidability/data/4x2-bouncers-proved.tsv`.
-/

#print axioms Decidability.M4N2.Bouncers.B1.decided
#print axioms Decidability.M4N2.Bouncers.B3.decided
#print axioms Decidability.M4N2.Bouncers.B4.decided
#print axioms Decidability.M4N2.Bouncers.B5.decided
#print axioms Decidability.M4N2.Bouncers.B6.decided
