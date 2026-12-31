import Decidability.M4N2.Heavy.H7.Decided
import Decidability.M4N2.Heavy.H25.Decided
import Decidability.M4N2.Heavy.H63
import Decidability.M4N2.Heavy.H44
import Decidability.M4N2.Heavy.H21
import Decidability.M4N2.Heavy.H29
import Decidability.M4N2.Heavy.H40
import Decidability.M4N2.Heavy.H18

/-!
Root of the Lake target `HeavyBatch`: holes of `(4, 2)` whose step potential is heavy opposite
their frontier, including reductions with `Utmost.HeavyReturn` (`decidability/targets/4x2-steppot.md` §7).
- #7, `---0LB_1LB0LC_1LA0RD_1RD1RC`: **decided** (`H7.decided`). A weighted scan on three
  letters settles the extend lane's frontier claim directly (§11).
- #25, `---0LB_0LC1LB_1LA0RD_1RD1RC`: reduced to termination of the three-visit map
  `P R P` on words (`H25.decided_of_termination`, §12).
- #63, `1LA1LB_0LC---_1LA0RD_0RC1RC`: decided by its closed set alone, no rank, given `Returns`
  (excursions right of the tape's end come back), which is open; the region lemma behind it is
  in `decidability/targets/4x2-steppot.md` §7.7.
- #44, `0LA1LB_1LA0RC_0RD1RC_0RB---`: **decided** (`H44.decided`), with no rank: every excursion
  right of the tape's end, on any word, halts or comes back (`H44.exc`, a counter with
  multipliers, §8.3-8.4), which `Heavy/Wall.lean` turns into `hret`.
- #21, `---0LB_1RC0LD_1RB0RB_0LA1LB`, and #29, `---0LB_1RC0LD_0RB1RB_1LB0LA`: decided given
  `Depth` (every excursion, on any word, stays left of some cell), which is open; the step
  potential on the frontier side turns that bound into the excursions' return
  (`Heavy/Depth.lean`), and `Heavy/Wall.lean` does the rest (§9). No constant distance past the
  word bounds them: #21 goes 5 cells past a 21-cell word and #29 13 past a 22-cell one
  (`decidability/targets/4x2-heavy-depth.md` §6).
- #40, `1LB---_0LC1LC_1RD0LA_0RC0RD`: **decided** (`H40.decided`), with no rank: every excursion
  of the reflected table, on any word, halts or comes back (`H40.exc`). `A` reads the word in
  blocks (`0 0 0 1`, `0 0 1`, `0 1 1`, `0 1 0`), each using at most three excursions of its tail per
  excursion of its own, so the orbit of every word is defined by induction on its length
  (`decidability/targets/4x2-heavy-counter.md` §1).
  `Depth` (every excursion, on any word, keeps within 4 and 12 cells past the word), which is
  open; the step potential on the frontier side turns that safety claim into the excursions'
  return (`Heavy/Depth.lean`), and `Heavy/Wall.lean` does the rest (§9).
- #18, `---1LB_1RC0LB_0RB0LD_1LA1LD`: **decided** (`H18.decided`), with no rank: every excursion,
  on any word, halts or comes back (`H18.exc`), by a strong induction on length over the
  excursions' recursion in lazy Fibonacci numeration (`decidability/targets/4x2-heavy-fib.md`
  §2).
The modules are in the repository, under `Decidability/M4N2/Heavy/`.
-/

#print axioms Decidability.M4N2.Heavy.H7.decider
#print axioms Decidability.M4N2.Heavy.H7.decided
#print axioms Decidability.M4N2.Heavy.H7.walkers
#print axioms Decidability.M4N2.Heavy.H7.frontierSettles_of_returns
#print axioms Decidability.M4N2.Heavy.H7.decided_of_returns
#print axioms Decidability.M4N2.Heavy.H7.decided_of_wall
#print axioms Decidability.M4N2.Heavy.H7.decided_of_wall000
#print axioms Decidability.M4N2.Heavy.H7.validR
#print axioms Decidability.M4N2.Heavy.H7.code_eq
#print axioms Decidability.M4N2.Heavy.H63.walkers
#print axioms Decidability.M4N2.Heavy.H63.decided_of_returns
#print axioms Decidability.M4N2.Heavy.H63.code_eq
#print axioms Decidability.M4N2.Heavy.Wall.hret_of_exc
#print axioms Decidability.M4N2.Heavy.H44.exc
#print axioms Decidability.M4N2.Heavy.H44.decided
#print axioms Decidability.M4N2.Heavy.H44.code_eq
#print axioms Decidability.M4N2.Heavy.Depth.exc_of_depth
#print axioms Decidability.M4N2.Heavy.H21.decided_of_depth
#print axioms Decidability.M4N2.Heavy.H21.code_eq
#print axioms Decidability.M4N2.Heavy.H29.decided_of_depth
#print axioms Decidability.M4N2.Heavy.H29.code_eq
#print axioms Decidability.M4N2.Heavy.H40.exc
#print axioms Decidability.M4N2.Heavy.H40.decided
#print axioms Decidability.M4N2.Heavy.H40.code_eq
#print axioms Decidability.M4N2.Heavy.H18.exc
#print axioms Decidability.M4N2.Heavy.H18.decided
#print axioms Decidability.M4N2.Heavy.H18.code_eq
#print axioms Decidability.M4N2.Heavy.H25.scans
#print axioms Decidability.M4N2.Heavy.H25.decideWith
#print axioms Decidability.M4N2.Heavy.H25.decided_of_termination
