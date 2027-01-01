import Decidability.M4N2.Zigzags.T13
import Decidability.M4N2.Zigzags.T14.Decided
import Decidability.M4N2.Zigzags.T22
import Decidability.M4N2.Zigzags.T23

/-!
Root of the Lake target `ZigzagsBatch`: zigzags and the drifting bouncer of `(4, 2)`, families 6 and 3 of
`decidability/targets/4x2-triage.md` (`decidability/targets/4x2-zigzags.md`). Each proof uses a
stopping set given as a predicate
(`Utmost/Local.lean`'s `machineDecidedBy_of_stop`).
- T23, `1LB---_1LC0RC_0RD0LA_0RC1RB`: a phase between two `1 1` barriers runs through three
  stages (before the first growth, the clean bouncer, the glider), each with a measure that
  falls: the cells below a bound rising lexicographically, the zeros the clean bouncer has left
  to eat, and the glider's distance to the barrier (sections 8 and 9).
- T22, `1LB---_1LC0RC_0RD0LA_0RB1RB`: the same first stage; from the first growth on, a round
  takes the run from a clean configuration to another without reading past its first turn, so
  the cells beyond it shrink each round; a break leaves a wall of tokens on the right that the
  next cycles move back to the left one at a time, in two modes (section 11).
- T13, `0LB---_0LC0RD_1LD1LB_1RB1LA`: a cycle (left sweep, turn, right sweep) moves the walls
  between the head's two sides; a weighted wall count never rises and falls at the sea edge, and
  the walls read as a binary number fall otherwise, so the pair falls from one cycle to the next
  until the interior is empty (sections 13 to 18).
- T14, `0LB---_0RC0LC_1LA0RD_0RB1RD`: stripping 1000 blocks at the right frontier leaves a
  word which shrinks or reaches a stopping case. A repeating 01111 marker witnesses the
  drifting bouncer (section 19).
T22 and T23 share `Zigzags/T22T23.lean` (the table with `D0` as a parameter, the stopping set,
the left sweep and the list algebra).
The modules are in the repository, under `Decidability/M4N2/Zigzags/`; their theorems are listed
in `decidability/data/4x2-zigzags-proved.tsv`.
-/

#print axioms Decidability.M4N2.Zigzags.T14.Scan.sound
#print axioms Decidability.M4N2.Zigzags.T14.wall_step
#print axioms Decidability.M4N2.Zigzags.T14.perpetual_sound
#print axioms Decidability.M4N2.Zigzags.T14.good
#print axioms Decidability.M4N2.Zigzags.T14.frontier
#print axioms Decidability.M4N2.Zigzags.T14.code_eq
#print axioms Decidability.M4N2.Zigzags.T14.decider
#print axioms Decidability.M4N2.Zigzags.T14.decided
