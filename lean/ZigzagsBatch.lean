import Decidability.M4N2.Zigzags.T23

/-!
Root of the Lake target `ZigzagsBatch`: the garbage-eating zigzags of `(4, 2)`, family 6 of
`decidability/targets/4x2-triage.md` (`decidability/targets/4x2-zigzags.md`). No rank takes
them; each is proved by hand, with a stopping set given as a predicate
(`Utmost/Local.lean`'s `machineDecidedBy_of_stop`).
- T23, `1LB---_1LC0RC_0RD0LA_0RC1RB`: a phase between two `1 1` barriers runs through three
  stages (before the first growth, the clean bouncer, the glider), each with a measure that
  falls: the cells below a bound rising lexicographically, the zeros the clean bouncer has left
  to eat, and the glider's distance to the barrier (sections 8 and 9).
The modules are in the repository, under `Decidability/M4N2/Zigzags/`; their theorems are listed
in `decidability/data/4x2-zigzags-proved.tsv`.
-/
