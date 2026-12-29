import Decidability.M4N2.Blocks.T16
import Decidability.M4N2.Blocks.T25
import Decidability.M4N2.Blocks.T26
import Decidability.M4N2.Blocks.T3

/-!
Root of the Lake target `BlocksBatch`: holes of `(4, 2)` from the block bouncers, family 7 of
`docs/STATUS.md` (`decidability/targets/4x2-block-bouncers.md`). Each pass of these machines
rewrites every block of the tape, so no rank exists with only the frontiers exempt; exempting
one transition the bounce runs through gives a rank at once, and a hand proof carries the
exempt configurations to the closed set.
- T26, `1LB---_1RC0RB_1LD1LC_1RB0LA` (`C` on a 0 before a 1 exempt): the cells past the last
  right turn fall until the right side is blank; there a bounce is a map on the gaps between
  the 1s, and past the leading gaps 3 twice the cells plus a term for the first gap falls
  (section 3).
- T25, `1LB---_1RC0LB_1LD0RB_1LA0LC` (`B` on a 0 before a 0 or the blank exempt): the left
  pass from a right turn has a closed form, nested bouncers included, and is total by the
  number of 1s; the cells past the last turn fall until the right side is blank, and there,
  past the leading `0 1`s, three times the cells plus the `1 1` pairs, plus a term for the
  head, falls at every bounce (sections 7 and 8).
- T16, `0LB---_1RC0LC_0RD0RA_1LA1RB` (`D` on a 0 after a 0 or the blank exempt): the left
  sweep mirrors the blocks it crosses and the right pass reads them as tokens; what lies past
  the first two 0s of a left turn shrinks until it is blank, and there a bounce is a map on
  the word past the clean blocks, whose cells, plus 3 when it starts with a 0, fall at every
  bounce that does not halt within two (section 12).
- T3, `---0LB_1RC0LC_1RD1LD_1LA0RB` (`A` on a 1 exempt): the left pass is a counter mod 3 over
  the runs of 1s and the right pass reads the gaps between them; what lies past the first `0 0`
  on the left and the first gap of 3 on the right shrinks when a pass reaches it, and with that
  junk fixed a bounce is a map on runs and gaps (`T3Model`), every orbit of which halts or
  reaches the clean bouncer (sections 14 to 18).
The modules are in the repository, under `Decidability/M4N2/Blocks/`; their theorems are listed
in `decidability/data/4x2-blocks-proved.tsv`.
-/
