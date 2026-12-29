import Decidability.M4N2.Blocks.T26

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
The modules are in the repository, under `Decidability/M4N2/Blocks/`; their theorems are listed
in `decidability/data/4x2-blocks-proved.tsv`.
-/
