Tools of the crawlers2 lane (`../../targets/4x2-crawlers2.md`). C files build with `cc -O2`.

- `over.c` SPEC L0 L1 LIM: largest overshoot past the word, halting runs only, every word of
  lengths L0..L1 from every state and head position.
- `climb.c` SPEC L SIDE RESTARTS LIM SEED: hill-climbs words for the largest overshoot of a
  halting run (SIDE 1 right, 0 left).
- `grow.c`, `exc.c`: growth events of halting runs; `exc.c` counts halting runs by growth
  events and the farthest the head goes left between two growths.
- `trace.py` (`parse`), `gtrace.py` SPEC WORD STATE POS: the growth events of one run.
- `famcheck.py` SPEC: for each move onto a fresh cell, learns a closed set with
  `utmost closed --search` and asks whether it contains the whole fresh family;
  `famsurvey.py` runs it over the holes (`famsurvey.out`). `fam.py` the same for a family
  given as head context plus `*`.
- `T18.zl`: T18's left closed set ("no `11` on the left") as `utmost rank --closed` patterns.
- `graded.py` SPEC K B: growth levels over windows of K cells with an exact "blank beyond"
  flag; a special case of `Utmost/Span.lean` with unit weights.
- `margin.py`: one-sided margin words under every entering state.
- `mb.py` SPEC B: the machine that counts fresh visits (blank 0 told from a written blank 2)
  and halts only after B + 1 of them; too large for `utmost closed`.
- `cpass18.py` K: T18's C pass through a processed stretch `(1|110)^k 11`.
