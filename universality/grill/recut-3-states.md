# Recutting ais523's `(2, 14)` machine for three states

Started 2026-12-25. Goal: a standard universal machine with three states and
at most eight symbols that simulates Grill Tag (or a superset: `a vd vt`,
cyclic tag). Scripts: `universality/scripts/grill/recut-3/`.

Status line (kept current): **no machine yet.** The first attempt was
stopped by the coordinator on 2026-12-25 at 18:13, by method and not by a
finding: after section 0 it spent 95 minutes in four stretches of thought
without one tool call, and none of that reached this file. A second attempt
was started the same evening; its log begins at section 1.

Marks: **[ran]** a short simulation was run, **[hand]** argued by hand,
**[open]** not settled.

## 0. The entry budget of the original

`(2, 14)` uses 26 entries: 6 on the register (`e p P q`), 20 on the word
(`_ o < > i I a A x X`). `(3, 8)` has 24 entries, one of which must be the
halt, so 23 instructions at most.

Log of designs follows, newest last.
