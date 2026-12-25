# The `(4, 2)` docket: what the certificate search leaves of a sample of the core

Started 2026-12-25. Companion to [`4x2-structure.md`](4x2-structure.md)
(section 21) and modelled on [`2x3-docket.md`](2x3-docket.md).

The core of `(4, 2)` is 114,161 strongly connected machines. A random
sample of 4,000 of them was put to `utmost rank` at 30 s a machine: 3,859
got a closed set and a rank, and 141 did not
(`../data/4x2-core-sample4000-no-certificate.tsv`: 109 timed out, 30 have a
closed set and no rank, 2 have no closed set). This file is the record of
those 141: which have a certificate after all and how it was found, what
the others do, and what kind of proof each kind needs.

Marks:

- **kernel**: emitted as a Lean module (`docket --lean`) and passed
  `decide +kernel`, with `#print axioms` showing `propext` and `Quot.sound`.
- **rust**: checked by `Mitm::check` and `rank::check`, the Rust mirrors of
  the Lean checkers (`utmost rank 4 2 --from … --certs … --no-search`).
- **run**: checked by running the machine, over the range stated.
- **hand**: an argument by hand, not checked by a program.
- **guess**: believed, not checked.

Files: certificates in `../data/4x2-certs-docket.txt`; scripts and run
records in `../docket4x2/`.

## Log

Findings are appended here as they come, newest last; the summary at the
end of the file is rewritten from them.

- The 141 split as 109 `timeout`, 30 `no-rank`, 2 `no-closed-set`. Of the
  30 `no-rank`, 24 have a closed set with one state a side and 14
  transitions: the search took the *empty* set (every start up to span 6
  halts) and the rank has nothing to condition on but the machine state and
  the head symbol. This is the situation of the `(2, 3)` docket.
- **The 30 `no-rank` machines, menu of single labellings** (`docket --menu`
  through `../docket4x2/menu.py`, 100 s a machine, one thread): 24 get a
  rank, each over the default closed set refined by one menu automaton
  (rust: `utmost rank 4 2 --from … --certs … --no-search` reads and checks
  all 24). By labelling: one cell on the right 14, one cell on the left 3,
  one cell on both 1, two cells on the right 1, two on both 2, and one each
  of `r1` (parity of the run of ones at the head, right), `p1` (parity of
  the run of blanks at the head, right) and `has1` (whether the right
  half-tape is blank). Three get no rank from the menu and three do not
  finish it in 100 s. Slowest halts by span are in
  `../docket4x2/triage/stuck.growth.tsv`: of the 30, 26 grow linearly or
  quadratically and two double every two cells
  (`---0LB_0RC1LA_1RD0RD_1LB1RD`, `0LB---_0RC0LA_0RD1LA_1LB1RC`: pair
  counters, settled by `r1` and by one cell on the right).
- **The 109 timeouts at 120 s** (`../docket4x2/triage.py`, three threads,
  batches of 12): in the first three batches 12 of 36 get a certificate from
  the default search and nearly all the rest come back as `no-rank`, not
  `timeout`. So the 30 s limit hid the reason: most of the 109 are stuck in
  the same way as the 30, on a closed set too coarse for a rank.
- **`0LB---_1RC1RB_1LD0RC_1LA1LC` (no closed set), first reading (hand,
  with traces).** `B` runs right over ones and `C` runs right erasing ones;
  each writes a one on the blank that ends its run. The return fills four
  cells every six steps (`D0 A0 B0 C0 D1 C0`). Two ways of not halting show
  among the starts of span 6 (run: `../docket4x2/fates.py`, 250 of 512 not
  halted after 3,000 steps): a cycler on a blank left half-tape,
  `C:[0] x → C:[0] 1111 x` in six steps for any `x`; and a traveller,
  `A: u 1 [0] 1^j 0 v → A: u 1 1 [0] 1^j v` when `j ≡ 2 (mod 4)`, which eats
  blanks of `v` and merges with the next run of ones it meets. For other
  `j` the fill ends by a halt (`j ≡ 1`) or by `C` erasing leftward into
  `u`. So the set turns on run lengths modulo 4, which no candidate of the
  search follows. Not finished.
