# (4, 2): the A-only sides whose weight bounds diverge (2026-12-28)

The ~212 sides of `../data/4x2-afail-holes.tsv` left after the refine lane
(`4x2-refine.md`): V passes, the run classes of `runcert.py` give a ranked
extent walk, and check A fails because the table's inferred bounds on the
window weight diverge (section 4 there), though sampled real walks rank.
The lever named there is the inference itself.

Scratch (probes) is in the session scratchpad, `lane-bounds/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. The two example sides: the divergence is real [ran, hand]

Probes `deriv2.py`, `pump.py` (the bound inference as a max-plus system over
the final table, Kleene iteration without the clip, the pumping cycle traced
by the largest sub-bound), `realv.py`, `ubd.py` (walk steps on
`pre beta^k suf`, blocks up to 6 cells, k = 2..12: does the weight change grow
with k?).

- `---0LB_0LC1LB_0RD1LA_1RC0LD` R, block `001`, K2 = 2, `win`, K = 3: the
  pumping cycle runs through classes 13 -> 10 -> 7 -> 3 -> 14 -> 13, i.e.
  the word `0 (00111)^k v`, one cut of a weight-1 cell a round, net +1. It
  is real: the visit from C on `0 (00111)^k 01` changes the window weight by
  `k - 3` (simulated, k = 0..5), so 16 cells (k <= 3) were too short to see
  it. The walk step from C on `(00111)^7 01` rewrites the whole word to
  `(01101)^7 001` (+5) and then eats it a cell a step (-1 a step) to
  `(001)^22`, then escapes. `ubd.py` finds 10 families whose step gain grows
  with k (`00111`, `001111`, prefixes `''`, `1`, `11`, from C and D).
  So on this side the bound inference is right and the window weight is the
  wrong measure: a single visit can rewrite an unbounded stretch of the word
  into one with more period breaks. The refine lane's sampled real graph
  (planted blocks `1, 0, 10, 100, 110, 1001, 1101, 1110`) had no `00111`.
- `---0LB_0LC1LC_1RD0LA_1RC0RD` R, block `001`: the pumping is a branching
  derivation (two sub-visits, both growing: the values grow exponentially
  with the rounds), `D:|7 -> C:100|1` from itself plus
  `D:100|1 -> B:001|4`. Real bounds on class 7 up to 16 cells: `D -> B:001|4`
  gains 4 on `1111010100101001 -> 0010000000000001`: visits here erase
  stretches to 0s, and `000` is not a window of `001`, so erasing raises the
  window weight. Again the measure, not the inference.

So "real steps rank, the inference diverges" does not hold on the two
examples the brief names. What both lack is a weight under which visits that
rewrite long stretches do not gain. The extent checker takes any table of
natural weights `wt[class][cell]` (Lean has no clip; bounds are `Option Int`),
and with V' independent of the weights (no `wv`), the table bounds, the walk's
bounds and its potentials are all linear in the weights. So the next probe is
an LP: find weights, bounds and potentials at once, on the run-class DFAs.

