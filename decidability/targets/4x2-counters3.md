# (4, 2): three binary counters outside the `hE` group (counters3 lane, 2026-12-29)

Family 4 of `4x2-triage.md`: T10 `0LA1LB_0RC1RB_1LA0RD_0RB---` (A),
T15 `0LB---_1RC0LC_0RD0LA_1LA0RC` (A) and the BCU T21
`1LB---_0RC0LD_0RD1RC_1LA0LB` (N). The aim is a complete ordinary rank (no
exemption, so no `hE`) per machine, by H5's route (`4x2-frontier.md` §5): side
automata that parse the counter's digits, the SAT sweep, then `lplevels.py`'s LP
for the level that counts the value. Batch target `Counters2Batch`, rows in
`../data/4x2-counters3-proved.tsv`.

Marks: [ran], [hand], [read], [lean], [open], [dead]. Scripts in
`../docket4x2/counters3/`.

## Collatz watch

Nothing yet.

## Log

### 0. First reads [ran, hand]

- **T10's hand closed set holds up at larger spans [ran].** `counters3/audit.py`
  (random starts against a pattern file, membership every 16 steps): 5,000
  random starts of span 8 to 120 over `triage/sets/<T10>.evctr2`, 200,000
  steps each: 4,249 halt (slowest 3,739 steps), 751 enter the set (slowest
  384), none open. So the closed set is right; what's missing is the rank.
- **The baseline [ran]:** `utmost rank T10 --closed @evctr2 --sweep` with no
  exemption over the set's own 16x13 sides: 11 levels, 144 class transitions
  left (39 s), all `A1L` (88) and `B0R` (54) at the header turn on garbage.
- **T10's dynamics on any tape [hand].** `A` walks left over 0s; at a 1 at
  `p` it hands `B` to `p-1`. `B` skips right over 1s; on a 0 it hands `C` to
  the next cell. `C` on 0 writes 1 and turns (`A`); on 1 it clears it and `D`
  checks the next cell (1 halts, 0 hands `B` the cell after). So a right sweep
  parses the tape into units `1^a 0 d e`: a B-zone (a run of `a >= 0` ones and
  a separator), a digit cell `d` and a check cell `e`. The sweep clears digits
  while they are 1 and sets the first 0 digit; `e = 1` under a cleared digit
  halts. Coming back, `A` stops at the nearest 1. If the cell before it is
  1 (a *solid* run, `a >= 2`), `B` skips it and the units below it are inert
  for ever. If it is 0 (a *fragile* run, `a = 1`), the 1 is eaten: `C` clears
  it, the parse shifts by one cell, and `C` writes the 1 three cells higher, so
  the fragile run moves up one unit per visit. At the top it is the sentinel
  `101` of `ctr2`; next to a set digit it can make a new solid header `11`.
  The clean counter is header `11` plus units with `a = 0`.
- **The counter level that fits [hand].** Read the left half from the far left
  as the forward parse (B-zone, digit, check), resetting at the second 1 of a
  run (a solid run: everything left of it is dead), with `P = 2^(digit cells
  since the reset)`. Read the right half from the far right as three
  backward values `V_Z, V_D, V_E` (the complement value of the rest if the
  parse is in that state there: `V_Z(1w) = V_Z(w)`, `V_Z(0w) = V_D(w)`,
  `V_D(xw) = (1-x) + 2 V_E(w)`, `V_E(0w) = V_Z(w)`, `V_E(1w) = 0`, all 0 until
  the first 1). Then rem is `P V` during a sweep (cleared digits on the left
  count as set) and `(P-1) + P V` while `A` walks back (they count as unset):
  weak on every clean step, strict by 1 at the digit set, weak through the
  fragile eating if the fragile 1 does not reset the parse. `2 rem + [A]`
  makes the header turn strict as well. Not checked by machine yet.

### 1. T10 by machine: what the LP sees [ran, hand]

- **The pipeline (`counters3/cpipe.py`, `t10.py`).** Side automata are the
  parse of §0 (11 left states, 2 right) times a window of the last cells, fed
  to `utmost rank --sweep` through `UTMOST_RANK_SIDES` (the tool takes the
  product with the closed set's own sides), then an LP for a level over the
  parse features, weak on every live transition and strict on as many of the
  needed ones as it can (Kronecker form, HiGHS; the old `lplevels.build_level`
  ran out of patience at 9 minutes on 2,879 live transitions).
- **No counter level over the parse sides [ran].** Windows 0,0: 27x13 sides,
  16 sweep levels, 162 needed left, the LP makes none strict. Windows 2,3:
  27x28 sides, 25 levels, 494 needed left, none strict, with the `ones`
  features as well (110k variables). Lifting the baseline's 11 levels to the
  fine sides first (`t10lift.py`; they are weak everywhere, so they carry) and
  then the LP: 411 of 994 strict at level 12, then 0 of the remaining 583.
- **Why [ran, hand].** A slack LP (`cpipe.slack_diag`: each live transition
  may fail by a slack, total slack minimised, the targets strict) puts the
  blame on the `A` walk over 0s and on `B0R`/`C1R` steps inside units, the
  steps where the canonical level has to read a coefficient the side features
  can't tell apart. Building the §0 level explicitly as a W per class
  (`t10hand.py`) and checking it with `lplevels.fall` says the same thing
  more directly: on the lifted product it fails on 526 live transitions,
  most of them a `B` or `D` at a cell whose parse unit is not the one the
  machine is in (the eaten fragile 1 shifts the units under the head by a
  cell, and the class sees only the parse, not which alignment is live).
  Rules per class for the misaligned cases (`B` at a parse-`E` cell, `C` at a
  parse-`Z` cell, `D` at a parse-`D` cell, and `P` reset inside a solid run)
  take it from 1,636 failures to 526.
- **The census on real configurations [ran].** `t10phi.py` evaluates the §0
  potential `2 rem + [A]` on real runs. On the clean counter from `A:11[0]`
  it rises only at an overflow (by `2^k - 1`, the new top unit) and is weak
  everywhere else. On 3,000 random starts the rises are the fragile eating
  `A:[1]0^4 1 -> B:[0]1 0^4 1` (1,343), `B1` (513), `B0` (374), overflow `C0`
  at the frontier (358) and `D0` (347).
- **Overflow outside the closed set [ran, hand].** An overflow is a `C0` at
  the right frontier. It happens outside the closed set when a fragile run is
  still in the swept region, and no weak counter level survives it: it is
  why the LP finds nothing strict. Fragile runs don't last (`B:[1]1010010100
  00000000010` enters the set in 48 steps, `B:[1]1010010100001000010` in 32,
  `B:[1]1000000001000000000010` halts in 76; `B:[1]10100101000010` makes a new
  solid header `11` at step 27), so a level above the counter that sees the
  fragile runs (their number, or their position under the top) is the natural
  fix, or a larger closed set that takes in the merge.

### 2. T21, the pair counter [hand, ran]

- **Dynamics [hand].** `A0 1LB, A1 halt, B0 0RC, B1 0LD, C0 0RD, C1 1RC, D0 1LA,
  D1 0LB`. A scan in `C` skips 1s; at a 0 at `x`, `D` looks at `x+1`: a 0
  sets the pair `x, x+1` to `11` and starts a left pass (`A` writes, then
  `B`/`D` alternate, clearing the run of 1s to the left; `B` on a 0 turns
  right). A 1 at `x+1` is *eaten*: `D` clears it, `B` turns at once and the
  scan looks at the next cell, so `0 1^l 0` becomes `0 0^(l-1) 1 1` and the
  0 before the new `11` is the new home (the left pass of the next set stops
  there, so everything below is dead). A left pass over an odd run ends with
  `D` on the 0 below it: `D` writes 1 and `A` goes left (1 halts; 0 writes 1,
  and `B` carries on left), so the home moves down by two.
- **The clean counter, a closed set by hand [ran].** Home a 0, then pairs
  `00`/`11`, least significant next to the home, the top pair always `11`;
  nothing left of the home is ever read.
  `counters3/sets/t21.ctr` (8 patterns, `B:.*[0](11|00)*` and the scan and
  pass states). The rank tool accepts it as closed; `audit.py` with 2,000
  random starts (span 6 to 60, 10^5 steps): 1,018 halt, 980 enter, 2 still
  out at 10^5 steps, both of which enter by 10^6 (a long 1-run on the left
  takes a while to be eaten).
- **The rank over it [ran, open].** Over the set's own 3x5 sides,
  `--sweep` without exemption leaves **17** class transitions (8 levels,
  5 s), against 294 to 836 over the learnt sets. They are the counter's own
  turns on garbage near the left blank (`C0 -> D` before a set, `D0 -> A`,
  `A0 -> B`, `D1 -> B`). Larger shapes (`--shapes 2:1,2:2,3:2,4:2,3:3,4:3`)
  find no more levels; exempting either frontier still leaves 17 / 12.
  Window refinements only split them (2,2: 76; 3,3: 147; 4,4: 382).
- **The parse sides [ran, open].** `counters3/t21.py`: left, the parity of
  the run next to the head and `Pt = 2^floor(r/2) - 1`; right, the top run's
  parity, the cell parity below it, and the complement values `VT`, `VS` of
  the pairs aligned with the top and shifted by one. Sweep over them: 4x15
  sides, 6 levels, 132 needed left, and the LP makes none strict, with the
  `ones` features too. The slack LP (`counters3/diag.py t21 1 1`) puts the
  conflict on the set turns at the left blank themselves
  (`C:[0]01 -> D:[0]001`, `D:[0]001 -> A:[0]1001`, ...): the scan's
  alignment there is set by where the 0s are, not by a pair grid from
  either end, so neither `VT` nor `VS` is the value the scan increments.

### 3. What blocks a counter level, for both [ran, hand]

- **At most one overflow outside the closed set [ran].** `counters3/t10ovf.py`
  (3,000 structured T10 starts: header `11`, units with random fragile and
  solid zones and check cells): every run that halts or enters does so
  after 0 or 1 right-frontier overflows outside the set (2,024 / 187 enter,
  758 / 31 halt), never 2. `counters3/ovf.py` on T21 (400 random starts):
  at most one overflow outside (each counts twice, `C` then `D` on the new
  cells). So the obstacle is a single event per run, not a recurring one.
- **Why [hand].** T21: an overflow outside the set is the scan reaching the
  top with an odd top run (`C:.*0 1^odd [0]`). The odd left pass after it
  leaves the new top pair one cell out of step with the home below; the
  counter below counts, and when its carry reaches the single 0 under the
  top pair the pair is eaten and the home moves next to the top. By then
  the counter is clean, so the next overflow is in the set. T10: an
  overflow outside comes with a fragile run `F` under the sentinel; after
  it all digits are 0, and `F` climbs a unit per carry past it, reaching the
  sentinel's unit (a new solid header there) in fewer than `2^K` increments,
  before the next overflow.
- **What a rank needs, then.** A level above the counter that falls at the
  one bad overflow and never rises outside the set. For T10 the candidate is
  the width above the lowest fragile run, `w`, with the upper counter's value
  `u` below it: an `F` pass not at the top takes `w` down by one; at the top
  `w` stays and `u` goes from `2^w - 1` to `2^(w-1)`. Read per step, `A`
  above a pending `F` has to count `w - 1` (the eat is certain), which is
  what the class can see. For T21 it is the top run's parity, read with the
  eat in progress counted as done. Neither is built yet [open]. A census of
  raw garbage counts (`counters3/t21phi.py`, `census.py`) shows how much the
  per-step reading matters: `2 (odd runs) + (odd gaps)` over the whole tape
  rises on every kind of left move mid-pass, so the potential has to read
  the pass's pending work, as the counter level's mode rule does.

### 4. T21 with the bad overflow absorbed [ran, open]

- **A larger closed set [ran].** `counters3/sets/t21.ctr2` (28 patterns) adds
  to `t21.ctr` the counter whose top pair sits one cell out of step
  (`B:.*[0](11|00)*011` and its scan and pass states), the eat that turns it
  clean (`C:.*0(11)*[0]11` and four more), and the path from an odd-run
  overflow with `000` under the run into it (`C:.*0001(11)*[0]`, ...,
  `A:.*0[0]10(00)*11`). The rank tool accepts it as closed.
- **What is left [ran].** `ovf.py` over it: of 400 random starts, 7 that
  enter and 32 that halt still overflow outside the set once (the odd-run
  overflows whose left pass carries on into the dead region, `1` or `11`
  under the `00`). The sweep over its own 10x9 sides leaves 47, and every one
  of them has the same right state (example right half `001`: pairs under an
  odd top run, the top `1` paired with a blank). They are the counter's
  turns (`C0 -> D`, `D0 -> A`, `A0 -> B`, `D1 -> B`) under an odd top run, so
  what is missing is a counter level for the pairs below the garbage, with
  `2^i` weights, which the SAT shapes can't hold and which the LP over
  `counters3/t21b.py`'s features (complement values in both alignments,
  reset at a `01`/`10` pair) did not find either (10x24 sides, 228 needed
  left, none strict). Larger SAT shapes (`2:4,3:4,4:2`, 8x10^7 conflicts)
  find nothing more. The slack LP (`diag.py t21b 1 1`) blames the sets at
  the left blank (`D:[0]001 -> A:[0]1001`, `C:[0]001 -> D:[0]0001`) and,
  among the non-targets, the start of a left pass (`A:11[0]101011 ->
  B:1[1]1010011`) and `B0 -> C` after a turn (`B:1[0]001 -> C:10[0]1001`):
  the class of `B` on a 0 can't tell whether the 1s to its left belong to
  the counter.
- **Next, I think:** build the T21 level by hand, as `t10hand.py` does for
  T10 (an explicit W per class, checked with `lplevels.fall`), with the mode
  bit on `B` reading a 0 counted as scan mode (the turns are `D -> B` and
  `A -> B` onto that 0), the counter read from the head's run parity and the
  reset features, and the top-run parity as the level above it. `census.py`
  checks a potential on real runs before any of that is encoded.

### 5. T15 [read]

- **The clean cycle [ran].** From `B:1[0]`: a header `1`, digit cells at
  every second cell after it (least significant at the right), and an engine
  of about six cells at the right end (`1000000000100000[0]1`: value 1;
  `...10100000[0]1`: value 3). An increment without carry is a 28-step
  engine cycle; a carry runs left in `C`/`D`, two cells per four steps,
  leaving `(01)*` behind it, and an overflow moves the header two cells left
  and sweeps the `(01)*` back to 0s (`B:[0]01010101010101001` at step 1059,
  `D:1000000000000000[0]1` at 1075). No hand closed set or rank work yet
  [open]; by analogy with T21, a hand set over few side states is the first
  thing to try, since the learnt set's 117x69 sides split the counter's
  turns into thousands of classes.
