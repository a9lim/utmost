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
