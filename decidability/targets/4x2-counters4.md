# (4, 2): T21, T10, T15 (counters4 lane, 2026-12-29)

Continues `4x2-counters3.md` on the binary counters T21 `1LB---_0RC0LD_0RD1RC_1LA0LB` (N),
T10 `0LA1LB_0RC1RB_1LA0RD_0RB---` (A) and T15 `0LB---_1RC0LC_0RD0LA_1LA0RC` (A). Scripts in
`../docket4x2/counters4/`. Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing.

## Log

### 1. T21 at the macro level: a potential over B0 moments [hand, ran]

- **Macro steps.** Call a configuration with `B` reading 0 a *B0 moment* and the head *home*;
  `u` is the tape right of home up to the last 1. Parse `u` into pairs from home: the counter
  region is the longest prefix of aligned `00`/`11` pairs, `G` the rest. Between B0 moments
  the machine does one of: an increment (home fixed, only the counter region changes); an
  eat step (`G` starts `01`: `0 1^l 0 -> 0^l 1 1`, done one cell at a time, home +1 each
  time, the new home just below the new `11`); an odd pass (`G` starts `10 0`: the set at
  `G[1..2]` and a left pass over the odd run below it, ending two or more cells below home,
  possibly deep into the junk left of home, `L`); the bad overflow is the odd pass with
  `G = 1` at the top. Increments keep `G`; everything else is a `G`-event.
- **`L` matters only through the pass type.** The odd pass ends at `h-2` (type a), past an
  even run of `L` (b, alignment kept) or past an odd run (c, alignment flipped, a new
  misaligned block `0 1 1` appears below `G`), recursively, or halts. Type c is rare (163 of
  ~16,000 events over 5,000 random starts) but real.
- **The potential `lam` (with lookahead on pending eats).** Parse `u` left to right from home:
  skip aligned pairs; at a `01` pair read the eat token `0 1^l 0`, count 1, and go on from the
  next cell *with the alignment reset there* (the post-eat grid); at a `10` pair stop and add
  the cells left to the top plus `c`. So `lam = #eat tokens before the first 10 + [10 reached]
  (|tail| + c)`. It does not look at `L`. By hand: increments keep it; eat steps keep it
  (the in-eat word `0 1^k 0 w` has the same value) and the last step drops it; the odd pass
  `100w' -> 011w'` drops it by at least 3 + c - 1 whatever the pass type, since every pass
  type leaves a pending eat whose post-eat word is a suffix of `w'`; eat (ii) `10 1^k 0 w`
  drops it; the bad overflow `1 -> 011` drops it from `1 + c` to 1.
- **The macro check [ran].** `counters4/t21phi.py`: at every B0 moment of 3,000 random starts
  (state, span 4-40, head anywhere) the triple `(lam, |u|, Cv)` (`|u|` cells from home to the
  top; `Cv` the counter region's complement value `sum (1-d_i) 2^i`) falls strictly in lex
  order from one B0 moment to the next, until the run halts (1,356) or enters the clean
  counter (1,644). With `c = 1` four steps tie on `lam` and rise in `|u|` (deep type-c passes
  after a bad overflow); with `c = 2`, 3, 4 none. So a rank exists at the macro level:
  `lam` pays for every event, `|u|` for each eat step, `Cv` for each increment.
- **What a per-step rank needs [hand].** Scan mode (`B0`, `C`) carries the current B0
  moment's triple, pass mode (`D`, `A`, `B1`) the next one's, then a mode bit (pass 1, scan
  0) and, in pass mode, the distance to the pass's end (strict on left frontier steps). Every
  turn is then strict: `C0 -> D` by the macro fall, the pass end by the mode bit. Per class:
  `lam` and `Cv` are rational in the right half (a weighted automaton reading from the far
  end carries the value for each parse phase; the left half's trailing-run parity picks the
  phase), `|u|` and `Cv` need the trailing run's length and `2^J` from the left, and in an
  odd pass the post-pass values depend on the pass type, a regular property of the left
  half (the outcome of a pass arriving from the right, computed left to right).

### 2. T21 closed: an ordinary rank over run-parsing sides [ran, lean]

- **The coordinator's suggestion, tried first [ran].** `decidability/docket4x2/runsides.py`
  (the easy lane's run-length sides, `4x2-easy.md` §4–5) with the hand closed set
  `counters3/sets/t21.ctr` in place of evtc's: with its default sides (left: 0-runs 1, 2, 3,
  even, odd and 1-runs one class; right: 0-runs one class and 1-runs 1, 2, 3, even, odd)
  `--sweep` finds a **complete ordinary rank, nothing exempt: 16 levels, 9 x 16 sides,
  2.9 s**. Over `t21.ctr2` with `0=1.2,1=1.2` on both sides another one (19 levels, 4.5 s).
  The other pairs tried leave 46 to 228 class transitions (`1.2` on both sides over `ctr`;
  `2.2`, `3.2` both sides; the default pair over `ctr2`; the mirrored default).
- **In Lean [lean].** `lean/Decidability/M4N2/Counters/T21.lean`: the emitted block (the
  command is in the module's header; it reproduces byte for byte through
  `runsides.py --closed ... --lean`), `decider`, `code_eq : machine.code = 4113703607` by
  `decide +kernel` (the code in `4x2-holes.tsv`), `decided` for `TM.ofCode 4 2 4113703607`.
  Root `lean/Counters3Batch.lean`, `lean_lib` at the end of `lakefile.toml`, row in
  `../data/4x2-counters3-proved.tsv`. `lockf -k .git/heavy-build.lock lake build
  Counters3Batch`: 13 jobs, 15 s wall, 2.3 GB peak resident; `T21.decided` on
  `[propext, Quot.sound]`.
- So the macro potential of §1 was not needed by the tool, though it says why a rank exists.
  What the 16 levels read is in §3 once I've looked.

### 3. T10: run-length and token sides over evctr2 do not rank [ran]

- Closed set `triage/sets/0LA1LB_0RC1RB_1LA0RD_0RB---.evctr2` (37 patterns).
- `runsides.py` grids, 150 s each: 36 pairs with mod-2 tails (best 222 class transitions
  left, `L 0=1.1,1=2.2 R 0=0.1,1=3.2`); 36 pairs with mod-3 tails, since the clean
  counter's digits sit every 3 cells (best **126 left**, `L 0=2.3,1=2.2 R 0=0.3,1=2.1`).
- `UTMOST_RANK_DUMP` on the best pair: the leftovers are almost all one family,
  `A:...[1]0^j 11` for j = 1, 2, 3 (14 each at the shortest left) and `B:...[0]0^j 11`, over
  many lefts. So the residue sits where the head comes back onto the 11 at the right end.
- Token sides (`tokens.py` automata, `counters4/tokclosed.py`) over the same set: 577 left
  at K=E=2, worse at larger K; K=3 runs out of time.

### 4. T15: a hand closed set of three families [hand, ran]

`counters4/sets/t15.ctr`. The machine is a binary counter built leftward from a header 1
with digits at even offsets and an engine of seven cells at the right end E; nothing right of
E is ever read, so every counter pattern ends `.*`.

- **Clean family** (by hand, 36 patterns): the 28-step engine dance from
  `B:1(00|01)*000[0]011`, the carry two cells per four steps over digits 1, the carry
  through the header (overflow, the header moves two cells left), the sweep right clearing
  the carried digits.
- **A translated cycler** (6 patterns, `A:.*00[0]1` and its five successors): a mover going
  right two cells per six steps, writing 1s at alternate cells. 119 of 800 random starts
  escape this way, so it is a family of its own, not a counter.
- **The k = 1 engine** (generated, `counters4/fix15.py`): random starts also land in a
  counter whose engine is `[0]0 1 0 0 1` (B at E-5) in place of `[0]0 1 1` (B at E-3).
  It is the clean cycle with the cell E-5 held at 1: the first six steps write 1 at E-5
  and leave the clean P0 shape at E-3, the dance then reads E-5 = 1 and carries, and the
  sweep ends back on `0 1 0 0 1`. Engines `0 1 (00)^k 1` with k >= 2 lose one 00 per six
  steps and fall into k = 1, so they are transient. The patterns were generated from runs
  from `P0(1)` with every counter of up to six digits, abstracted (left `1(00|01)*` and the
  cell before the head, pairs parsed only up to E-7; right exact to E with 01/10 runs
  compressed), and then grown to a fixpoint of a randomized one-step closure check (seven
  rounds, 145 patterns in all). `utmost rank` accepts the union as closed.
- **Audit [ran].** `counters4/classify.py` (random starts of span 6 to 50, membership every
  64 steps, runs off a 2^16-cell tape counted apart): over the three families, 150 starts of
  100,000 steps all halt or enter. Before the k = 1 family was added, 31 of 800 stayed open
  (all the k = 1 engine) and 119 escaped (all the cycler).

### 5. T15: ranks over the closed set stop at 125 [ran, open]

- `runsides.py` over `counters4/sets/t15.ctr`, 48 side pairs, 150 s each: the best leave
  **125** class transitions (`L 0=1.2,1=1.2` or `0=3.2,1=0.1` with `R 0=3.2,1=0.1` or
  `0=1.2,1=1.2`, and several others give exactly 125, so the left side is not what limits).
  The plain sweep leaves 169; `--refine 'A:.*1(0.)*[.].*'` 133; a parity refine changes
  nothing (the set already tracks parity). More budget (`--conflicts 5e7 --all-conflicts 2e6`,
  shapes up to 4:2, 500 s) stops at the same level 23 with the same 125.
- **What is left [ran, hand].** Every leftover has junk at the left end of the counter: lefts
  `11`, `1100`, `110000`, `1001` (a 1 on an odd cell or an even 0-run), mostly `C0 R` (57),
  `A0 L` (33), `D1 R` (22), `B1 L` (12). The junk-prefixed counters are the reason a rank is
  hard here: `Y 1(00|01)*` plus an engine counts as the clean counter does until the carry
  reaches the header, and then it halts or enters depending on Y
  (`counters4/junkovf.py`: with two digits, of the 31 Y up to five cells starting with 1, 17
  enter and 14 halt; `Y = 1`, `10`, `100`, `1000`, `101` enter for every counter of up to six
  digits and both engines). `Y = 11` halts three steps into its overflow
  (`B:.*11[1]0101(01)*001 -> C -> A` on a 1). So a halting run can count for 2^n increments
  outside any closed set first, and the rank needs a level that reads the counter's value
  after the last break in the pair structure (a dim-2 or dim-3 doubling form that resets at a
  break, reading carried digits as already cleared during the carry and sweep). The sweep's
  shapes have room for that form; they don't find it over these sides.
- **Tried and not useful.** Token sides (`tokens.py` automata, `counters4/tokclosed.py`):
  775 left at K = E = 2, more at larger K. Adding the `11`-header copy of the counter family
  (`counters4/fix15b.py ... pre`): its growth meets halting patterns at once (short counters
  whose engine overlaps the header), so the family isn't closed as a whole.

### 6. T10's leftovers [ran]

- Over the best pair the 126 are all `A1 L` (90) and `B0 R` (36), every one with the right
  half `0^j 11` and j = 1, 2, 3 (`A:...[1]0^j11`, `B:...[0]0^j11`), none in the closed set:
  short transients (`A:1[1]011` halts in 5, `A:1[1]00011` enters in 12,
  `B:110001000[0]011` halts in 54). With 0-runs read mod 3 on the right, j = 0 and j = 3
  fall in one class, so `B0 R` over `0^j 11` cycles through three right classes. Remembering
  the far end's first four cells as well (`counters4/prefsides.py`, 10 x 56 sides) makes it
  worse (1,495). This matches `4x2-counters3.md` §3: what T10 lacks is the level for the one
  bad overflow, which these sides don't carry.

## Open

- T15 and T10 want a hand-built counter level (`counters3/t10hand.py`'s route, an explicit W
  per class checked with `lplevels.fall`) over these closed sets: for T15, the value after the
  last break in the pairs; for T10, `counters3` §3's width above the lowest fragile run.

## counters5 lane (2026-12-29): T15, then T10

Scripts in `../docket4x2/counters5/`.

### 1. T15 as a four-rule machine [hand]

Folding `A` into the turns (`A` is only ever entered moving left, and on a 1 it halts, on a 0
it hands `B` the next cell left), T15 is

- `B` at `x`: 0 sets `x` and `C` reads `x+1`; 1 clears `x` and `C` reads `x-1`;
- `C` at `y`: 0, `D` reads `y+1`; 1 clears `y`, then `y-1` = 1 halts, else `B` at `y-2`;
- `D` at `y`: 1 clears `y`, `C` reads `y+1`; 0 sets `y`, then `y-1` = 1 halts, else `B` at `y-2`.

So a left pass in `B` skips `0 1` pairs (`B` on the 1, 4 steps, nothing changes), clears a
`0 1 1` (`B` on the last 1) and lands three cells left with its parity flipped, halts on
`1 1 1`; `B` on a 0 with `0 0` after it rewrites them `1 0 1` and carries on left, with `0 1`
after it starts a right sweep (`C` on 0s, `D` on 1s, clearing `(0 1)*`), and with a 1 after it
halts. A sweep ends where `C` reads a 1, and slips at `D` on a 0 (it leaves a 1 two cells back
and goes on one cell further with its parity flipped). The clean counter: digits at every
second cell left of the engine, least significant at `E-7`, the cells `E-5`, `E-3` scratch;
the carry is the left pass over `0 1` pairs, the set is `B` on a 0 digit, the sweep clears the
trail and slips at `E-1` (that slip is the `B0` moment at `E-3`).

**A junk counter's break [hand, ran].** With a 1 on a gap cell `b` left of the digits (the
break), the carry that finds every digit above it set clears `b, b+1` and goes on left in `Y`
on the other grid (or halts at once if `b-1` is a 1). When that carry sets a digit and sweeps
back, the sweep slips at `b+2` and the engine is rebuilt at `E' = b+3`: from there it is
exactly the clean carry phase of a counter whose digits are `Y` read on the new grid, with the
old counter frozen right of `E'` (`B:110001000[0]011`: break at 0, new engine at 3, step 109).
So the engine only moves left, once per break, and between breaks the counter counts `2^k`
times with `k` the digits between the break and the engine: what a rank has to pay with a
level that reads the complement of those digits, reset at the last gap 1.

### 2. T15: parse sides and an LP counter level, first tries [ran]

`counters5/t15lp.py`: side automata of my own, given to the sweep through `UTMOST_RANK_SIDES`
over `counters4/sets/t15.ctr`, then levels by an LP over weighted features on them
(`counters5/lpneed.py`: `lplevels.build_level` asking strictness only where `rank::sweep_ok`
does not allow a frontier finish, and `rank::frontier_level` ported to end the list).

- **Left:** a window of the last `wl` cells, the parity of the next cell to leave it counted
  from the first 1, and over the cells that have left it, per parity `p`, `c_p` (complement
  of the `p`-cells as binary digits since the last 1 of the other parity, the break) and
  `f_p = 2^(their number) - 1`. The window delays the reset: the dance puts a 1 on the gap
  cell `E-2` for three steps, and an undelayed reset there would lose the digits.
- **Right:** a window and a parse of the rest: junk, or the alternating run after the last
  `0 0` (`E-1, E-2`), with `e = 2^j - 1` for its 1s after the first two (the scratch cells
  `E-3`, `E-5`), so `j` is the trail's digits during a carry or a sweep. The level meant is
  `comp(v)·K + δ` with, mid-carry, `comp(v) = (2c + 1 - s)(e + 1)` and mid-sweep
  `c(e + 1) + e` (carried digits read as already cleared), all nonnegative forms.
- **Alone the parse sides are worse for the sweep** (`wl = wr = 2`: 42 levels, 1,087 needed
  left, against 125 over run-length sides) and the LP over the features found a level strict
  on 9 of them.
- **On real runs** (`counters5/diag15.py`, `realtr.py`: the live class transitions that
  junk-counter starts take): one junk counter alone ranks (68 of 68, 76 of 76 strict over a
  long run); a junk counter with the clean engine together with one with the `k = 1` engine
  `[0]01001` gets 0 of 140 at `wl = 2` and 182 of 182 at `wl = 4` (the `k = 1` engine's
  scratch cells differ, and a 2-cell window merges its dance with the clean one's). Over 300
  random junk starts at `wl = 4` only 141 of 1,028: the break events, where the counter
  restarts on the new grid, raise the complement, so on real runs the counter level needs a
  level above it that falls at a break.

### 3. T15: what the counter level has to see [ran]

- **The engine has two dances.** A carry arrives at `E-5` with `E-3` either 0 (the dance of
  `B:...000[0]011`: `B` sets `E-5`, `D` sets `E-3`, `B` clears `E-5` and the carry goes on:
  the `1 0 1` rewrite) or 1 (the dance of `B:...0[0]01001`: `B` on `E-5` starts a sweep that
  clears `E-3` and slips at `E-1`). Both are the same counter, and during the carry and the
  sweep the engine's cells on the digit grid hold different 1s (`E-5, E-3` against `E-5`),
  far from the head. A level of the form `comp · 2^(trail)` that reads the trail as a run of
  1s on the digit grid counts those engine 1s too, by a factor 4 in one dance and 2 in the
  other, and a class that cannot see the engine cannot use one formula for both: with the
  run-length sides (24 x 22 classes) a junk counter in each dance ranks alone (2 levels), the
  two together do not (0 of 51 needed).
- **Right features that see the engine** (`swaplp.py`, `rfeats2`): per parity, `2^m - 1` with
  `m` the 1s read since the last run of at least two 0s ended, kept apart by the kind of run
  (exactly two 0s, the `E-2 E-1` of the first dance; three or more, the second's), with
  indicators of the kind. A temporary clear of the head's neighbour (the `L1` skip clears and
  resets a digit) does not reset them. **Left:** per parity the complement of the digits
  since the last 1 off the grid (the break), and the sum of the complements of the segments
  beyond it (`S_q`: the next segment's grid is the break's parity), which pays for a break:
  the counts left in later epochs are already in the level.
- With them **all the real class transitions of 200 random junk counters**, followed 4,000
  steps through their breaks, rank in two LP levels (`prebreak.py --feats swap2 --through`).
- **But not the class graph.** Over the 125 needed transitions the sweep leaves, no level is
  strict on any, and adding the real transitions of 400 random short configurations (runs
  that settle within 256 steps) already brings it to 5 of 104 (`farkas2.py` prints the Farkas
  certificate: a combination of real transitions of many runs through the same few classes).
  `pump.py` finds no single run that returns to a class with all its features grown, so the
  obstruction is the merging of classes, not a run the features cannot pay for.

### 4. T15 decided [ran, lean]

**The fix was a three-cell window on the left.** What merged the junk counters with transients
(`culprits.py`: one random configuration whose real transitions, added to the junk counters',
leave no rank) was a dance run on a tape that is no counter, `D:010001101000101110[1]0010100101`:
the clean dance on the right junk `110100101`, then a carry into `0 1 1 1` that halts 18 steps
in. With run-length sides its classes are the counters' (the left's run in progress does not
see that the cells next to the engine are wrong), and the Farkas certificate (`why.py`) is a
class cycle through its dance and a junk counter's carry. The last three cells of the left
half separate it.

**The certificate** (`counters5/t15rank.py`, which rebuilds
`../data/4x2-counters4-certs.txt` bit for bit in about two minutes on one thread):

- the closed set is the hand set `counters4/sets/t15.ctr` (145 patterns);
- side automata: left, the run in progress (`0=1.2,1=1.2`) times the last three cells; right,
  the run in progress (`0=3.2,1=0.1`) times the trail parse (`psides.trail_auto`: whether every
  1 since the last run of two or more 0s is on one parity); 28 x 40 states after the product
  with the closed set's own;
- `utmost rank --sweep` (one thread) finds 19 levels in 17 s and leaves 257 needed
  transitions;
- the LP over the counter features of §3 (`swaplp.py`, no delayed copies) makes one level of
  dimension 7 (left `1, cc, co, fc, fo, Sc, So`; right `1, A2, E2c, E2o, A3, E3c, E3o`;
  entries up to 168) strict on 251 of them, a second of dimension 3 the last 6, and the
  sweep's frontier level ends the list: 22 levels, `lplevels.check` and the Rust check
  (`utmost rank 4 2 --certs ... --no-search`: "closed set and rank, both checked: 1") pass.

A window of four cells also ranks (58 levels, 1.6 MB); three is smaller (1.1 MB).

**In Lean [lean].** Lake target `Counters4Batch` (`lean/Counters4Batch.lean`), its modules
`Generated.M4N2Counters4.Split842265517*` written by `utmost rank 4 2 --certs
../data/4x2-counters4-certs.txt --split-out ../data/4x2-counters4-proved.tsv --lean
Generated.M4N2Counters4 --lean-root lean` (the command is in the root's docstring). The
certificate's `machine` is `TM.ofCode 4 2 842265517`, the code `4x2-holes.tsv` gives T15, and
the root checks it against the table itself (`t15_code : t15.code = 842265517` by
`decide +kernel`, and `t15_decided` for the literal table). `lake build Counters4Batch` from an
empty `.lake` on the Mac, under `lockf -k .git/heavy-build.lock`: 19 jobs, 528 s wall (480 s
of it elaborating `Data.lean`, the 1.1 MB certificate; the two rank pieces 36 s and 38 s in
the kernel), 3.0 GB resident at most. `#print axioms` on both theorems: `[propext,
Quot.sound]`.

### 5. T10 by T15's route: not yet [ran, open]

`counters5/t10lp.py` runs the same pipeline on T10 (`0LA1LB_0RC1RB_1LA0RD_0RB---`): the
unit parse of `counters3/t10.py` times windows of the last cells on each side, the sweep over
`triage/sets/<T10>.evctr2`, then LP levels over `t10.py`'s features (`Pt`, `L`; `VZ, VD, VE`).
Windows 3/3: 30 x 30 classes, 21 sweep levels, 546 needed left, and no LP level is strict on
any, with or without `ext`/`ones` or the fragile counts below; windows 5/5 (65 x 63, 27 sweep
levels, 2,568 needed left) the same.

- **Here even single real runs don't rank** (`t10real.py`, `t10single.py`): over the real
  transitions of 300 structured starts (`counters3/t10ovf.py`'s: header `11`, units with random
  fragile and solid zones and check cells) the LP makes 8 of 172 strict, and 4 of 40 starts
  fail alone, `B:[1]100001010101000000010000101` the smallest. So for T10 the features are
  short, before any merging of classes.
- **What that run does [ran].** A fragile 1 rides: the walk-back stops on it, the eat clears it
  and the sweep sets the cell two higher, which the next walk-back eats again, so the 1 climbs
  two cells per round of about 8 steps and clears what it passes. Below the lowest fragile 1
  the counter counts as a clean one; its overflow starts the ride. The ride ends at the top in
  the sentinel `101`, in a new solid header, or, as here at step 207, in the translated cycler
  `...0[1]01` of the closed set's first eight patterns.
- **The features miss the fragile 1s** (`t10pump.py`): the run visits one class at steps 30
  and 175 with every feature equal; in between, the fragile 1 at cell 8 has been absorbed.
  Counting fragile zones (`t10lp.py` `lrules2`/`rrules2`: `nf` on the left, `NZ, NZ1, NZs, ND,
  NE` ahead in each alignment on the right) removes the witness but not the failure (25 of the
  run's 141 transitions stay strict-less; `t10why.py` prints the Farkas certificate, which
  runs through the opening, a ride and the long walk-backs at once).
- **What a T10 level needs, I think:** the counter's complement only below the lowest fragile
  1 (the digits above it are rewritten by the ride), a level above it for the ride itself (the
  riding 1's distance to the top, two cells a round), and one above that which falls when a
  fragile 1 is absorbed (their number), each read in the alignment the head is in. That is
  three counter-like quantities with resets at the lowest fragile 1, more than the parse
  features hold.

## counters6 lane (2026-12-29): T10 by a closed form of the climb

Scripts in `../docket4x2/counters6/`.

### 1. T10 in units, and what one zone does [hand, ran]

- **Walls.** A `11` is never cleared except by halting: `C` clears a cell only after `B` read a
  0 just left of it, and clearing the first 1 of a `11` puts `D` on the second. `A` stops at the
  first 1 it meets, so once the head is right of a `11` nothing left of its first cell is read
  again. Call the rightmost such run the wall.
- **Units.** From the wall, `B`'s sweep parses the tape (totally) into units `z 0 d e`: `z` a
  maximal run of 1s (empty, a lone 1 = a *zone*, or two or more = a wall to be), a separator 0,
  a digit `d`, a check `e`. A sweep clears digits 1 (a check 1 under one halts) and sets the first
  digit 0; zones are skipped.
- **One increment from the wall** carries through digits 1 and sets the first digit 0, at unit
  `u_k`. The walk back eats every zone of `u_2 .. u_{k-1}`: a zone at `p` is cleared and `p + 3`
  set, which is the next unit's zone cell, so the zone moves up one unit and every digit keeps its
  cell. A zone moved onto a unit that already had one makes a wall to be.
- **Zone value.** Read each zone's unit as the low digit of a binary number made of the digits
  from that unit up (`U_z`). A carry that reaches a zone halves it, `U -> (U + 1) / 2` for odd
  `U`; `U = 1` is fixed (the sentinel `101` at the top).
- **The shift and the climber.** When the carry reaches a zone sitting on a digit 0 (`j = k`)
  the parse shifts by one cell, and the shifted sweep reads zones and separators as digits.
  Repeated, it becomes the climber `K(x)`: `A` at `x`, `x - 1 = x + 1 = 1`, `x - 2 = 0`; one
  8-step round (`A0 A1 B0 C1 D0 B1 B0 C0`) clears `x - 1`, sets `x + 3` and leaves `K(x + 2)`.
  It never walks back to the wall. Into blank it is the evctr2 cycler; meeting a 1 at `x + 2` it
  makes a wall, at `x + 3` it carries into it (a merge) and the walk returns to the counter.

### 2. Macro potentials at wall moments [ran]

`B` on the wall's first cell, same wall: a potential must drop from one such moment to the next.
Tested on 3,000 structured starts (counters with zones, separators and checks perturbed) and
5,000 random ones behind a wall.

| key (lexicographic) | structured failures | random |
|---|---|---|
| (zones, Σ U, Σ (top − j_z), complement below lowest zone) | 1 | - |
| (Σ U, D, C1) | 3 | 2 |
| (zones, Σ U + D, C1) | 1 | 0 |
| full counter complement | 11 of 85 | - |
| zones + bombs on top | fails: bombs are made | - |

Every failure is a climber or a shifted sweep meeting a misaligned 1 (a zone or a check bit).
Wall changes (543 of the 5,000 runs) need a level above all of these; the number of 1s right of
the wall fell at all 33 inspected, but is not monotone between them.

### 3. An LP over wall-parse features [ran, fails]

`f6.py` gives side automata that run the wall parse: the left one tracks the phase (`BL U Z W DG
C0 C1 E`, 28 states at window 3) with `Pt` (2^digits since the wall, minus 1), `Q`, `Nz`, `P1t`;
the right one (seen flag and window, 9 states) carries per-phase features `V` (Horner value of
the digits), `S` (Σ U over zones), `N` (zones), `CV` (complement of the digits up to the last 1,
cut at the first zone or wall) and `PZt`. Both are checked against direct evaluation (0
mismatches on 3,000 random tapes). `t10run.py` runs the sweep over their product with the
evctr2 closed set (32 levels, 630 needed left at windows 3/3), then a masked LP (each class only
sees the phases its left state allows) over the real transitions of sample runs.

- 100 structured runs: 125 of 727 live transitions needed, the LP makes 14 strict, then none.
  Zone-only starts: 134 needed, 8 strict.
- Even `B:[1]1000000001` (a 3-digit counter under a bomb, halts at step 76) does not rank.
  A hand level `2 (Pt + 1) CV_h` (+ walk terms) is right as a number but fails the entrywise
  check: setting a digit 0 under a check 1 compares `CV_C0` with `CV_C1` of the same suffix
  (true, `CV_C0 >= CV_C1`, but different features). Entrywise checks need a feature basis in
  which every such comparison is coefficientwise, here `CV_C1` and `CV_C0 - CV_C1` (=
  `[check = 1] CV_E`). Each write changes how the rest of the tape parses, so each write gives
  comparisons like this one between phases.

### 4. The tape as one binary number: a rank but for the right frontier [hand, ran]

**Lexicographic increase.** Take an excursion of the head and its rightmost cell `R`. The head
enters `R` from the left, in `B`, `C` or `D` (nothing moves right into `A`), and has to leave
it to the left; `B1`, `B0`, `C1`, `D0` all move right and `D1` halts, so the only way out is
`C0 -> 1LA`, writing 1 on a 0. A second visit would find the 1, where `B` and `C` move right
and `D` halts, so there is none. So between two moments with the head below an excursion the
highest cell that changed went 0 -> 1, and the tape right of the wall, read as a binary number
with every cell a digit (weight `2^i` at cell `i`), grows. Checked between consecutive wall
moments on 198,743 pairs from 2,000 random walls: never a 1 -> 0 on top. This is the analogue
of the binary counter's lexicographic increase in `4x2-bincounter.md` section 1, and it does
not care about units, zones or climbers.

**The level.** Its complement up to the last 1, seen from the head: with `P` the head cell's
weight (1 for the first cell after the wall `11`, or after the first 1 when there is none),
`T` the complement of the whole tape and `CV_h` that of the head cell and the cells right of
it, the value is `2T + 1` in `A` and `2 P CV_h` in `B`, `C`, `D` (a sweep counts the cells
left of the head as 1s). `B1`, `C1` keep it, `B0`, `D0` lower it, `C0 -> 1LA` lowers it
because the cells below `R` are worth at most `P(R) - 1`, and `A1 -> 1LB` lowers it by the
`+1`; on a wall cell the value is taken relative to that wall, so that crossing one changes
nothing. For the entrywise check the left features are the complement `Lc` and the value
`Mc` of the cells since the wall (`Lc + Mc = P - 1`, so `Lc <= P - 1` is coefficientwise);
the right ones are `CV` and the same with one or two cells skipped.

**The run** (`lexc.py`): the sweep over (seen, last 2 cells) × (seen, nearest 3 cells) times
the evctr2 sides gives 12 levels and leaves 271 needed transitions. The LP over these features
makes none strict as long as the right frontier steps must be weak, and all 268 others strict
in one level once they need not be. The three left are

    R (6,B,0,0) -> (6,C,0,0)    R (4,D,0,0) -> (6,B,0,0)    R (6,D,0,0) -> (6,B,0,0)

`B0` and `D0` on the right blank with `0 0` behind: the sweep passing the last 1, where the
number gets a new top digit and its complement jumps. So T10 is a rank with the right frontier
exempt; what is left is `hE`, the frontier.

**The frontier on runs.** From 20,000 random starts (span 3 to 26) a run visits `B` on the
right blank from outside the closed set at most twice: 18,326 never, 1,658 once, 16 twice.
Twice looks like `B:11000110001000101000[0]` then `B:11000110000000010001000[0]`: a wall,
zones, the blank; then the zones gone but one, the blank. A sweep that reaches the blank
crossed only `1`s it skips and `0 1 0`s it clears, so it leaves the 1-runs and a fresh top.

### 5. What pays for the frontier: zones by height [ran]

The frontier needs a level above the number that never rises and falls at each sweep that
reaches the blank from outside the closed set. Counts of zones, bombs and walls fail (an
overflow moves every zone up a unit and changes no count; a climber carries a deep zone up to
the top). What works, at wall moments, is

    F = sum over zones z, but the sentinel, of (units above z's unit + z's digit),

the sentinel being a zone on the top unit with digit 1 and check 0 (`101` at the top). An
overflow from the wall keeps every zone's height (zones and top move up a unit together) and
turns every zone's digit from 1 to 0; a climber that merges near the top replaces a deep zone
by one a few units from the top. On 66,000 pairs of consecutive wall moments from 6,500 starts
(`ftest2.py`, wall changes included): `F` never rises, and it falls at all 218 sweeps that
passed the last 1. Weights on bombs and walls to be are not needed (0 works; 1 also works).

So the rank to build is: the sweep's levels, then `F`, then the number. `F` is a wall-parse
quantity, so it needs the unit-parse features of `f6.py` (zones, units above them, the zone
digits), but only as a weak level, strict at the three frontier transitions.

### 6. F step by step, and why the frontier is still open [ran]

`front.py` puts `F` between the sweep's levels and the number, over one pair of automata
(the unit parse from the last `11` with a zone flag and a 3-cell window; seen and a 3-cell
window on the right; 19 × 9 before the evctr2 product) with per-phase right features `U`, `Z`,
`D` (unit starts with a 1 at or after them, zones weighted by them, zone digits; checked against
direct evaluation, 0 mismatches). On the real runs of 150 structured starts the LP cannot make
the three frontier steps strict, and without `F` the number cannot be weak there.

`fstep.py` shows why. Step by step `F` rises 305 times in 63,000 steps, all of three kinds:

- **`C0` on the blank** (most of them): the new top makes a unit above every zone, so every
  zone gains one unit of height, `+Nz` at once. At wall moments this is paid by the overflow
  turning each zone's digit from 1 to 0 and the walk back moving each zone up, but the first
  is before the frontier and the second after it, and neither is at the frontier steps
  (`B0`, `D0` on the blank), which change no cell.
- **`C0` setting a zone's digit** (left `0 1 0`): the `j = k` event, `+1`, undone a few steps
  later when the walk back eats the zone. Local; a class can price it ahead.
- **`A` stepping onto a wall's top cell**: the wall the parse starts from moves back. Local;
  handled as the number's level handles it (relative to the wall the head is on).

The first is the real obstruction. A level that is strict at `B0` and `D0` on the blank and
weak everywhere has to carry the `+Nz` of the coming new unit (and the two strict steps) from
earlier in the run. By hand: within a sweep that will reach the blank the right side says so (a sweep
reaches the blank iff the cells right of it are a word of `1`s and `0 1 0`s, an 8-state
automaton read from the far end), and every zone that sweep passed had digit 1, so a sweep from
the wall has `2 × zones` of slack once the zone digits it cleared are counted. But a sweep that
starts at a lone 1 above the wall (the other way to reach the blank: the walk back stopped two
or three cells under the last write) leaves the zones below its start with no slack at all, and
their heights still grow. So the frontier needs one of:

1. a frontier potential whose increase at the new top is paid within the steps a class can see
   (by hand, not run: height counted from below instead rises at every eat, since an eat moves
   a zone up);
2. a variant of `Utmost/Descent.lean` with a weighted level for `g` in place of a class
   function: `g` weak at every step, the run between two exempt visits containing a strict
   step. At wall moments `F` is exactly that (section 5); what `F` lacks is weakness at the
   three kinds of step above, and only the first is not local;
3. exempting the frontier and proving `hE` by hand, which means the whole of section 5 in Lean.

## counters7 lane (2026-12-29): T10's frontier

Scripts in `../docket4x2/counters7/` (`frontev.py` runs with frontier events, `ccross.py` the
exempt events with the wall parse, `adv.py` all-ones counters with zones, `fatE.py`/`onesE.py`
candidate measures at the exempt events).

### 1. T10 as a walk and a grammar [hand]

T10 is `A0 -> 0LA`, `A1 -> 1LB`, `B0 -> 0RC`, `B1 -> 1RB`, `C0 -> 1LA`, `C1 -> 0RD`,
`D0 -> 0RB`, `D1` halts. Read in macro steps it is two things:

- **The walk.** `A` moves left over 0s to the nearest 1 at `p` and puts `B` on `p - 1`
  (`A1 -> 1LB`). On a blank half-tape it walks for ever (`A:[0].*` in the closed set).
- **The grammar.** `B` at `i` reads tokens: `1` (skip, `B` at `i + 1`); `0 1 0` (the 1 is
  cleared, `B` at `i + 3`); `0 0` (the second cell is set to 1 and `A` is put on `i`, which ends
  the macro step); `0 1 1` (halt). `C` and `D` only occur inside these tokens.

So a macro step is: walk to the nearest 1, parse from the cell before it, clear the middle of
every `010` passed, set the second cell of the first `00`. Everything in the earlier sections
is this: the wall `11` is where the parse skips, units `0 d e` are `010`/`00` tokens, a zone is
a `1` token, the walk back eats a zone (`0 [1] 0 0 0 -> 0 0 0 0 1`: a `010` token cleared and
`00` set three cells up), and the climber is an eat whose `00` is replaced by `1 0 0` again.
Section 4's "highest cell 0 -> 1" is the statement that the first `00` past everything read is
the only place a macro step writes a 1 above what it cleared.

### 2. The frontier is the top crossing, and only one kind of it is exempt [hand, ran]

A run passes its current top 1 at `x` only inside the grammar, in one of two ways:

- **B-crossing:** `x` is a `1` token. `B` skips it, the `00` is on the blank and sets `x + 2`:
  the top becomes `1 0 1`. If `x - 1 = 0` this is the climber into blank, `A:.*01[0]1`, in the
  closed set at once. If `x - 1 = 1` (a wall at the top) the walk returns to `x - 1`, the parse
  skips the wall and C-crosses `x + 2` within 13 steps, and the counter left is
  `11 000 [0] 1 0`, in the closed set.
- **C-crossing:** `x` is the middle of a `010` token. `C1` clears it, `D0` and `B0` run on the
  blank, `C0` sets `x + 3`. The `D` and `B` here are exactly the three transitions left open in
  section 4, `R (4,D,0,0) -> (6,B,0,0)`, `R (6,D,0,0) -> (6,B,0,0)`, `R (6,B,0,0) ->
  (6,C,0,0)`: on the blank with `0 0` behind.

So `hE` is a statement about C-crossings only: a run C-crosses its top outside the closed set
finitely often.

**How often [ran].** 20,000 random starts (span 3-26, `ccross.py 20000 5`): 18,176 never
C-cross outside the closed set, 1,804 once, 20 twice, none three times; the second crossing
in every case comes from a parse that started above the wall (a climber or an eat that ran on)
with junk below it (a digit 1 the parse did not pass, a bomb or a zone). All-ones counters with
one to four zones in every gap pattern up to four units (`adv.py`, 3,900 starts): at most one
C-crossing outside the closed set, then the closed set or a halt. Structured random counters
(`maxfront.py`-style, 3,000): at most two.

**What the exempt configurations hold [ran].** At the C-crossing itself `F` of section 5 is
almost always 0 (1,705 of 1,844 events, `fatE.py`): the parse that crosses has already cleared
every zone's digit and every unit it passed, so the zones' heights count no unit with a 1 above
them. The number of 1s right of the wall at the crossing is not a measure either (`onesE.py`:
equal at consecutive crossings in 10 of 27 pairs). `F` only works at wall moments because the
walk back after a crossing, which moves every zone up, is where it pays.

### 3. What F does around a crossing [ran]

`fwall.py 20000 5` (random starts, span 3-26, any state): at the wall moments (`A` on the top
cell of a `11`) on either side of a C-crossing outside the closed set, `F` falls strictly in all
57 cases with a wall moment on both sides; 482 crossings come before the run's first wall
moment and 778 are followed by the closed set or a halt with no wall moment between.
`fpairs`-style check (5,000 random starts): over 1,968 consecutive wall-moment pairs `F` never
rises. So section 5's fact holds off the structured starts too: at wall moments `F` is a
descent that pays for every crossing, from the first wall moment on.

Step by step it is the shape of the crossing itself that breaks a level. `why7.py` (Farkas
over one real run, `B:[1]10001010110100001010010010`, right automaton with reach bits) gives a
certificate that is exactly one period between wall moments: the overflow sweep from the wall
(steps 26-52), the crossing (50, 51), the walk back and the eat of the one zone (63-66), the
wall moment at 78, whose class is that of step 26. On the tape `F` goes 4 -> 3 over it, but:

- the sweep clears the zone's digit (`F` -1) and then the old top (cell 25): with nothing above
  the zone, its height `H` drops 3 -> 0;
- the frontier steps change nothing;
- `C0` on the blank sets the new top three cells up: `H` 0 -> 4;
- the eat moves the zone up a unit: `H` 4 -> 3.

So `F` dips by the whole height at the top's clearing and recovers it at the new top, and the
unit it really loses is lost at the eat, after the frontier. `phistep.py 150 1 F`: `F` rises at
144 of 38,684 steps, all `C0` (the new top, and digit sets beside a 1), and is flat at all 48
exempt steps. Counting the zones left of an `A` head at their post-eat value (`phistep.py ...
P`) moves the rises onto `A` stepping onto a zone and `A1` handing it to `B` (215 rises), still
flat at all 48: pending eats are bookkeeping a richer level can do; the dip at the top is not.

**The level that works on paper [hand].** `Phi = F(next wall moment) + [this period crosses
the top and has not yet]` is non-rising at every step and falls by 1 at the crossing, given the
two facts above (a period that crosses has `F(W_{i+1}) < F(W_i)`). It is a statement about whole
periods, not a weighted-automaton level: inside a period it needs what the sweep will clear and
where it will set the new top.

### 4. What was tried for the three transitions [ran]

- **Reach bits on the right** (`reach.py`; right state = seen, three cells, and `R_i` = the
  grammar from the `i`-th cell passes the last 1, exact on 5,000 random words). 28 x 51
  classes, 43 sweep levels, 756 needed. On the transitions of 150 structured runs (923 live, 3
  frontier) the `F` features of `../counters6/front.py` make 0 of the 3 strict. Since this is
  restricted to real transitions, the gap is in the features, not in spurious class paths; the
  Farkas certificate above is the reason.
- **A count over classes** (`Descent.lean`'s `g`; `scc.py`): `g` exists iff no exempt
  transition lies on a cycle of the class graph outside the closed set. For every pair tried
  (left: window 2, window 5, `f6.left_auto`, `front.left_auto`; right: window 3, reach bits),
  the exempt transitions sit in one giant SCC (1,400 to 5,400 classes). `cyc.py w5 reach 1`
  prints a shortest cycle (36 steps): a left move pushes a cleared cell out of the right
  window, the next right move guesses it back as 1, and the class graph runs a parse over the
  cleared region to the top again. A finite count needs side automata that keep the cleared
  region exactly across pops, which a window or a reach bit does not.
  (For the record, `Descent.check` reads every class transition, the closed set's included, and
  `bridge_spec` wants the marking to depend only on blankness; with `B` = the rank's own automata
  marked `E && !closed`, `g = 0` on the closed set is fine and `hEB` is a few lines by
  `classL_congr`, so the Lean side would be cheap if a `g` existed.)
- **The steppot survey** (`4x2-steppot.md`, 2026-12-29): T10 has a step potential only on side
  `R` with `c = -1` (margin 2/7), i.e. the number grows. That is the #5 shape (heavy toward the
  frontier that moves), which bounds nothing here.

### 5. Where T10 stands

Not closed. The rank with the three frontier transitions exempt exists (counters6 section 2);
`hE` is the statement that a run C-crosses its top outside the closed set finitely often
(section 2 above), and what is known toward it:

- [ran] at most two such crossings in 20,000 random starts, one in 3,900 all-ones counters
  with zones, two in 3,000 structured counters;
- [ran] `F` at wall moments never rises and falls at every crossing (section 3);
- [hand] walls are permanent: clearing either cell of a `11` needs `C1` with a 0 on its left, so
  the upper cell can't be cleared and clearing the lower one puts `D` on the upper, which halts.

Two routes look open. (a) A hand proof of the period lemma (`F` non-rising between consecutive
wall moments, strict over a period that crosses) and of a bound on crossings before the first
wall moment, then `hE` in Lean in H2's style; the period lemma is where the work is, since a
period over arbitrary tokens contains eats, climbers and bombs. (b) A level built on `Phi` of
section 3: features that know, inside a sweep, which zones the sweep will pass and where it sets
the new top (right side: the reach bits plus the count of passed zones and of units to the
end), so the top's clearing and the new top cancel inside the sweep. The Farkas certificate of
`why7.py` is the test: it has to stop being a certificate.

Scripts: `reach.py` (sweep + `F` level + lex level over reach-bit sides), `scc.py`/`cyc.py`
(exempt transitions inside SCCs; shortest cycle), `why7.py` (Farkas over one run), `phistep.py`
(`F`, `F` with pending eats, step by step), `fwall.py` (`F` at wall moments around crossings),
`macro.py` (sweep starts and crossings of one run), `post.py`/`ejunk.py` (the tape at each
crossing, from the sweep start / from the top wall).

## counters8 lane (2026-12-29): T10 by hand

Scripts in `../docket4x2/counters8/`. Goal: T10 decided in Lean (route (a) of counters7 §5:
a word model of the macro steps, a period lemma, `hE` or a hand proof outright).

### 1. T10 in gaps: a parse is a two-phase walk over the 1s [hand, ran]

Write the tape as its set `S` of 1-cells. A macro step starts at a *B-start* `s` in `S` (the 1
`A` found; `B` is on `s - 1`). It is a walk over the 1s upward with a phase:

- start: phase 0 at `s - 1` if `s - 1` is a 1 (a *wall start*), else phase 1 at `s`;
- phase 0 at `p` keeps `p`; to the next 1 at gap `g`: `g = 1` phase 0, `g = 2` phase 1,
  `g >= 3` stop and set `p + 2`;
- phase 1 at `p` clears `p`; `g = 1` halts (`011`), `g = 2` phase 0, `g = 3` phase 1,
  `g >= 4` stop and set `p + 3`;
- past the top 1 the gap is infinite (phase 0 there is a B-crossing, phase 1 a C-crossing);
- the next B-start is the highest 1 the walk kept, or if it kept none, the highest 1 below its
  first cell (none: `A` walks off for ever).

`counters8/gaps.py` is this model; it agrees with the step simulator (`msim.py`) on 3,000 random
tapes. Two facts follow at once. After a macro step the gap above the next B-start is 2 (the
walk ended in phase 0 at it) or at least 4, so a phase-1 start that goes further than one gap is
a *climber continuation* (clear `s`, keep `s + 2`, go on). And climbers are born only at a
*shift*: a walk in phase 1 at `p - 2`, gap 2 to a 1 `p` (phase 0), gap at least 3 above it.

### 2. Fresh configurations never C-cross outside A [ran, hand sketch]

Call a configuration *fresh* if, above a wall `(w - 1, w)`, the 1s are clock digits at
`w + 2 + 3k` (any values, `k < a0`), then zones `z1 < ... < zm`, then the top `t`, with
`z1 - w`, `z(i+1) - zi` congruent to 1 mod 3 and at least 4 and `t - zm` congruent to 2 mod 3.
A floor-started C-crossing leaves exactly this once its walk-back has eaten each kept 1 three
cells up (no zones: the clean counter, in A).

`fresh.py` (TM level, 2,800 fresh starts, up to 12 units): no C-crossing outside A, ever; the run
enters A or halts. `seqs.py` (gap model) shows why: the clock counts until its carry reaches `z1`
in phase 0; that is a shift, and the climber from `z1` meets the next 1 `u` (`z2`, or `t` when
`m = 1`) two cells a round, so

- `u - z1` odd: a wall forms at `u`; it is the new floor and above it the configuration is fresh
  with `m - 2` zones (`Z Z+7 Z+10 D+8 -> Z D+8`);
- `u - z1` even, `u = z2`: the two zones merge into `X D+2` (a 1 on the check cell of a unit and
  a digit two above), and the clock's carry halts on the `X` before anything passes it;
- `u = t`: a wall at the top (then a B-crossing, in A) or a merge with the top, a C-crossing
  whose left half is the wall, cleared units and `1 0 0`, in A (`D:.*11(000)*100[0]`).

So by induction on `m` a fresh configuration halts or enters A with every C-crossing in A.

### 3. Crossings outside A, by kind [ran]

`ctype2.py` (30,000 random starts, span to 30) sorts every C-crossing outside A by its walk's
start: `F` a wall start, `K` a climber continuation, `O` another phase-1 start (possible only
while the initial configuration's first parse is unfinished), `I` the initial parse itself.
Sequences seen there: `I`, `O`, `K`, `F`, `IK`, `IF`, `OF`, `OK`. Larger and exhaustive runs
(section 4) add `KF` and `KK`, so "one proper crossing and no more" is false; what survives is
that nothing comes after an `F`.

### 4. Exhaustive counts in the gap model: K then F, at most [ran]

`gcross.py` runs the gap model (section 1) from a B-start and stops at the first crossing in A
(every B-crossing, and every C-crossing whose kept 1s below the old top are a wall `q` with
`x - q = 2 mod 3`, or `x - 2` above such a wall with `(x - 2) - q = 1 mod 3`), a halt, or the
walk off the left. Crossings outside A are labelled `I` (the first macro step), `F` (wall
start), `K` (climber continuation), `O` (other).

- `exh.py 23`: every `S` in `[0, 23)` containing 0, every B-start in `S` (50.3M starts):
  48,259,629 never cross outside A, 1,998,651 once, 73,368 twice, none three times. The
  two-crossing words are `IK`, `IF`, `KF`, `KK`. Smallest `KF`: `S = {0,1,5,7,9,11,17}` from 9
  (TM: `B` on cell 8, the same tape; `ctype2.py` agrees). There the start is a climber already
  in flight over junk; it reaches the top (`K`), and the junk below then grows up to the new
  top block and crosses with zones (`F`).
- `topblock.py 19 5 16 0`: every E-configuration shape (junk `J` in `[0, 19)`, the new top
  `g = 5..16` above `max J`, `A` just walked down to `max J`; 3.1M starts) makes at most two
  more crossings outside A, and two only as `KF` (8 starts). One at TM level:
  `D:110001010100000101000000[0]`, right blank, is outside A and C-crosses outside A twice
  more (`ctype2.py`), three in all.
- `topwall.py 23 5 10`: the same over a floor (`{0, 1}` in `J`, `J` in `[0, 23)`, 12.6M
  starts): 445,830 `K`, 119,002 `F`, 58 `KF`, nothing longer. So after an E-configuration the
  words seen are `K`, `F`, `KF`: never `KK` and never a third (`KK` above needs a climber
  already in flight at the start).
- `eclimb.py` (hill-climb over E-configurations to span 34, 5 minutes): two more at most.

So hE is not "at most one more crossing"; on everything run it is "at most two more, `K` then
`F`". How the second comes about (`gtrace.py 0,1,5,7,9,15,17,26 17`): the climber that makes the
`K` is born from the topmost zone of a wall-started overflow that kept other zones below it;
those zones are later eaten up the clean stretch and stack under the new top block at gap 2,
building `1 0 1 0 1 0 1`, and the overflow that finally passes the stack keeps its phase-0
cells, an `F` outside A. A climber that merges with the bottom of such a stack (even distance)
would be a second `K`; that was not seen after an E-configuration, but it is how `KK` arises
from starts with a climber in flight. Whether "two more" is a theorem or an artefact of spans
up to 23 is open. If it is a theorem, indicator levels `J_0 ⊂ J_1 ⊂ J_2` (or `Descent.lean`'s
`g` with values 0 to 2) could carry hE over side automata that see the stacks; if stacks of
any height can each be passed by a `K`, only an unbounded measure (counters6's `F` at wall
moments) can.

### 5. What a hand proof would use [hand]

- **Blocks.** A parse stops in any clean stretch of 3 cells after phase 0 or 4 after phase 1,
  and the walk only goes down. So a lower part below such a gap runs exactly as T10 run on it
  alone, until its own top crossings (relative to its own top) bring it within reach of the
  part above. The upper part is then reached only through a parse that enters it from that
  last gap, in phase 0 at gap 1 or 2 or in phase 1 at gap 1 to 3.
- **Clean lower part meets a top block.** With a floor wall `q` and only clock digits above it,
  the overflow that reaches a lone top `t` is in A (C-crossing, `t = q + 2 mod 3`; B-crossing,
  `t = q + 1`) or halts (`t = q`, the digit at `t - 1`); one that reaches a top block
  `1 0 1` at `(t, t + 2)` is in A for `t = q + 1, q + 2` and halts for `t = q`. Every residue
  is safe. A single zone below either block is safe as well (the climber from it walls at the
  block or merges and B-crosses), except a lone top at even distance from the zone and
  `t != q mod 3`: a merge that clears `t` and C-crosses outside A. Fresh configurations have
  `t = q mod 3` there, which is section 2's lemma.
- **After F.** An `F` crossing's walk back leaves a fresh configuration relative to the topmost
  wall (kept wall cells above the floor only move the floor up), so section 2 applies: no run
  has anything after an `F`, in every count above.

What is still missing is a bound on `K` chains, which is the period lemma of counters7 in
another dress. `K` crossings are made by climbers born from the clock's overflow into the
topmost zone, so a measure on zones and top blocks at wall moments (counters6's `F`) is the
natural candidate; counters7 section 3 already has `F` non-rising at wall moments and falling
at every crossing on 66,000 pairs.

### 6. Where this leaves the Lean side [hand]

- Any certificate with finitely many classes bounds E-visits by a constant, so indicator
  levels or `Descent.lean` carry hE only if the "two more" of section 4 is a theorem, and then
  only over side automata that track the stacks under the top block exactly (counters7 found
  the E-transitions in one giant SCC for every window and reach-bit pair tried).
- The cheapest unbounded shape is a computable `mu` on configurations, non-rising at every
  step outside A and falling at the three E-transitions: then `Rank.reaches_of_exempt` with
  `stop_k = settled A || mu < k || mu > k` and induction on `k` gives hE with no run analysis.
  No such `mu` is known; `F` rises by the number of zones at the `C0` that sets a new top
  (counters6 section 6), so it needs the coming crossing priced in before it happens.
- Otherwise hE is a hand proof at macro level (gap model, the block lemma, the fresh lemma, a
  `K`-chain bound), joined to the TM by macro-step lemmas in the style of `T3Model.lean` and
  `T13.lean` (1,500 to 2,000 lines each). Not started in this lane.

Scripts: `gaps.py` (the gap model), `gcross.py` (crossings by kind, stopping at A), `exh.py`
(exhaustive starts), `topblock.py` (junk below a top block, E-configurations), `eclimb.py`,
`gtrace.py` (gap words of one run), `fresh.py`/`freshgaps.py`/`seqs.py` (fresh
configurations), `ctype.py`/`ctype2.py` (TM-level crossing kinds), `vtype.py`/`structs.py`
(virtual types above the floor).

## T10 by a carry through the low digits [Lean decided]

T10 `0LA1LB_0RC1RB_1LA0RD_0RB---` (code 662869287) is decided
in [Counters/T10](../../lean/Decidability/M4N2/Counters/T10/Decided.lean)
for all states and finite tapes. The proof bypasses the proposed bound
on the number of crossings in counters8.

### A scan with one zero on the left

Both tape halves are nearest first. Write H(w) for B with right
word w and left half 0l, for arbitrary l. Record a return x when
A reaches l with 00x on its right. The
[return rules](../../lean/Decidability/M4N2/Counters/T10/Scan.lean)
are single recursive calls.

```
Q([]) = Q(0) = 1           Q(00w)  = 1w
Q(01) = 0001               Q(010w) = 000 Q(w)
Q(101) = 00101             Q(100w) = 00 Q(1w)
                           Q(1010w) = 0010 Q(w)
```

For example H(1010w) goes in four steps to H(w) with 0010l as
the new context. When that scan returns x, the next twelve steps
give A on l with 000010x on its right. For H(100w) the 1 moves
two cells right in eight steps. At the end of the word it keeps
moving forever. The other cases are a halt or a move through 11
into a new wall with a shorter right word.

### A wall and its low digits

W(w) is B just to the right of two ones, reading w. Set
P(k,w) = W((000)^k w). At a wall, 00w becomes 01w, and 010w
becomes 0000x if Q(w) returns x. Thus a full carry through the
lowest zero digit replaces w by 0x and restores that digit to
000. The [carry lemma](../../lean/Decidability/M4N2/Counters/T10/Carry.lean)
extends this to any positive number of digits by induction,
using the two calls on 000w and 010w. Even if Q(w) has no
return, a carry reaches H(w).

Two infinite families follow. P(k,01) reaches P(k+1,01) for
every k, and P(k,101) reaches P(k+1,101) for positive k.
W(101) skips a 1 into W(01). The decider recognizes these
families, the moving isolated 1 and A running off the left.

### Descent on the remaining word

Prove that P(k,w) settles simultaneously for all k and all
left contexts. [Induct](../../lean/Decidability/M4N2/Counters/T10/Wall.lean)
on |w|, breaking ties by the prefix in the order 00, 01, 100,
101. From the scan rules |Q(w)| ≤ |w|+2, and equality requires
a leading 0 in the result.

- Absorb 000 into k. The cases 001 and 011 lead to a halt.
- For 010w, absorb the new 000 and continue on 0Q(w). A length
  tie gives 00 in place of 01.
- A leading 1 can be skipped at k = 0. For positive k the
  carry on 1w, if successful, produces 0Q(1w). This begins
  with 000. Absorb those three cells. From 100v the new
  remainder Q(1v) begins with 00. From 1010v it is 10Q(v)
  and begins with 100 in a tie. The only other returning case
  is the 101 counter.

Before the first wall, A consumes a 0 or restarts B just before
a 1. In the latter case 11 enters a wall and 01 either halts
or launches H with the original pair cleared. On return A
passes the cleared cells. This gives induction on the original
left word, and B, C and D follow directly.

`lake build Counters3Batch` checked the executable and proof using
only `propext` and `Quot.sound`. All 6,152 starts through seven
cells agreed with a 1,500-step simulation, with 2,269 halts
and a longest halt of 100 steps. The three-crossing example
`D:110001010100000101000000[0]` from counters8 §4 reaches the
moving isolated 1 in 5,724 steps. W((000)^6 1011) halts in 742.
