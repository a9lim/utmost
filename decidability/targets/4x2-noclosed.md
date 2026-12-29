# (4, 2): closed sets for the `noclosed` N holes (2026-12-28)

The noclosed lane. The flat lane's survey (`../data/4x2-nt-exempt.tsv`, branch
commit 72b8a5d, `4x2-flat.md` §1) marks 14 N machines `noclosed`: `utmost rank`
over their evtc closed set (`../docket4x2/evtc.py`, translated cyclers only)
stops with an error and no transition count, so no rank was tried. Three of the 14 are already in `BounceBatch`
(`../data/4x2-bounce-proved.tsv`: `---0LB_1LC1RD_1RD0LA_1RB0RB`,
`---0LB_1RC1LC_1RD0LA_1LC0RB`, `0LB---_0RC1LC_1RD0LA_1LC0RB`), so 11 are this
lane's:

```
---0LB_1LC0LC_1RD0LA_1RB0RB
---0LB_1RC1LD_1LA0RB_1RC0LC
---1LB_1RC1LC_0LA1RD_1RB0RB
0LA1LB_1RC0LA_0LA0RD_1RB---
0LA1LB_1RC0LC_0LA0RD_1RB---
0LB---_1LC0RD_1LD0LD_1RB1LA
0LB---_1LC0RD_1RB0LD_1RB0RA
0LB---_1LC0RD_1RB0LD_1RB1LA
0LB---_1LC1LB_1RD1LA_1RB0RD
1LB---_0RC0LD_1RB1RA_0LB0LC
1LB---_1LC0RC_0RD0LA_0RC1RB
```

All 11 are `BT` in the bouncers survey (`../data/4x2-bouncers-survey.tsv`):
besides halting runs, bouncers (B) and translated cyclers (T). evtc collects
only the T part; its set passes the closure check, and what stops the rank is
the exempt audit meeting a bouncer outside it (section 1).

**Result.** 10 of the 11 rank with a frontier exempt once they have a
closed set that holds their bouncers, so they join the `hE` group:
`../data/4x2-noclosed-exempt.tsv` (which frontier, per machine),
`../data/4x2-noclosed-closed.tsv` (the sets). Eight use `utmost rank`'s
own learnt set (four with the bounce lane's stretch sides on top, one with a
plain rank); two needed a pattern closed set, one by hand (section 5) and
one from the machine's own orbits (section 6, tools in
`../docket4x2/noclosed/`). None ranks without an exemption, so there is no
batch. `1LB---_1LC0RC_0RD0LA_0RC1RB` is left with no rank (section 7).

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/nc/`.

## Collatz watch

None met: every non-halting run seen is a translated cycler or a bouncer with a fixed block.

## Log

### 1. Why evtc's set is `noclosed`, and the learnt set in its place [ran]

The flat lane's `tcsweep.py` writes `noclosed` when `utmost rank` errors
without reporting transitions. On these machines the error is not the closure
check: evtc's patterns are closed (for `---0LB_1LC0LC_1RD0LA_1RB0RB` they are
the translated cycler `B:.*0[0]`, `C:.*[0]1`, `D:.*1[1]`, which writes `1`s
to the right three steps a cell), but the exempt audit finds a frontier
configuration that neither halts nor enters the set, `C:[0]` there, the start
of a clean bouncer. So what is missing from evtc's set is the bouncers.

`utmost rank`'s own learnt closed set (the default, no `--closed`) covers
both and passes its check on all 11. Over it, `--sweep`, 20 s, one thread,
no exemption / right frontier `ABCD:.*[0]` / left `ABCD:[0].*` / both
(scratch `nc/exsweep.py`, Mac, 4 at a time, about 4 minutes); transitions
left, `OK` a rank:

| machine | none | right | left | both | sides |
|---|---|---|---|---|---|
| `---0LB_1LC0LC_1RD0LA_1RB0RB` | 164 | 164 | OK | OK | 81x27 |
| `---0LB_1RC1LD_1LA0RB_1RC0LC` | 1101 | OK | 1008 | OK | 39x32 |
| `---1LB_1RC1LC_0LA1RD_1RB0RB` | 20634 | 20393 | 20996 | 20705 | 73x89 |
| `0LA1LB_1RC0LA_0LA0RD_1RB---` | 42 | 42 | 36 | 36 | 4x13 |
| `0LA1LB_1RC0LC_0LA0RD_1RB---` | 21 | 21 | OK | OK | 14x6 |
| `0LB---_1LC0RD_1LD0LD_1RB1LA` | 59 | 50 | 59 | 50 | 14x2 |
| `0LB---_1LC0RD_1RB0LD_1RB0RA` | 38 | 55 | 54 | 16 | 27x11 |
| `0LB---_1LC0RD_1RB0LD_1RB1LA` | 660 | 221 | 658 | 194 | 55x12 |
| `0LB---_1LC1LB_1RD1LA_1RB0RD` | 1570 | 1565 | 1492 | 1574 | 80x24 |
| `1LB---_0RC0LD_1RB1RA_0LB0LC` | 191 | 160 | 120 | 96 | 11x13 |
| `1LB---_1LC0RC_0RD0LA_0RC1RB` | 56 | 40 | 56 | 40 | 16x5 |

So 3 join the `hE` group at once. The small leftovers (16 to 59) on five
more stop before the time limit: the search ran out of level shapes, as the
bounce lane saw on the same machines with its stretch sides (`4x2-bounce.md`
§6, 22 to 130 left).

### 2. The bounce lane's stretch sides on top: three more [ran]

`--learn-states 20` and `80` give the same learnt sets and the same counts.
The bounce lane's side automata (`../docket4x2/bdom.py sides VARIANT`,
given through `UTMOST_RANK_SIDES`, so the closed set is the learnt one over
the product), 30 s each (scratch `nc/vsweep.py`, list `nc/v1.txt`):

| machine | variant | none | right | left | both |
|---|---|---|---|---|---|
| `0LB---_1LC0RD_1RB0LD_1RB0RA` | `b1.1.3.f` | 80 | OK 1.2 s | 80 | OK |
| `0LB---_1LC0RD_1RB0LD_1RB1LA` | `b1.1.3.f` | 1232 | OK 8 s | 1040 | OK |
| `1LB---_0RC0LD_1RB1RA_0LB0LC` | `b1.1.3.f` | 405 | 333 | 186 | OK 1.1 s |
| `0LA1LB_1RC0LA_0LA0RD_1RB---` | `1.3.f` | 22 | 22 | 21 | 21 |
| | `b001.1.3.f` | 30 | 30 | 26 | 26 |
| `0LB---_1LC0RD_1LD0LD_1RB1LA` | `b1.1.3.f` | 104 | 99 | 104 | 99 |
| `1LB---_1LC0RC_0RD0LA_0RC1RB` | `b1.1.3.f` | 92 | 102 | 92 | 102 |
| `0LB---_1LC1LB_1RD1LA_1RB0RD` | `b1.1.3.f` | 4574 | 4430 | 3473 | 1848 |
| `---1LB_1RC1LC_0LA1RD_1RB0RB` | `b1.1.3.f` | 22564 | 21868 | 21457 | 20694 |
| `1LB---_0RC0LD_1RB1RA_0LB0LC` | `1.3.f` | 893 | 796 | 472 | 800 |

So 6 of the 11 rank with a frontier exempt; none ranks with no exemption.

### 3. Block stretches: one more [ran]

The blocks the bouncers grow, read off a trace each: `011` for
`---1LB_1RC1LC_0LA1RD_1RB0RB` (a one-sided bouncer `111[1](011)^k`),
`110`/`100` for `1LB---_1LC0RC_0RD0LA_0RC1RB` (`C:[0]1(101)^k`,
`B:1(001)^k[0]`), `10100` for `0LB---_1LC0RD_1LD0LD_1RB1LA`, runs of `1` for
`0LB---_1LC1LB_1RD1LA_1RB0RD`, `001` for `0LA1LB_1RC0LA_0LA0RD_1RB---`.
`bdom.py` variants `bU.1.E.f`, 30 s, no exemption and both (list `nc/v2.txt`):

- `0LB---_1LC0RD_1LD0LD_1RB1LA` ranks with both exempt over `b10100.1.2.f`
  (12 s, 101x45), `b10100.1.3.f` (20 s) and `b00101.1.3.f` (21 s); none
  leaves 557 to 652.
- The other four do not: `1LB---_1LC0RC_0RD0LA_0RC1RB` 169 to 299 (worse
  than the learnt sides' 40), `0LA1LB_1RC0LA_0LA0RD_1RB---` 26 to 48,
  `0LB---_1LC1LB_1RD1LA_1RB0RD` 3,276 to 7,505,
  `---1LB_1RC1LC_0LA1RD_1RB0RB` 27,560 to 33,637.

So 7 of the 11 rank with a frontier exempt. Four are left with no rank at all:
`---1LB_1RC1LC_0LA1RD_1RB0RB`, `0LB---_1LC1LB_1RD1LA_1RB0RD`,
`1LB---_1LC0RC_0RD0LA_0RC1RB`, `0LA1LB_1RC0LA_0LA0RD_1RB---`.

`0LB---_1LC0RD_1LD0LD_1RB1LA` over `b10100.1.2.f` ranks with the right
frontier alone exempt too (11 s); the left alone leaves 557.

### 4. A plain rank in place of the sweep: one more [ran]

Without `--sweep` (every level falls or stays put at every step, nothing
special at turns), learnt sides, 30 s, none and both (list `nc/p1.txt`):
`0LA1LB_1RC0LA_0LA0RD_1RB---` ranks with both frontiers exempt (21 s, over a
35x14 closed set where the sweep runs had 4x13 and 5x14), and
`0LB---_1LC0RD_1RB0LD_1RB0RA` (3 s) and `0LB---_1LC0RD_1RB0LD_1RB1LA` (30 s)
rank with both exempt over the learnt sides alone, where the sweep needed
`b1.1.3.f`. With no exemption nothing ranks (98 to 58,043 left, more than
the sweep leaves). So **8 of the 11 rank with a frontier exempt**; the three
left are `---1LB_1RC1LC_0LA1RD_1RB0RB`, `0LB---_1LC1LB_1RD1LA_1RB0RD`,
`1LB---_1LC0RC_0RD0LA_0RC1RB`.

Most visits to each frontier over halting runs from every start of span
L = 6, 8, 10, 12 (`fvp.c` of `../docket4x2/halters/`, cap 20,000), all
states, head on a blank with that side blank:

| machine | left | right |
|---|---|---|
| `---0LB_1LC0LC_1RD0LA_1RB0RB` | 17, 60, 140, 150 | 9, 12, 15, 18 |
| `---0LB_1RC1LD_1LA0RB_1RC0LC` | 4, 4, 5, 6 | 16, 26, 36, 46 |
| `0LA1LB_1RC0LC_0LA0RD_1RB---` | 3, 6, 10, 14 | 0, 0, 0, 0 |
| `0LB---_1LC0RD_1RB0LD_1RB0RA` | 9, 12, 15, 18 | 8, 16, 24, 32 |
| `0LB---_1LC0RD_1RB0LD_1RB1LA` | 12, 15, 18, 21 | 16, 20, 22, 26 |
| `1LB---_0RC0LD_1RB1RA_0LB0LC` | 22, 30, 42, 54 | 3, 5, 7, 9 |
| `0LB---_1LC0RD_1LD0LD_1RB1LA` | 0, 0, 0, 0 | 6, 8, 12, 14 |

On the exempt side the visits grow with the input everywhere, as a bouncer
eating garbage visits its frontier once a bounce: `hE` for these is a
garbage measure that falls per bounce (`4x2-bounce.md` §7), not a bound on
visits.

### 5. A hand closed set for `---1LB_1RC1LC_0LA1RD_1RB0RB`: 87,349 transitions to a few hundred [hand, ran]

The learnt set of this machine is `patched-5` (no single candidate settles
the small starts, so five are joined): 73x89 side states, 51,976 classes,
87,349 transitions, and every search leaves about 20,000. Its non-halting
runs are two things, read off traces:

- **a translated cycler** moving right over a growing run of `1`s, with a
  small active zone at its front (`...1110[1]110101`); evtc's 39 patterns
  are exactly its phases, and they pass the closure check alone;
- **a bouncer** `B:111[1](011)^k 01`, growing one cell to the left and two to
  the right each bounce. One bounce, by hand: the right sweep reads the
  blocks (`D:111(011)^i[1](011)^j01`, `B:111(011)^i0[0]11(011)^j01`,
  `C:111(011)^i01[1]1(011)^j01`), an 11-step turn at the right end
  (`B:111(011)^k0[0]1` ... `C:111(011)^k011[0]1`), a left sweep that rewrites
  `011` as `101` from the right (`A:111(011)^i01[1]01(101)^j`,
  `B:111(011)^i0[1](101)^j101`, `C:111(011)^i[0]1(101)^j101`), and a 10-step
  turn at the left end that rebuilds the wall `111` one cell further left
  (`A:11[1]01(101)^j` ... `D:11[0]101(101)^j`, then
  `B:111[1]01(101)^j = B:111[1](011)^j01`). 29 patterns, none with `A` on a
  blank.

The union, 68 patterns (`../docket4x2/noclosed/---1LB_1RC1LC_0LA1RD_1RB0RB.txt`),
passes `--closed`'s check: 32x17 side states. Over it, sweep, 30 s: 304
transitions left with no exemption, 90 with both frontiers exempt, the
search done in 14 s (where the learnt set left 20,000 at the time limit).

Over the hand set with the stretch sides on top (sweep, 30 s): a rank with
the right frontier exempt over `b1.1.3.f` (4.3 s, 37x23), `1.3.f` (12 s) and
`b011.1.2.f` (17 s); with both over those and `b011.1.3.f`. The left alone
leaves 120 to 1,053. So `---1LB_1RC1LC_0LA1RD_1RB0RB` joins `hE` on its right
frontier.

### 6. Closed sets from a machine's own orbits: `0LB---_1LC1LB_1RD1LA_1RB0RD` [ran]

Its learnt set is `patched-2` (80x24, 22,727 transitions; 286 left at best
with both exempt after 106 s). The non-halting runs: evtc's left-moving
translated cycler (`C:[0]101 1^a ...`, 9 patterns), and a bouncer whose
left sweep is itself a slow cycler (`C:W 0^a [0]1011 1^b` <->
`B:W 0^a 101[1] 1^b`, three cells left every nine steps, turning `0`s into
`1`s), whose right sweep turns the `1`s back into `0`s one a step
(`D1 -> 0RD`), with a left wall that alternates `1001` and `111` from bounce
to bounce. Only `b ≡ 2 (mod 3)` gives a clean bouncer (`C:[0]11110 1^b`
halts within a few hundred steps for `b ≡ 0, 1`); `C:[0]1111011` is the
smallest.

Writing that out by hand would be long, so two scratch tools do it (now in
`../docket4x2/noclosed/`, section 8): `bpat.py` runs a seed and writes one
pattern per configuration, each half-tape cut into maximal runs of given
blocks and a run of `r >= K` copies written `U^(K + (r-K) mod P)(U^P)*`;
`bclosed.py` takes evtc's patterns plus the orbits of every span-6 start
evtc leaves unresolved, then adds the orbit of every stray the exempt audit
names until `utmost rank --closed` accepts the union. A seed must be small:
an orbit that starts big never shows the short runs that a pattern's
smallest instance steps into (`pcheck.py`, a sampled closure check, names
those).

For this machine, K = 6, P = 6, blocks `0` `1`, the orbits from step 0 for
40,000 steps: 502 patterns, accepted at once, **14x21 side states**. Over it
(sweep, 60 s): a rank with both frontiers exempt in 0.3 s, with the right
alone in 13 s; the left alone leaves 29, none 272. So it joins `hE` on its
right frontier.

### 7. `1LB---_1LC0RC_0RD0LA_0RC1RB`: no rank yet [ran, hand, open]

The one of the 11 with no exempt rank. Its learnt set is small (16x5) and
the sweep leaves 40 with the right frontier exempt, 36 with both and larger
shapes (`--shapes ...,4:2,5:1,3:3,6:1,2:4 --first-conflicts 400000`, 120
s). Tried without effect: `--splits 8`, plain, `near`/`near2`, mod-3 phase
and frame patterns (`A:(.*0)?1(...)*[0]`, `A:[0](...)*1`,
`A:.*011(111)*01*[0].*`), block phases (`A:.*1(001)*[0].*`), right-end
tests (`A:.*[0]0*1`, `A:.*[0]0*11.*`), the stretch sides `b1`, `b100`,
`b110`, `b001`, `b011`, `1.3.f` (40 to 898 left), and three orbit closed
sets (`bclosed.py` + `complete.py`, 122 to 206 patterns, 25x41 to 26x43
sides, 349 to 365 left) and the clean bouncer's own set (`C:[0]1(101)^k`,
`B:1(001)^k[0]` with evtc's patterns, 463 left). All its halting runs are
short (48 steps at most from span 9), and none visits the left frontier.

The leftovers are a garbage-eating zigzag next to the right end: `A:1^a[0]0^b1`
-> `B:1^(a-1)[1]10^b1` -> `C:1^(a-1)0[1]0^b1` -> `A:1^(a-1)[0]0^(b+1)1`,
which eats the run of `1`s one cell every three steps, two turns a cycle.
`3·(1s left of the head) + head + (1s right of it)` falls at each of the
three steps, but it rises on a right sweep over the `110` blocks the left
sweep writes (`D1 -> 1RB`, `B1 -> 0RC`), so it cannot sit above the sweep
levels; what the rank lacks is a garbage measure that the sweeps leave alone.

### 8. The tools (`../docket4x2/noclosed/`)

- `vsweep.py LIST OUTDIR TAG PROCS LIMIT`: `utmost rank` over lines
  `machine variant` in the four exempt modes; `CLOSEDDIR` gives `--closed`
  pattern files, a variant other than `learnt` names a `bdom.py sides`
  file in `SIDESDIR`, `PLAIN=1` drops `--sweep`, `EXTRA` adds flags.
- `bpat.py SPEC SEED SKIP STEPS K P BLOCK...`: generalized orbit patterns
  (section 6).
- `bclosed.py SPEC OUT K P SKIP STEPS BLOCK...`: evtc's patterns plus the
  orbits of the unresolved span-6 starts, then of each stray the exempt
  audit names, until `utmost` accepts the union.
- `pcheck.py SPEC FILE`: sampled closure check (stars 0 to 2 times, `.*` a
  few words); it agrees with `utmost`'s exact check on the sets here and
  names the pattern and instance that leave.
- `complete.py SPEC FILE K P BLOCK...`: adds the generalized successor of
  each instance `pcheck` finds leaving, until none does. It made the M8
  sets close; on sets with many `.*` patterns it is slow (stopped after
  five minutes on `0LA1LB_1RC0LC_0LA0RD_1RB---` with 160 KB of patterns).
- `---1LB_1RC1LC_0LA1RD_1RB0RB.txt` (by hand, section 5) and
  `0LB---_1LC1LB_1RD1LA_1RB0RD.txt` (`bclosed.py ... 6 6 0 40000 0 1`,
  section 6): the two pattern closed sets the TSV uses.

When the orbit route pays: on `0LB---_1LC1LB_1RD1LA_1RB0RD` the orbit set
was far smaller than the learnt one (14x21 against 80x24 patched), on
`---1LB_1RC1LC_0LA1RD_1RB0RB` the hand set likewise (32x17 against 73x89
patched-5). Both learnt sets were `patched`, joins of several candidates;
where the learnt set is a single small candidate (M8's 16x5) the orbit sets
came out larger and worse. So a `patched` source in `utmost rank`'s report
is the sign that a pattern closed set is worth building.

### Where the slice stands

- 14 `noclosed` N holes: 3 in `BounceBatch` already; **10 of the other 11
  rank with a frontier exempt** and join the `hE` group (right frontier: 6,
  left: 3 of them with left alone, `1LB---_0RC0LD_1RB1RA_0LB0LC` only with
  both); `1LB---_1LC0RC_0RD0LA_0RC1RB` ranks with none (section 7).
- No rank without an exemption, so no `NoclosedBatch`: on every machine
  here the obstacle is the frontier steps of a bouncer eating garbage, and
  the frontier visits grow with the input on the exempt side (section 4's
  table), so `hE` is a garbage measure per bounce (`4x2-bounce.md` §7).
- Data: `../data/4x2-noclosed-exempt.tsv` (per machine: closed set, sides,
  search, leftovers per mode, the `hE` frontier, visits) and
  `../data/4x2-noclosed-closed.tsv` (the closed sets as certificate
  fields). A rank row reproduces as, for example,
  `UTMOST_RANK_SIDES=<(python3 docket4x2/bdom.py sides b1.1.3.f) utmost rank
  0LB---_1LC0RD_1RB0LD_1RB0RA --sweep --exempt 'ABCD:.*[0]'`, plus `--lean
  M` for `M_decided_of_exempt`.
- No Collatz-like behaviour: every non-halting run seen is a translated
  cycler or a bouncer with a fixed block.
