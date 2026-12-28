# (4, 2): groups A and AT, the walk's macro steps (2026-12-28)

The 117 holes of groups A (59) and AT (58) of `../data/4x2-holes-groups.tsv`:
machines with a side where V passes and only the walk check A fails, left
after the bounds lane (`4x2-bounds.md`, "Where this leaves the group").
Each has exactly one A-failing side (`4x2-afail-holes.tsv`); for the AT
machines the other side is the one that passes with tails free.

Scratch (probes) is in the session scratchpad, `lane-macro/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Collatz watch

One line per machine whose round map has been looked at: the map, and
whether it is monotone (decidable) or Collatz-like.

## Log

### 1. The first case by hand [ran, hand]

`---0LB_1RC1LA_1RD0LC_1RB1LC` R (mirrored so visits go left; words nearest
cell first). The walk eats `(10)` blocks under a growing 0-run,
`C: 0^a (10)^(j+1) 1 -> C: 0^(a+3) (10)^j 1`, one walk step each. From
`C: 0^k 1`, by `k mod 6`: 0 -> `0^(k+1) 1` then halt; 1 halt; 2 escape;
3 -> `0^(k+1) 1`; 4 bounce, `C: 0^k 1 -> B: (01)^((k+2)/2)`, then the eating
round ends at `C: 0^(3k/2+2) 1`; 5 escape. Since `k = 6j + 4` gives
`3k/2 + 2 = 9j + 8 = 2 or 5 mod 6`, the round after a bounce always
escapes: **at most one bounce**, from any word of that shape. So the
termination is shallow (the round map is applied once); what the LP lacked
is a class that knows `(a + 3j) mod 6`, a residue of a linear form in two
run lengths, which the one-run classes (`0` mod 2..6) cannot see.
Collatz watch: round map `k -> 3k/2 + 2` on `k = 4 mod 6`, exits on the
other residues, applied at most once. Monotone.

### 2. A survey of the 117 by real walks [ran]

`survey.py` (scratch): 300 words a machine (random, and planted periodic
runs), a random right-entered state, the real walk up to 1500 steps (a step
adds one cell, so a walk past 1500 cells is counted as running on). The
largest number of steps before a halt or an escape (`maxend`), by machine:

| maxend | machines | what it suggests |
|---|---|---|
| 0 to 10 | 58 | every real walk ends within a few steps or runs on: the abstract cycles are spurious, the classes too coarse |
| 11 to 60 | 37 | rounds or long transients, a few of them |
| over 60 | 22 | bouncers and counters (`---0LB_1LC0LC_1RD1LA_1RC0LD` R 236, `1LA0LB_0LC0RD_0RA---_0RB1RD` L 1364) |

So half the group is not bouncers at all: real walks are shallow, and what
fails is the precision of the abstract walk.

### 3. A gap in the candidate classes: exact tails times counted runs [ran]

`---0LB_1RC1LB_1RD0RA_0LB0RC` R: every real walk halts within two steps.
From `B: 1^k X`, `k = 2 mod 3` goes to `B: 1^(k+1) X` and halts, every other
`k` halts at once; the abstract self-loop `B:1111|1` is the count mod 3 the
classes do not keep. With the 1-run counted mod 3 V' fails (a sub-visit
after unbounded growth: the tails are not the blank word alone), and the
bounds lane's tails candidate took only runs counted mod 1. The product of
the two, `run_class((1,), K2=1, mod=3)` times the exact tails (2 words,
`sim` 1), passes extcert's plain check (no weights) at K = 3 at once.

### 4. The candidate search over the gap, and the N lane's refined ranks [ran]

`macsearch.py` (scratch): `lpcert.attempt` (plain walks pass with zero
weights) over the classes the bounds lane did not try, in this order: one
symbol's runs counted mod 2 to 6 (K2 1, 2), each times the exact tails when
those are finite (R the tail classes, `sim` the longest), then without;
multi-cell runs at a fixed phase counted mod 1 to 3; chains of two runs
(`runcert.free_chain` with two stages, counts mod 1, 2, 3, 6); windows of 4
and 5 cells after a run. K = 3 and 4, 70 s a side.

- Pilot on 8 sides: 2 pass, both `run 1 mod 3 x tails`
  (`---0LB_0LC1RD_1RB1LC_0RB1RA` R, `---0LB_0RB1LC_1RD1LA_1LB1RD` L), at
  the 49th try, under a second each.
- The N lane's `utmost rank SPEC --refine PATTERN` (closed set and rank over
  the product of the side automata with a pattern's; certificates need no
  new Lean): on 6 sides of this group, patterns `A:(u)*[0]`, `A:[0](u)*`
  from the walk's blocks (cycle blocks, real-walk blocks, 10, 1, 0, 100,
  110), 10 s each, 14 to 16 patterns a side: 0 of 6. Stopped there to keep
  the Mac for the search above. The clean bouncer of section 1 with
  `A:[0](10)*`, `A:(01)*[0]`, `A:(0)*[0]`, `A:[0](0)*`, `A:(10)*[0](01)*`
  at 20 s: no rank (50 to 103 class transitions left with no strict level).

### 5. The first batch, kernel-checked [ran, kernel]

`docket4x2/maccert.py` is the search of section 4 as a generator (candidates,
`--search`, `--emit` to `lean/Generated/ExtentMac/`, `--proved`); the
certificates are lpcert.py's rows, so `extcert.lean_entry` emits them and
`Extent.decided` needs no new Lean. Lake target `ExtentMacBatch` (root
`lean/ExtentMacBatch.lean`).

- First 46 sides searched (the pilot's 8 and batch 1's 38): **10 pass**,
  `../data/4x2-mac-pass.tsv`. Seven are a 1-run counted mod 2, 3 or 4 times
  the exact tails, one a 0-run mod 2 times the tails, one a 1-run mod 2
  with every class a tail (`---0LB_1RC0LD_0RB1RB_0LA1LD` R), all within the
  first 60 tries and mostly under 2 s.
- `lake build ExtentMacBatch`: 2 parts (0.66 MB), 34 s wall on the Mac with
  Utmost.Extent's olean cloned from the main checkout; **all 10 pass**.
  `#print axioms` on the 10 `_decided` theorems: `[propext, Quot.sound]`.
  Proved list `../data/4x2-mac-proved.tsv`.
