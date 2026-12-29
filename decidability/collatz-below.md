# A halting `3x+1` machine below the `C` frontier

Lane notes of 2026-12-28 (Claude). Target: a machine at `(6, 2)`, `(5, 2)`,
`(3, 3)`, `(2, 6)`, `(2, 5)` or `(2, 4)` whose halting on a family of starts
indexed by `n ≥ 1` is exactly "the `3x+1` orbit of `n` reaches 1", below
Madison's unary antichain `(7, 2)`, `(4, 3)`, `(3, 4)`, `(2, 7)`. `(4, 2)` is
left to the holes lanes. Scripts in `decidability/collatz-below/`. Marks:
[ran], [hand], [read], [lean], [open], [dead]. Newest at the bottom.

## Where it stands

No halting `3x+1` machine found below the frontier. What the probes say
for `(6, 2)` and `(5, 2)`, in the families searched (below):

- **Simulation costs twelve entries, the halt a thirteenth** [ran]. Eleven
  never-halting exact `3x+1` simulators turned up at `(6, 2)` (three with
  the value as `1^v`, eight as `1^(v+1)`), in at least three
  architectures, and every one reads all twelve entries on values ≥ 2.
  A halt needs an entry the simulation of large values never reads (in
  Madison's `(7, 2)` that is `F0`, in a state whose other job is one
  skip), and none of these has one; no halting machine turned up in any
  family. So within these families `(7, 2)` is optimal, and the halt is
  what forces the seventh state.
- **`(5, 2)` holds no exact simulator at all** in these families, halting
  or not, and `(4, 2)` none either (full enumeration at four states).
- The families: a value is a block `1^(v+c)`, `c ∈ {−1, 0, +1}`, with
  the head in state A on its first cell or on the blank left of it (the
  right side is the mirror image), and every halving result passes
  through that form ("S-chain"; Madison's `(7, 2)`, `(3, 4)` and `(2, 7)`
  are of this kind); or a lone 1 with the head `v + c` cells to its right
  (the `(4, 3)`'s shape), `c ∈ {0, +1}`; and with the slack "halt on
  entering {1..K}" for K = 4, 8. Each was searched as halving cores (all
  tables that halve the even inputs, by tree enumeration) then extended
  to the odd inputs with the free entries and new states. Covered: cores
  of up to five states with any number of entries in every convention,
  and for `1^v` with the head on the block also six-state cores of up to
  10 entries. Not covered: six-state cores of 11 entries (possible only
  if S(2) itself halts) and of 10 in the other conventions, other shapes
  of rest configuration, non-unary encodings.
- Budgets: a segment may take 6M² + 200 steps (M its largest value) in a
  window of 4M + 40 cells; the simulators found take 1–1.7 M².
- Mira's 2026-12-06 post ("a 6-state TM halts on every unary input, but
  PA cannot prove this", `prior-art-2026.md`) is a different kind of
  machine (no `3x+1`), not checked.

## Log

- Start. Read `collatz-7x2.md`, `collatz-unary.md`, `collatz-small.md`.
- Madison's `(7, 2)` traced on 6 and 7 [ran]. Round = A erases the kept
  cell, B skips the next (the new kept cell), C erases rightward to the
  gap and fills it, D leaves the cell left of the gap (the new gap), E/A
  refill leftward alternating; the state that meets the kept cell is the
  parity. Halving round: L -2, R +1. Tripling alternates a G-round (B0
  extends L by one on the left, F skips, G sweeps and fills two: L -1,
  R +2) and a C-round (B1 skips the extension: L -1, R +1); B tells them
  apart by the left neighbour of the kept cell. F's only jobs are the
  skip into G and the halt. Halving alone uses five states (A B C D E).
- Plan: a TNF enumeration of the "S-chain" family (every halving result
  appears as `[A]1^v` with all else blank, `S(1)` halts), which contains
  Madison's `(7, 2)`, `(2, 7)` and `(3, 4)`, as a probe at `(5, 2)` and
  `(6, 2)`; `collatz-below/schain.c`.
- `schain.c` works [ran]: Madison's table passes `n ≤ 30`; with `F1`,
  `G0`, `G1` free it finds hers and four variants (`G1` = `1RC`, `1RE`, or
  `G0` = `1LE`), not yet checked further. Blind TNF is the full tree,
  though: at `(4, 2)` 25M nodes and nothing found in 12 s, and nearly every
  branch dies only at the first test, after reading all eight entries
  (the test's run wanders until its budget). So `(5, 2)` is ~10^9+ nodes
  and `(6, 2)` out of reach blind [ran]; seeded searches are cheap.
- Seed 1 [ran, dead]: Madison's A–E rows (the halving core: `A0 A1 B1 C0
  C1 D0 D1 E0`) kept, `B0`, `E1`, `F0`, `F1` free at `(6, 2)`: 4,076
  nodes, nothing passes `n ≤ 30` (dies at n = 1, 3, 5). So her halving
  core with one tripling state is not enough.
- Seed 2 [ran, dead]: the same A–E core with any one or two more of its
  entries freed (36 seeds, 77 s): nothing.
- Seed 3, "drop a state" [ran, dead]: Madison's `(7, 2)` with one state
  B…G deleted (its row gone, entries that pointed at it freed, the rest
  renamed) and up to three more entries freed, every value tried at
  `(6, 2)`: nothing passes `n ≤ 30` (67 s for three freed). So no
  six-state machine of the S-chain family lies within three entries of
  hers once a state is gone.
- Halving cores [ran]: four states are enough to halve. Even tests only
  (`S(2k) → S(k)`, k ≤ 15) at `(4, 2)`: 121 tables, e.g.
  `1LA0RB_---1RC_1LD0RC_0LA0RA`, which is Madison's halving with her
  refill pair A/E merged into one A: the alternation is what costs the
  fifth state, and it buys the parity. Only 11 of the 121 leave an entry
  unread on even inputs (the only place an odd input could diverge);
  each extended by two free states at `(6, 2)` (~25k nodes each):
  nothing.
- How Madison's `(7, 2)` spends states, for the record: A/E are one
  refill split in two for parity; B is the skip that keeps the wall (the
  refill reads 0s and needs a 1 to stop on); D is the skip that leaves
  the new gap; C the erase sweep; F the skip into G plus the halt; G a
  second erase sweep whose only difference from C is filling two cells
  at the gap. The end of the halving pass (`D1`) and of the tripling
  pass (the G-round at L = 1 runs on through R) need no entries of their
  own.
- Running on jobe: 5-state halving cores (even tests, 4 processes).
- 5-state halving cores [ran, jobe, 4 × ~10 min, 5.2 × 10^9 nodes]: even
  tests `S(2k) → S(k)`, k ≤ 15, budget 6M² + 20: 23,560 tables, of which
  2,575 leave an entry unread on even inputs. Each extended to six states
  (`extstat.py`: the core as seed, its unread entries and a sixth state
  free, all tests n ≤ 30): **nothing passes** [dead]. Since a five-state
  machine is a six-state one with a state unused, this also empties
  `(5, 2)` for the family. So: no S-chain machine at `(5, 2)`, and at
  `(6, 2)` one would need all six states for halving alone, leaving the
  odd inputs only the entries the even runs never read. (Bounds: segment
  budget 6M² + 200, head window 4M + 40; Madison's segments cost 0.5–1.3 M².)
- Positive control [ran]: Madison's A–E core is among the 23,560, and
  `extend.py` (since folded into `extstat.py`) at seven states returns
  her table and its four variants.
- **Without the halt** [ran]: the same 2,575 cores extended to six states
  with the test n = 1 dropped (S(2) may go to S(1) and nothing is asked of
  S(1)): two tables pass, both from the core
  `0RA0RB_1LC1RB_---0LD_0LA1LE_---1LD`:
  - `M1 = 0RA0RB_1LC1RB_1RF0LD_0LA1LE_0LC1LD_0RB1RD` takes S(n) to the
    right S form for every n = 2 … 300, and S(3) goes to S(5), so odd
    values show as S forms too. It has no halt and reads all twelve
    entries for n ≥ 2; S(1) is a translated cycler (`[A]1` → `1[A]1` in
    5 steps, reading A1 B0 C0 F1 D0). So `(6, 2)` holds an exact,
    never-halting `3x+1` simulator in this family, and what it lacks is
    exactly one entry for the halt.
  - `0RA0RB_1LC1RB_1RB0LD_0LA1LE_1LF1LD_0RF1RA` fails (S(1) → S(4), and
    no S form from 255 within 10^7 steps).
  Without n = 1 the deaths are almost all at n = 3: tripling, not the
  halt, is what the cores cannot fit.
- Blank start [ran, jobe]: the same with the head starting (and resting)
  on the blank left of the block: 28,590 cores, 3,046 with an unread
  entry; with the halt, nothing at six states; without it, `M1` again
  (its `A0 = 0RA` walks onto the block) and its failing sibling.
- `(5, 2)` without the halt [ran]: the 2,575 cores at five states, n = 1
  dropped: nothing. So in this family `(5, 2)` has not even a
  never-halting exact simulator; `(6, 2)` has one (`M1`) and no room left
  for a halt.
- M1 by hand [hand, from traces]: a design with a non-erasing right walk.
  Halving round: `A1` erases the first cell, `B1` walks right, `B0` fills
  the gap, `C1` erases the last cell (the new gap), `D1`/`E1` sweep left
  alternating, `D0` (even) steps left and `A0` walks right over blanks to
  the block. End of a halving pass is free (when L = 2, `C1` lands `D`
  on the blank and `A` walks to the result). Halving reads `A0 A1 B0 B1
  C1 D0 D1 E1`; odd inputs diverge at `E0` (odd arrival), and tripling
  uses `E0 C0 F0 F1`: `C0` writes a marker two cells left of the block,
  which the next round folds into the block (so the block grows two cells
  on the left while the gap moves one on the right). The only other read
  of `C0` is `S(1)`: `A` erases the lone 1, `B0` appends, `C` reads a
  blank. If tripling could avoid `C0`, `C0` would be the halt. Seeded
  searches with `C0`, `F1` or `D0` made the halt and up to five (`C0`) or
  four other entries freed: nothing [ran, dead].
- Running on jobe: halving cores with the value stored as `1^(v+1)` and
  `1^(v−1)` (OFFSET ±1; for −1 the value 1 is the blank tape and halts).
- Six-state halving cores reading at most 9 entries [ran; `MAXDEF`
  option; 8 entries: 2 × 10^8 nodes, only 4- and 5-state cores; 9
  entries: 2.5 × 10^9 nodes on jobe, 3,154 cores of which 579 use all six
  states]. Extended with the halt: nothing. Without the halt, two more
  never-halting exact simulators, both from six-state cores and both
  faithful at 1 (S(1) → S(2) → S(1)), checked n ≤ 200 [ran]:
  - `M2 = 1LC0RB_1LF1RA_0RE0LD_0LA1LE_0LF0RA_1LD1LB` (core
    `1LC0RB_1LF1RA_0RE0LD_0LA---_---0RA_1LD---`, odd inputs take D1 E0 F1)
  - `M3 = 0RA0RB_1LF1RC_1LD0RB_0LF0LE_0LA1LD_1LE1LB`
  Both read all twelve entries for n ≥ 2. So three twelve-entry exact
  simulators, and every one is a halt short. The case left in the family:
  six-state cores of 10 or 11 entries. Ten leaves one entry where the
  odd inputs diverge and one for the halt; eleven works only if S(2)
  itself halts inside the core (the even tests allow it), leaving the one
  free entry to the odd inputs.
- Value stored as `1^(v−1)` (OFFSET −1; the value 1 is the blank tape,
  which has to halt) [ran, jobe]: 1,009 five-state cores; with the halt,
  nothing at six states; without, nothing either.
- `schain.c` now resumes a run at the branch point (same output, 27%
  faster at `(4, 2)`), and has `REST=D`: the value is a lone 1 with the
  head `v + OFFSET` cells to its right in state A (the shape of the
  `(4, 3)`'s `Q(z) = 1 0^z [C0]`, which in two symbols is Madison's
  mid-round picture: kept cell, erased run, head at the gap). Four-state
  D cores: 0, 1, 12, 22 for OFFSET −2, −1, 0, 1; extended to six states
  with and without the halt: nothing [ran].
- M2 by hand [hand]: its right sweep alternates `A`/`B` erasing every
  other cell (parity in the alternation), and a left "zipper" compacts the
  kept cells; M3 is the same idea. So there are at least two
  architectures of twelve-entry simulators (M1's walk-and-refill, M2/M3's
  thin-and-compact), and in both the halt has nowhere to go.
- Running on jobe: five-state D cores for OFFSET 0 and 1.
- Value stored as `1^(v+1)` (OFFSET +1) [ran, jobe]: 32,178 five-state
  cores, 3,682 with an unread entry. With the halt: nothing at six
  states. Without it: eight more never-halting exact simulators (four
  mirror-ish pairs), each checked for v ≤ 150 and each reading all twelve
  entries for v ≥ 2 (`use2.py`):
  `1RF0LB_0LC1LE_0RC0RD_1LA1RD_0LA1LB_0RD1RB`,
  `1RD0LB_0LC1LE_0RC0RD_1LA1RD_1LF1LB_0RF1RC`,
  `0LB1RA_1RB1RC_1LD1LF_0RA0LE_0RD1LE_0LB0LF`,
  `0LB1RA_1RB1RC_1LD1LF_0RA0LE_0RD1LE_0LD0LF`,
  `0RB1LA_1LB1LC_1RD1RF_0LA0RE_0LD1RE_0RB0RF`,
  `0RB1LA_1LB1LC_1RD1RF_0LA0RE_0LD1RE_0RD0RF`,
  `1LA1LB_1RC1RF_0LE0RD_0LC1RD_0RA1LE_0RA0RF`,
  `1LA1LB_1RC1RF_0LE0RD_0LC1RD_0RA1LE_0RC0RF`.
- **The pattern so far** [ran]: eleven never-halting twelve-entry exact
  simulators at `(6, 2)` across the conventions, none with an entry to
  spare, and no halting one. In every family tried, simulation costs
  twelve entries and the halt a thirteenth.
- `(4, 2)` [ran]: the full S-chain enumeration at four states, all six
  conventions (start on the block or the blank left of it, OFFSET −1, 0,
  +1), with the halt dropped: nothing (16–30 M nodes each). Together with
  the five-state result this says no block-encoded exact simulator, halting
  or not, at four or five states in these families.
- A legitimate slack [hand]: "reaches 1" is the same as "enters {1..K}"
  for any K, since every v ≤ K reaches 1 by a finite check. So a machine
  may halt on any value ≤ K, and from S(v) with v ≤ K it only has to halt
  somehow; a Lean proof would take those finitely many starts by `decide`
  and the rounds for v > K as usual. This frees the degenerate small
  blocks, where an entry can be read that large blocks never read (M1's
  `C0` on S(1) is the shape of it). None of the eleven simulators has such
  an entry (`small.py`: every entry is read by about half of the values
  up to 200), so they don't convert, but a search under the slack is
  broader. `schain.c` has it as `HALTK=K` (for n ≤ K the budget covers
  the whole run to the halt). Running on jobe: five-state cores under
  HALTK = 4 and 8.
- Five-state D cores (lone marker, head `v + OFFSET` to its right)
  [ran, jobe]: OFFSET 0: 2,290 cores, 257 with an unread entry; OFFSET
  +1: 4,430, 481. Extended to six states with the halt: nothing; without
  it: nothing either. So the `(4, 3)`'s shape has no two-symbol
  simulator with a core of five states or fewer.
- `segcheck.c` [ran]: M1, M2, M3 checked segment by segment for every
  n = 2 … 3000 (S(n) reaches an allowed S form; 5.6–9.0 × 10^9 steps):
  no failure.
- HALTK = 4 [ran, jobe]: 1,899 five-state cores (they now have to halt
  from S(4), so the halt sits in the core), 146 with an unread entry;
  extended to six states: nothing.
- Madison's `(7, 2)` through `segcheck` for n = 2 … 3000: no failure
  (1.5 × 10^11 steps; her S forms come only after halvings, so segments
  are long). Positive control for the checker.
- Running on jobe: HALTK = 8 cores (half done), six-state halving cores
  with exactly 10 entries (MAXDEF = 10, four shares).
- HALTK = 8 [ran, jobe]: 1,996 five-state cores, 128 with an unread
  entry; extended to six states: nothing. All 128 die at n = 13, the
  first odd start the slack does not excuse, without reading a free
  entry: their odd behaviour is already fixed by the core, and wrong.
- Six-state halving cores of exactly 10 entries, value `1^v`, head on the
  block [ran, jobe, MAXDEF = 10, 2.8 × 10^10 nodes in four shares, ~35
  min each]: 50,211 cores of at most 10 entries, 26,632 using all six
  states. Extended with the halt: nothing. Without it: only M2 and M3
  again (their 9-entry cores are among these), so no simulator at all
  grows from a 10-entry six-state core.
- Blank start, OFFSET −1 [ran, jobe]: 706 five-state cores, 46 with an
  unread entry; with and without the halt: nothing.
