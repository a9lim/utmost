# A halting `3x+1` machine at `(2, 6)`, `(2, 5)`, `(3, 3)` or `(2, 4)`

Lane notes of 2026-12-28 (Claude). Target: a machine at one of the
symbol-heavy `c` cells below Madison's unary antichain `(7, 2)`, `(4, 3)`,
`(3, 4)`, `(2, 7)`, halting from a family of starts indexed by `n ≥ 1`
exactly when the `3x+1` orbit of `n` reaches 1. `(6, 2)` and `(5, 2)` are
the "Collatz below C" lane's (`collatz-below.md`); `(4, 2)` the holes
lanes'. Scripts in `decidability/collatz-symbols/`. Marks: [ran], [hand],
[read], [lean], [open], [dead]. Newest at the bottom.

## Log

- Start. Read `collatz-unary.md`, `collatz-small.md`, `collatz-7x2.md`,
  `collatz-below.md` (sibling, just started: S-chain enumeration at
  `(5, 2)`, `(6, 2)`).
- `(2, 4)` and `(3, 3)` in the sibling's S-chain family (`schain.c`, copied
  unchanged): `(2, 4)` empty for `N = 12`, head on the first cell (75.6M
  nodes, 42 s) and on the blank left (63.6M nodes, 34 s) [ran].
- A wider family, `collatz-symbols/merge.c`: `R_n` is the run from `S(n)`;
  `R_1`, `R_2` halt, and every other `R_n` (all `n` with orbit max
  `≤ Mmax`) reaches a configuration, equal up to translation, that
  `R_{T(n)}` (or `R_{T²(n)}`) has before `R_{T(n)}` itself merged on. So
  `R_n` halts iff `R_{T(n)}` does, and no canonical form is assumed:
  Madison's `(7, 2)`, `(4, 3)`, `(3, 4)` and `(2, 7)` all pass with `C1 = 3`
  (budget `C1 V² + 200`), and a perturbed `(2, 7)` fails. Hash of the
  translated tape mod `2^61 - 1` with the state.
- `(2, 4)` in the merge family, head on the first cell of `1^n`,
  `Mmax = 26`, `J = 2`, `C1 = 4`: empty, 44.3M nodes, 65 s [ran].
- `(2, 4)` merge family, other starts: head on the blank left (40.0M
  nodes), `1^(n-1)` from the first cell (16.6M), `1^(n-1)` from the blank
  left (14.9M): all empty [ran].

## A nine-entry `(2, 5)` simulator [ran, hand]

Store `w = v + 1`. Then `w` odd goes to `ceil(w/2)` and `w` even to
`3 (w/2)`: both branches start with a halving that rounds up, and the
even branch triples the half with no correction. Madison's `(2, 7)` bounce
with a blank gap in place of her separator `4`:

    4RB2RB0RA0LB---_1LA3RB0RA1LB1RB        (A, 4) free

- `A1 → 2RB` marks, `B1 → 3RB` / `B3 → 1LB` walk a bounce out and back,
  `B0 → 1LA` fills the gap (or the blank end), `A3 → 0LB` makes the new
  gap, `B2 → 0RA` erases the mark. A round takes two units off the left
  block and puts one past the gap.
- Odd end: `A` marks the last unit, `B` fills the gap, `A2 → 0RA` erases
  the mark: `S(ceil(w/2))`.
- Even end: `A` stands on the gap. `A0 → 4RB` starts her tripling cycle
  (`B0 → 1LA`, `A0 → 4RB`, a bounce, `B4 → 1RB`, two bounces; one unit off
  the left, three on), and its last cycle runs straight into the next
  halving: `S(3 w/2)`.

From `[A]1^w`, `w = 2 … 11`, the plain blocks the run passes are exactly
the orbit in `w`: `8, 12, 18, 27, 14, 21, 11, 6, 9, 5, 3, 2, 3, 2 …`
(`v = 7 → 11 → 17 → … → 1 → 2 → 1`). Nine entries, five symbols, no halt:
the run from the value 1 (`w = 2`) loops `2 ↔ 3` and drifts right two
cells a loop. `(A, 4)` is the tenth entry and the only place left for a
halt, and `A` never reads a 4. The `2 → 3` step (`h = 1` tripling) is,
cell for cell, the last cycle of every tripling, and the `3 → 2` step is
an ordinary odd end, so neither value can be seen locally.
- `(3, 3)` in the S-chain family (`schain 3 3 12`, head on the first
  cell): empty, 2.80G nodes, 28.6 min on one core [ran]. The blank-left
  start is running.

## Where the halt has to come from (hand, checked by seeded runs)

The core's primitives give, from the odd end (`A` on the mark, `ceil`
units contiguous to its right) and from the even end (`A` on the gap or
separator, `h` units to its right), these results and no others with one
entry:

- odd end: `ceil` (`A2 → 0RA`), `3 ceil` (marker there), `3 ceil + 1`
  (`A2 → 0RB`, or a separator there), `ceil + 3` (`A2 → 0LB`);
- even end: `h` (skip it), `3h` (marker), `3h + 1` (keep the separator,
  or a blank there).

Storing `x = v + c` (`c` odd; `c` even loses the parity) needs even
`→ 3h + (1 − c)/2` and odd `→ ceil + (c − 1)/2`. So `c = −1` (the
simulator above) is the only shift these primitives reach. (All four of
Madison's machines store `x = v`, `c = 0`.) `c = 1` (`x = v − 1`) would
halt for free, since in the gap
design the empty block runs `A0 → 4RB`, `B0 → 1LA` and lands `A` on the
4, but it needs `floor` at the odd end: the unpaired unit thrown away.
The bounce fills the gap before `A` sees the mark, so that unit is already
on the far side, and no single entry takes it back.

Seeded runs of `merge.c` (core entries fixed, the rest free), inputs
`1^(n+1)`, `1^n`, `1^(n−1)`, head on the first cell or the blank left,
all empty [ran]:

- gap core at `(2, 5)` (`A1 A3 B0 B1 B2 B3` fixed): 4.7k–9.4k nodes each;
- gap core at `(2, 6)`: 0.64M–1.32M nodes each;
- separator core (her `(2, 7)` halving: `A1 A3 B0 B1 B2 B3 B4`) at
  `(2, 6)`: 0.16M–0.39M nodes each.
- Bounce-only seeds at `(2, 6)`, input `1^(n−1)` (the `x = v − 1` encoding,
  where the empty block would halt): only `B0 → 1LA`, `B1 → 3RB`,
  `B3 → 1LB` and the new gap `A3 → 0LB` fixed, the other eight entries
  free: empty, 224M nodes (13 min). With a separator (`A3 → 4LB`,
  `B4 → 1LA`) and seven free: empty, 25M nodes [ran].
- Same bounce-only seed with `x = v + 1` (`1^(n+1)`): stopped at 386M
  nodes (14 min, the Mac's share) with nothing; finished on jobe (below).
- A floor-halving design for `x = v − 1` with a right terminator (input
  `1^(n−1) 2`, `merge.c`'s `ENDSYM=2`): `A1 → 4RB` marks the left unit, `B1 →
  3RB` walks right, `B2 → 0LA` eats the terminator, `A3 → 2LB` puts it back
  one cell in (the unpaired unit is what gets dropped, so the result is
  `floor`), `B3 → 1LB` walks back, `B4 → 3RA` keeps the mark as a 3. The
  half collects on the left as 3s. Seeded at `(2, 6)` and `(2, 5)` with
  those entries fixed, inputs `1^(n−1)`, `1^n`, `1^(n+1)`: empty, 15k–8.2M
  nodes [ran, dead]. The near misses that survive the small tests
  (`NEAR=12`, e.g. `5LB4RB3RA2LB5LB1RZ_4RA3RB0LA1LB3RA0LA`) halt on every
  input (`forms.py`: n = 1 … 12 all halt), so the merge test passes them
  only while the orbit max is small, and they die at n = 17 or 24 for any
  budget.
- Where the four Madison machines spend entries [read]: `(4, 3)` uses all
  twelve (eleven moves and the halt); `(3, 4)` ten moves, the halt and one
  unread entry (`B3`); `(2, 7)` twelve moves, the halt and one unread
  (`A6`). Her `(3, 4)` restricted to the symbols 0–2 is nine moves, every
  entry of a `(3, 3)` table: the symbol 3 is only the left-end marker
  (blank → 3 → 1 → 2) and the halt. So at `(3, 3)` the parity sweep fits
  exactly and the marker and the halt are what's missing, the same shape
  as the `(2, 5)` simulator above (nine moves, the halt has no reachable
  entry) and the sibling lane's eleven twelve-move `(6, 2)` simulators.
- `(3, 3)` S-chain, head on the blank left of the block: empty, 2.61G
  nodes, 27.9 min [ran]. Both starts are now empty at `(3, 3)` in the
  S-chain family.
- `(2, 4)` merge family with input `1^(n+1)` (`x = v + 1`), head on the
  first cell (77.4M nodes, 104 s) and on the blank left (64.0M, 86 s):
  empty [ran]. So `(2, 4)` is empty in the merge family for all six starts
  (`1^(n−1)`, `1^n`, `1^(n+1)`, either head position), `Mmax = 26`,
  `C1 = 4`.
- `merge.c` now checks a seed's row lengths (a seed of the wrong length
  had been read past its end; the `(2, 5)` gap-core seeds above were
  rerun with the check and give the same 4.7k–9.4k nodes, empty).
- `check25.py` [ran]: the nine-entry `(2, 5)` simulator takes `[A]1^w` to
  `[A]1^U(w)` (`U(w) − 1 = T(w − 1)`) as its next plain form for every
  `w = 2 … 300`, in at most `2.75 w²` steps a round.
- `(2, 5)` bounce-only seeds (`B0 → 1LA`, `B1 → 3RB`, `B3 → 1LB`,
  `A3 → 0LB` fixed, six entries free), all six starts: empty, 0.56M–1.60M
  nodes each [ran, jobe].
- `merge.c` has `HALTK=K` for the sibling lane's slack: "reaches 1" is
  "enters `{1 … K}`", since every `v ≤ K` reaches 1, so each `n ≤ K` only
  has to halt (by any route; budget from its orbit max and depth) and the
  merge test starts above `K`. This admits machines whose small blocks
  are degenerate, such as one that detects `v ≤ 4` rather than `v = 1`.
  Madison's `(2, 7)` passes with `K = 2, 4, 8`. Under `K = 8`: `(2, 4)`,
  head on the first cell of `1^n`, empty (44.4M nodes, 79 s); the gap core
  at `(2, 5)` (4.7k–9.5k nodes) and `(2, 6)` (0.64M–1.35M) empty for all
  six starts [ran].
- `(2, 4)` merge family under `HALTK = 8`, the other five starts: empty
  (`1^(n+1)`: 77.5M and 64.0M nodes; `1^n`, blank left: 40.0M; `1^(n−1)`:
  16.9M and 15.1M) [ran]. So `(2, 4)` is empty in the merge family for
  all six starts, strict and with the slack. What's left at `(2, 4)` is
  outside the family: designs whose tape never returns to a configuration
  of a fresh start (junk that accumulates), non-unary encodings, or rounds
  slower than `4 V²`.
- Prior-art check (Grok, X and web, 2026-12-28) [read, not verified]: no
  halting exact `3x+1` machine posted at `(2, 6)`, `(2, 5)`, `(3, 3)`,
  `(6, 2)` or `(5, 2)`. Madison (`@bnuuybrained`) posted her `(4, 3)`,
  `(3, 4)`, `(2, 7)` on 2026-12-27 and wrote that `(6, 2)` "feels"
  possible; no machine. bbchallenge forum hits are Collatz-like cryptids,
  not exact simulators.
- `(2, 6)` as her `(2, 7)` with one symbol merged (the brief's probe;
  `mergesym.py`): for each `i → j` (`i = 2 … 6`), writes of `i` become
  `j`, the `i` entries go, entries where `i` and `j` disagree are freed,
  and up to one more entry is freed; each seed through `merge.c`, head on
  the first cell, inputs `1^(n+1)`, `1^n`, `1^(n−1)`, strict and
  `HALTK = 8`: 321 seeds a pass, nothing found, no timeouts [ran]. (The
  merge `4 → 0` is the gap design above.) Up to two more entries freed,
  `1^n`, strict: 1,600 seeds, nothing (5.7 min) [ran].
- `(2, 6)` bounce-only seeds, head on the first cell [ran, jobe]: gap
  (eight free entries), `1^n`: empty, 396M nodes; separator (seven free),
  `1^n`: empty, 44.7M; separator, `1^(n+1)`: empty, 59.7M. The gap seed
  with `1^(n+1)`, the simulator's own encoding: half the tree done
  (272M nodes), empty, the rest running.
- A right wall gives the floor [ran, hand]. Put a 5 after the block
  (`ENDSYM=5`) and let `B5 → 5LA` turn back without filling: the first
  round of a halving then adds nothing, so the odd end yields
  `floor(x/2)`, which is what `x = v − 1` needs, and the empty block is
  `[A]5`, so `A5` is a natural halt (from `x = 1`, i.e. `v = 2`, the run
  reaches `[A]5` too). With the simulator's other entries,
  `4RB2RB0RA0LB---1RZ_1LA3RB0RA1LB1RB5LA`, the even end `x = 2h` goes to
  `3(h − 1) − 1 = 3h − 4` (`forms.py`, `h = 2 … 8`), and `x = v − 1`
  needs `3h + 1`: the wall costs the tripling a unit too, and the start
  of the tripling has no entry left to make up the five. Seeds with the
  wall halving fixed (`A0`, `A4`, `B4` free; and with `A2`, `B0` freed
  as well): empty for `1^(n−1)`, `1^n`, `1^(n+1)`, strict and
  `HALTK = 8`, 0.4k–0.53M nodes. The bounce with the wall (`B0 B1 B3
  B5 A3` fixed), `1^(n−1)`: empty, 80.3M nodes; the other starts are on
  jobe.
- `(3, 3)` merge family, full enumeration, input `1^(n−1)` (`x = v − 1`,
  where the empty block is the natural halt), strict: empty with the head
  on the first cell (1.106G nodes) and on the blank left (0.971G) [ran,
  jobe, 8 shares each, ~15 min a share]. Under `HALTK = 8`, head on the
  first cell: empty, 1.150G nodes [ran, jobe].
- `(3, 3)` merge family, full enumeration, input `1^n` (`x = v`, all four
  of Madison's machines' encoding), head on the first cell, strict: empty,
  1.94G nodes [ran, jobe]. Not run: `1^n` from the blank left, `1^n` under
  `HALTK = 8`, `1^(n−1)` from the blank left under `HALTK = 8`, and
  `1^(n+1)` (where, by the degeneracy argument above, a halt is least
  likely). About 2 CPU-hours each on jobe.
- `(2, 5)` walk-only seeds (only `B1 → 3RB` and `B3 → 1LB` fixed, eight
  entries free, so every bounce design with `B` as the walker), head on the
  first cell, strict: empty for `1^(n+1)` (501M nodes), `1^n` (369M) and
  `1^(n−1)` (135M) [ran, Mac, 4 shares each, ~4 min]. Nearly all branches
  die at `n = 1` (no halt) or `n = 4`.
- Stopped at 00:57 EST with the rest unrun, jobe being saturated (luna's
  browser runs at nice 0, load 70): the `(2, 6)` gap bounce-only seed
  with `1^(n+1)` is half done (272M nodes, empty); the wall bounce seed
  with `1^n`, `1^(n+1)`, and under `HALTK = 8`, was not run. jobe's
  scratch is `~/scratch/collatz-symbols` (`tasks2.txt`, `one2.sh`, `out/`;
  a task with a `.lock` and no `.done` was cut or killed).

## Where this leaves the four cells

- `(2, 4)`: empty in the merge family, all six starts, strict and
  `HALTK = 8` [ran].
- `(3, 3)`: empty in the S-chain family (two starts) and in the merge
  family for `x = v` and `x = v − 1` from the first cell (and `x = v − 1`
  from the blank left, and under `HALTK = 8`) [ran]. Her `(3, 4)` needs its
  fourth symbol for the left-end marker and the halt [read].
- `(2, 5)`: an exact simulator exists with nine entries and no halt
  [ran]; every bounce design with `B` walking is empty for the three
  offsets [ran]; the full enumeration (over 3 CPU-hours per start in the
  merge family, about 4.5 in the S-chain) is the open check.
- `(2, 6)`: empty in every seeded family tried (gap, separator, wall,
  floor terminator, `(2, 7)` with a symbol merged, bounce-only) [ran];
  full enumeration out of reach.
- What every family here leaves out: tapes that never come back to a
  configuration of a fresh start (accumulated junk), non-unary encodings,
  and rounds slower than `4 V²`.
