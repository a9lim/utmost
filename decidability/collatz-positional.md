# A halting `3x+1` machine below the `C` frontier, in a positional encoding

Lane notes of 2026-12-28 (Claude). Target: a halting exact `3x+1` machine at
`(6, 2)`, `(2, 6)`, `(5, 2)` or `(3, 3)` whose input is the number in a
positional (non-unary) code. The unary designs were searched by
`collatz-below.md`, `collatz-symbols.md` and `free-halt.md`; the earlier
positional machines at `(5, 3)`, `(4, 4)`, `(3, 7)`, `(2, 8)` and their dead
ends are in `collatz-small.md`. Scripts in `decidability/collatz-positional/`.
Marks: [ran], [hand], [read], [lean], [open], [dead]. Newest at the bottom.

## Where it stands

- **No positional table at `(6, 2)`, `(2, 6)`, `(5, 2)` or `(3, 3)`**, and
  by the count below none in the natural families. Positional designs sit
  one notch *outside* Madison's unary frontier at every cell (binary
  `(5, 3)` against `(4, 3)`, ternary `(4, 4)` against `(3, 4)`, `(2, 8)`
  against `(2, 7)`, binary on two symbols 12 states against 7), so the
  targets, a notch inside, are two notches away.
- **Why** [hand]: MSB-first passes can only divide and LSB-first passes
  multiply, so every round has a work pass and a way back. Binary needs
  three carry states for `x3` (carry 0 is not "done"), plus its own
  low-end state (it erases) and walker (it moves the other way): 5 states
  on 3 symbols, and on 2 symbols the carry sweep can't see the top
  without a digit code, which doubles the sweep's states. Ternary halves
  in 2 states, but with 2 states the walk back needs an alphabet `Q` of
  three symbols disjoint from the digits `P`, and the two ends cost a
  blank and a marker: 8 symbols. `(3, 3)`: the binary sweep alone takes 8
  of its 9 entries; ternary has no symbol left to mark the end. Section
  by section below (§1 binary, §2 ternary, §3 other forms, §4 a two-track
  design with no walker, which lands on `(3, 7)` again).
- **Checked by a seeded search at `(2, 6)`** [ran]: the ternary halving
  fixed and the other six entries free, 27 framings, merge test, 149.6M
  nodes: nothing (positive control: the `(2, 8)` relabelled is found).
- **Prior art** [read; four tables ran]: nothing positional posted at the
  targets. A ternary halting `(4, 4)` by u/WeCanDoItGuys (r/Collatz,
  2025-08-04) predates this repo's `(4, 4)` of 2026-12-26; it and the
  others found are listed below.
- Scripts in `decidability/collatz-positional/`: `sim.py` (simulator),
  `prior.py` (checks of the published tables), `tern2.c` (the seeded
  search; `tasks26.py`, `sel26.txt` its framings), `trace.py`.

## Log

- Start. Read `free-halt.md`, `collatz-below.md`, `collatz-symbols.md`,
  `collatz-small.md`. Gemini prior-art search running in the background.
- Baseline: the four positional machines of `collatz-small.md` (Lean in
  `lean/Decidability/Collatz/{M5N3,M4N4,M3N7,M2N8,Ternary}.lean`). All four
  store `m = n - 1`, so `n = 1` is the empty number (or, in the `(2, 8)`,
  a halving whose output is all zeros) and the halt is "the region is
  empty". Each sits one notch outside Madison's unary frontier: `(5, 3)`
  against `(4, 3)`, `(4, 4)` against `(3, 4)`, `(2, 8)` against `(2, 7)`.
  The targets are one notch inside it, so a positional table there would
  have to gain two notches on the best positional designs.

## Pricing, encoding by encoding [hand]

Counting entries the way `free-halt.md` does: an entry is spent when an
ordinary run reads it. Every design below has a work pass and a return
pass; what differs is which direction each arithmetic step can run in.
MSD-first transducers can only divide (halving with a remainder, 2
states); LSD-first ones can multiply and add (`3x + c` with a carry); a
shift is free in its own base. So binary does `/2` by erasing the low
digit and `3x+1` by a carry sweep, ternary does `x3` by appending a digit
and `/2` by a remainder sweep, and in both the head has to come back to
where the next round starts.

### 1. Binary, low end first (the `(5, 3)` design)

- **Carries.** `3x + c` from the low end has carry `{0, 1, 2}`: `C0 = {0 ->
  0 C0, 1 -> 1 C1}`, `C1 = {0 -> 1 C0, 1 -> 0 C2}`, `C2 = {0 -> 0 C1, 1 -> 1
  C2}`. Carry 0 is not "done": a later 1 still triples into a carry, so
  `C0` must sweep to the top. (I first thought `C0` could turn back at
  once, which would give a four-state `(4, 3)`; it can't, for this
  reason.) Three carry states is the minimum in every base `2^j` and in
  bijective binary (`{2, 3, 4}`) and negabinary (`{-2 .. 1}`), so 3 states
  is the floor for a one-cell-per-digit `x3` sweep.
- **The top.** `C1`, `C2` treat the blank past the top as a 0 digit
  (writing the final carry). `C0` never reaches the top: the carry out of
  a leading 1 is at least 1 (the `(5, 3)` proof's free `(B, blank)`). So
  the sweep is 8 entries on `{blank, 0, 1}`.
- **Low end `A`** (`m` odd: erase, stay; `m` even: erase, start `C1`;
  blank: halt) has to be its own state, because it erases and no carry
  entry writes a blank, and the walker `W` back to the low end has to be
  its own state, because it moves the other way. 5 states, 13 working
  entries, the halt and one free entry: the `(5, 3)` exactly.
- **At `(3, 3)`**: the sweep alone takes 8 of the 9 entries. Out by two
  states.
- **At two symbols**: with blank = digit 0, `C1` on a 0 can't tell an
  inner 0 (write 1, go on in `C0`) from the top (write 1 and stop), and the
  walker can't find the low end past trailing zeros. A digit code is
  needed. With fixed pairs (`1b`, Margenstern's code) each carry needs a
  state for the marker cell as well as one for the digit cell (`C1`, `C2`
  are blind on markers, `C0`'s marker read is the top test): six states
  for the sweep, before the walker and the low end. A variable-length
  code (`1` = 1, `01` = 0) changes length when a digit is rewritten. So
  binary on two symbols is at least 8 states by this count; the best
  published tables are 11 (no halt) and 12 to 13 (with it), see prior art
  below. Out at `(6, 2)` and `(5, 2)` by two or more states.

### 2. Ternary, high end first (the `(4, 4)`, `(3, 7)`, `(2, 8)` designs)

- **Halving.** Remainder `r` in `{0, 1}` sweeping from the MSD: digit `d`
  goes to `floor((3r + d)/2)`, `r' = (r + d) mod 2`; two states. In the
  `m` form, `m` odd ends with nothing to append and `m` even appends a
  digit 1. Michel's `(3, 4)` `M1` is this with a walker, 12 entries, no
  halt.
- **Two states** (`(2, k)`). Both states halve, and both read every input
  digit `P` moving right, so the walk back has to read an alphabet `Q`
  disjoint from `P`. `|Q| >= 3`: the walker must restore three output
  values, and even a walker that tracks the remainder backwards (given
  `r_{i+1}`, the pair `(r_i, e_i)` has three possibilities either way)
  needs three symbols. So six digit symbols. Then:
  - blank = `p0`: the halving cannot see the right end, so a marker `M`
    goes there, and the `x3` (append) grows the number by a cell at that
    end; every state reading the blank past `M` is a halving state on
    `p0`, so the marker cannot move out. Dead.
  - blank = `q0` (or any `Q` symbol): the end is read through a walker
    entry, which turns it into a digit, so both parities append and the
    map never contracts (for instance `N` even `-> 3N/2`, `N` odd `->
    3 floor(N/2) + 1`). Dead.
  - blank apart from `P` and `Q` (7 symbols): `A` and `B` both read the
    blank at the right end (each parity occurs) and move left, and the
    walker's turn at the left end needs a symbol it moves right on. A
    blank there is the right-end entry again; a `P` digit is a halving
    entry, whose output (a `Q` symbol) the next walker converts and walks
    past; a `Q` symbol keeps it walking. So a left marker: 8 symbols,
    which is the `(2, 8)`. Its zero test (`B` = "all outputs zero so far")
    and halt on the marker fit in what the marker already costs.
  So two-state ternary is at least `(2, 8)`; out at `(2, 6)` by two
  symbols, and it does not reach `(2, 7)` either.
- **Three states, three symbols**: three digits need three symbols, so
  the blank is a digit, and the halving can't see the right end (no
  symbol is left for a marker). Out.

### 3. Other forms [hand]

- **Binary from the high end**: `x3` MSD-first is not a sequential
  transducer (the carry into a place depends on the whole low part:
  `0101..01 x 3` against `0101..011 x 3`). Out.
- **Syracuse `(3x+1)/2^k`**: in binary it is the same low-end machine
  (erase while 0); in ternary it needs `k` halving passes. No saving.
- **Ternary with a short `+1` carry** (`N = n + 1`: `N` even `-> 3N/2`,
  append 0; `N` odd `-> ceil(N/2)`, a carry on the walk back): the walker
  then needs both states on `Q` (6 entries) and the ends are as in §2.
  Same floor.
- **Halving on the walk back (boustrophedon)**: in binary, a shift right
  MSD-first is a two-state halving, so the return pass after a carry
  sweep can halve (it ends knowing the dropped bit: `S1` goes straight
  into the next `C2` sweep, `S0` to the low end). Six states on three
  symbols, against the `(5, 3)`'s five, and on two symbols the sweep's
  top test is still missing. In ternary the walk back runs LSD-first,
  where halving is exact only for an even number, whose parity is not
  known until the top. No saving.
- **Base 6, base 3/2, mixed `2^a 3^b`**: base 6 makes `x3 = x6 / 2`, a
  second halving pass; base 3/2 makes `(3x+1)/2` an append but halving
  non-local (the language of representations is not regular); `2^a 3^b`
  is not closed under `+1`. None priced below the above.

So the positional designs I can price stand one notch outside the unary
frontier at every cell, the reason being the same in each: positional
arithmetic needs an alphabet the size of the base for the return walk (or
three carry states for `x3` in binary), where unary transport needs one
symbol. The targets are a notch inside, two notches from positional.

## Prior art [read, two tables ran]

Gemini search (2026-12-28; arXiv, bbchallenge wiki and forum, GitHub,
Stack Exchange, esolangs): **no positional exact `3x+1` machine posted at
`(6, 2)`, `(5, 2)`, `(3, 3)`, `(2, 6)`, `(2, 5)` or `(2, 4)`**, halting or
not. What it found, all above the targets:

- Michel 2014, *Simulation of the Collatz 3x+1 function by Turing
  machines* (arXiv 1409.7322): `M1`, ternary `(3, 4)`, no halt
  (`0LC1RA1RB2RA_3LC2RB3RA3RB_0RA1LC2LC3LC`, blank `0`, digits `1 2 3`);
  `M6`, ternary `(5, 4)` with a halt; `M7` (Margenstern 2000) binary
  `(11, 2)` in the `1b` pair code, no halt; `M8` binary `(13, 2)` with a
  halt; Margenstern's binary `(5, 3)`, no halt, cited.
- Mira-Cult `evaluator12`, binary `(12, 2)` with a halt, Lean-certified
  (`github.com/Mira-Cult/math`, `turing-machines/collatz/evaluator12`):
  LSB first, each bit `b` as `1b`, the number drifting two cells right a
  round.
- `machinedeturing.com` and `krs013/collatz-turing-machine`: binary `(6, 3)`
  with a halt; `lakshyaV-rshney/syracuse-turing-vectorised`: binary
  `(5, 4)`, no halt.
- u/WeCanDoItGuys, r/Collatz, 2025-08-04, "Two Turing machines that
  halt on an input if it enters the 1-4-2-1 cycle"
  (`reddit.com/r/Collatz/comments/1mhbqqe`; reddit refuses fetches, so
  read by Grok through pullpush and the search index, edited version):
  a binary `(6, 3)` and a **ternary `(4, 4)`**, both halting, the second
  "inspired by" Michel. The `(4, 4)`, in our numbering
  `0LD1RA1RB2RA_3LD2RB3RA3RB_0RA1LC2LC3LC_0RZ1LD2LC3LC` (blank `0`,
  digits `1 2 3`, start `A` on the MSD of `n`), is Michel's `M1` with a
  fourth state `D` that walks back from an even end and halts if every
  digit it passes is 0. So a halting ternary `(4, 4)` was public sixteen
  months before ours of 2026-12-26 (a different table); the cell is
  dominated by Madison's `(3, 4)` and carries no mark, but the credit
  line in `collatz-small.md` might mention it.

`prior.py` [ran]: `evaluator12` from `1b`-coded `n`, `n = 1 .. 1000`: its
rest forms are exactly the `T`-orbit and it halts on a blank tape after
1 (804,404 steps in all); Michel's `M1` from ternary `n`: its rest forms
follow the `T`-orbit for `n = 1 .. 1000`; WeCanDoItGuys's `(4, 4)`:
rest forms exactly the `T`-orbit and a halt right after 1, for every
`n = 1 .. 1000`; its `(6, 3)` (`0LB1RA2RA_1RZ0LB0LC_2RZ1LE2LF_0RA1LD2LE_2RA2LD1LF_1LE1LE2LF`
in our numbering, binary MSB left, `B` erasing trailing zeros at the low
end): the values at `B` on the last digit are the `T`-orbit and it halts
after it, `n = 1 .. 1000`. So on two symbols the best
positional table known is 12 states, against 7 unary; on four symbols 3
states without a halt, as in §2.

### 4. A two-track boustrophedon (no walker) [hand]

Binary, MSB left. `T(n) = (n >> 1)` for even `n`, `n + (n >> 1) + 1` for
odd `n`, and `n >> 1` is what a two-state MSB-first pass can write. So:

- pass right (MSB to LSB, state = the previous digit `p`): on an
  unmarked cell `(a, .)` write the marked pair `(a, p)`; at the right end
  the state is the parity.
- low end `Z`: on a marked pair `(0, t)` erase it and go on (halving;
  the cells left of it already hold `(x_i, x_{i+1})`, which is `n >> 1`
  and `n >> 2` aligned, so no re-pass is needed); on `(1, t)` it is
  exactly the adder's carry-1 entry.
- pass left (LSB to MSB, state = carry): on `(a, t)` write `(a + t + c)
  mod 2` unmarked. It ends at the MSB, which is where the next pass right
  starts, so there is no walk back.

The passes share two states (`P0 = K0`, `P1 = K1`) because they read
disjoint alphabets, and `Z` is a third state (it erases, and no adder
entry does). Symbols: blank, two unmarked, four marked (`Z` needs `a`,
the adder `a + t`, so all four pairs) = 7. So this design is `(3, 7)`,
the same cell as the walker design of `collatz-small.md`. On two states
the even branch (copy `t`) would need a third pass-left mode next to the
two carries.

## A seeded search at `(2, 6)`: the ternary halving fixed [ran]

`tern2.c` fixes the six halving entries (`A`, `B` = remainder 0, 1 on the
input digits `P`, writing `Q`, moving right) and leaves the other six
entries of a `(2, 6)` table free. The input is `V = n + c` in ternary, MSD
left, in `P`, with an optional prefix and suffix symbol, `A` on the first
cell. The test is `merge.c`'s (`R_1`, `R_2` halt; every other `n` with
orbit maximum at most 200, 120 tests, reaches a configuration that
`R_{T(n)}` or `R_{T^2(n)}` had before it merged), with configurations
compared up to translation and up to leading `P[0]` digits, sampled when
the head is at the left end. Positive control: the `(2, 8)` relabelled
(`P = 1 2 3`, `Q = 4 5 6`, marker 7, `c = -1`) passes, and is found again
with seven of its entries freed (397 nodes).

27 framings, chosen to cover the cases of §2: blank = `P[0]` with a `Q`
suffix marker (each of the three, `c = -1, 0, 1`); blank = `Q[0]`, `Q[1]`
or `Q[2]` with no prefix or a leading `P[0]` fence (`c = -1, 0, 1`).
**Nothing passes** (149.6M nodes, about 13 CPU-minutes on the Mac, three
processes at nice 12). Most branches die at `n = 1`; the deepest fail at
`n = 20` (case blank = `Q[1]`, `c = 0`, fence `P[0]`:
`5LB4RA4RB0RA1RZ4LA_0RA0RB5RA5RB3RB3LB`), and its trace (`trace.py`) is
a bouncing walk that halts on small inputs, not a simulator. Not run:
the other framings of `tasks26.py` (prefixes that are `Q` symbols,
suffixes in the blank-in-`Q` cases, the head one cell left), 312 in all
against the 27 here; and `(2, 7)`, where eight free entries make it about
a thousand times bigger.
- Compute note: a first `tern2` positive-control run, started before the
  test-order fix, spun in `ht_find` (a target test not yet run had an
  all-stale hash table) for about 28 minutes on the Mac until killed by
  pid; my earlier `pkill` pattern had named the absolute path and missed
  it. Its result is not used. The `NEAR=7` listing of the case blank =
  `Q[1]`, `c = 0`, fence `P[0]` framing finished: seven near misses, the
  deepest failing at `n = 20` (above) and `n = 12`
  (`0RB0RA0RB4RA5LA1RZ_4LB4RB5RA5RB2RA4LA`), the rest at `n = 10`.
