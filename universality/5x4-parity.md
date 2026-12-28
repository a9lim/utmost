# `(5, 4)`: the parity queue of the `(13, 2)`

Started 2026-12-27. Aim: a `(5, 4)` table (20 entries, one the halt) that
runs haskallcurry's parity queue (`13x2.md`), which would make `(5, 4)`
standard universal. Fallback: the entry count and what blocks it.

Scripts: `scripts/lab54pq/`.
Marks: **[ran]**, **[hand]**, **[open]**, **[dead]** (with the point where).

**Status (2026-12-27): no `(5, 4)` table.** What blocks it is a state, not
entries. The parity queue on a prefix-XOR register wants six states doing
six jobs that read queue cells: two for the sweep, two to carry the token
bit across the queue, one to return, one to delete the first cell (section
3). Every way of giving two jobs one state was tried and each breaks on a
named entry or symbol. The cheapest table found is `M64` at `(6, 4)`: 22
instructions and the halt, the upstream alphabet and the exact halt, run on
5,000 programs with no failure (section 2). A search on the same layout with
five states and `M64`'s sweep, return and count fixed exhausts its tree with
nothing; with only the sweep and return fixed it did not finish in 7 minutes
(section 5). Side finding
(section 4): the half-push alphabet of `FH73` cannot join upstream's theorem
as proved, since `L + 2m` is never a power of two under `Scale.lean`.

## 0. The system, as upstream uses it [read]

- Queue of bits, no `0 0`, nonempty queue ends in `1` (words `1`, `0 1`).
- Pop (`D`): delete the first bit; on the empty queue, halt.
- Push (`A`): append `1 0 1` if the queue holds an even number of zeros,
  `0 1 0 1` if odd. Every push follows a pop (groups `D^k A`, `k > 0`).
- Commands come off a prefix-XOR register, cyclic, length a power of two.

## 1. First hand pass: where the entries go [hand]

Symbols `_ 0 1 x`. Register in `0 1`; the queue needs two symbols and a
separator, three non-blank symbols in all, so something is shared.

**Layout M (mirrored): queue on the left, register on the right, `x`
between.** Tape `_ q[n-1] … q[1] q[0] x register _`, the front `q[0]` next to
`x`. The prefix-XOR sweep goes left from the right end (`A` carry 0, `B`
carry 1) and arrives at `x` as the command, so the command needs no carriers
across the register. One return state `R` goes right over everything and
turns at the right blank.

| entries | job |
|---|---|
| `A0 A1 B0 B1` | the sweep |
| `Ax`, `Bx` | the two commands at the separator |
| `R0 R1 Rx`, `R_ -> _ L A` | return and turn |
| `P0 P1 Q0 Q1` | push: cross the queue leftward counting zeros |
| `P_ -> 1 L A`, `A_ -> 0 L B`, `B_ -> 1 R R`, `Q_ -> 0 L P` | append `1 0 1` (even) or `0 1 0 1` (odd) |

18 entries do the register, the return and the whole push, with the
upstream alphabet (no half pushes): `A` and `B` read a blank only at the far
end, so their blank entries are free for the append chain. Left: `Px`,
`Qx`. The pop needs a state that reads `0`/`1` and deletes, and a blank
entry for the halt: three entries, and every `0`/`1` entry of the five
states is taken (sweep 4, return 2, count 4). No state is left for it, before
asking where the old separator goes.

**Where the deleted cell goes.** In layout M the sweep ends at the
separator, so a cell added at the register's left end is at its output end:
**[hand]** it integrates the command stream (`out_{m+1}(t) = Σ_{u≤t}
out_m(u)`), and with the separator turned into the command bit the commands
are `c_t = Σ_j r_j C(2t + m_0 - j, t)`, not periodic. So the deleted cells
have to leave the register alone: an `x` run (every state that crosses it
pays an `x` entry) or a moving separator. In `FOLD` the sweep goes away from
the queue and the garbage lands at the start end, where carry 0 makes it
neutral; that is why `FOLD` pays for carriers.

## 2. Bench, and the layout at six states: `M64` [ran]

`scripts/lab54pq/bench.py` (4 s): layout M with the deleted cells kept as an
`x` run between the queue and the register; random cyclic programs of groups
(1 to 5 pops, a push; 2 to 32 commands) on random queues of the words `1`,
`0 1`; the queue compared at every turn (head on the blank right of the
register, in the turn state), the halt compared by the command it falls on.

```text
M64 = 1LB1LA2LB3LD_2RC2LB1LA3LF_0LA1RC2RC3RC_2LA1LE2LD3LD_1LD1LD2LE---_---3RC3RC3LF
      columns _ 0 1 x; states A B R P Q Z
```

| entries | job |
|---|---|
| `A0 A1 B0 B1` | sweep (inclusive prefix XOR, leftward) |
| `Ax -> x L P` | push: start the count at the separator |
| `Bx -> x L Z` | pop |
| `R0 R1 Rx`, `R_ -> _ L A` | return, turn |
| `P0 P1 Q0 Q1`, `Px` | count zeros leftward, across the `x` run too |
| `P_ -> 1 L A`, `A_ -> 0 L B`, `B_ -> 1 R R`; `Q_ -> 0 L P` | append `1 0 1` / `0 1 0 1` |
| `Zx`, `Z0 Z1 -> x R R`, `Z_` halt | cross the run, delete the first bit, halt on the empty queue |

2,000 programs: 452 halt on the pop of the empty queue where the reference
does, 1,548 agree for 150 commands; 23 of 24 entries read (`Qx` is never
reached). Passed on the first run; seeds 1 and 2, 1,500 programs each to
300 commands, also clean. **22 instructions and the halt, six
states**: the upstream alphabet, the exact halt, no half pushes. `(6, 4)` is
`U` in the table already (Neary and Woods); this is a measure of the layout,
as `G74` was for Grill Tag. Two states too many for `(5, 4)`, by one state:
the cell has the entries (20 against 22 + halt is close) but not the sixth
state.

## 3. The account: six jobs that read queue cells, five states [hand]

Every table here (`M64`, `FH73`, `SEP74`) has six states doing six jobs, and
the jobs are forced by the system, not by the layout:

1. **The sweep**: two states, carry 0 and carry 1, that rewrite register
   cells. In any prefix-XOR sweep (inclusive or exclusive, either direction)
   the carry-1 state rewrites both register symbols, so it never reads a
   queue cell written in the register's alphabet.
2. **Carrying the token bit**: the push appends at the far end a token chosen
   by the parity of the queue, or (equivalently, under upstream's invariant
   that the queue has an odd number of zeros after every push) by the zeros
   popped since the last push, which is known at the front. Either way one
   bit crosses the queue between the front and the far end: two states that
   cross queue cells unchanged (a counting pair, `P Q` in `M64`, `C D` in
   `FH73`; or one crosser for pops and one for pushes, the same count).
3. **The return**: a state that crosses the queue the other way after an
   append.
4. **The delete**: a state that reads the first cell (two forms) and writes a
   symbol the queue does not use, and reads a blank for the halt.

Six jobs, five states, so two jobs share a state. The pairs:

- 2 with 3: opposite directions.
- 4 with 2 or 3: the deleter writes over queue symbols that the crossers and
  the return pass unchanged (`Z0 Z1 -> x R R` against `P0 P1 Q0 Q1 R0 R1`).
- 4 with the carry-1 sweep state: `B` can read the first cell only in a
  symbol outside the register's alphabet, `x` or blank. The first cell has
  two forms and there is one spare symbol; a blank inside the tape is crossed
  by the return, whose blank entry is its turn. The one way round this is a
  register that walks onto the queue (exclusive prefix XOR, section 5a of
  `grill/system-5x4.md`): the four cases (command, first cell) come for no
  entry, but every command then consumes a cell, so the alphabet is `D` and
  `K = D A` (section 4 below for why that alphabet does not join).
- 1 with 2 (`A`, carry 0, as one crosser; layout M): `A` passes only the
  neutral `0` and the spare `x` (`A1` flips, `A_` is its far-end entry), so
  the queue is in `{0, x}`, and the cells that pops leave between the queue
  and the register need a third symbol that `A` passes and the queue does not
  use. There is none, and the register's output end cannot take them (section
  1). [dead]
- 1 with 3 (`A` as the return; `FOLD` orientation, register swept away from
  the queue): `A` returns over a queue in `{0, x}`, so the separator has to be
  `0` or `x` for `A` and a symbol the carriers stop at, while the carriers
  cross `0 1` (register) and `0 x` (queue) for the push. `C x` can be "push at
  the separator" and "pass an `x`" at once (`x R C` both times), but `D x`
  cannot: a valid queue has no `0 0`, so after an odd number of zeros the
  carrier stands on an `x` in `D`. A blank separator stops the carriers but
  not `A` (`A_` is the turn). The same holds with the sweep starting at the
  separator (the return is then `X0` and `X0_` is the turn). [dead]

`1 with 2` and `1 with 3` cannot both happen (`A` moves one way). So on these
layouts the parity queue wants six states, with or without the halt: the
halt costs one blank entry of the deleter, which `M64` has spare. The
fourth symbol is not what is short. `M64` has 22 instructions and the halt;
the cell has 20 entries, and the sixth state.

What this does not cover: a command source that is not a prefix-XOR
register, and a queue that is not one contiguous block (it was checked that
garbage at the register's output end integrates the command stream, and that
a queue split around the register needs transport through it).

## 4. Which command alphabets join upstream [read, hand]

The register's command stream has a power-of-two period (any prefix-XOR
sweep is unipotent, so its order is a power of two), and upstream's programs
have `L + m = 2^d` commands (`Scale.lean`: `L = 2rU`, `U = 14u`, `u = 48w`,
`m = 4(2ru + 64w)`, `L + m = 64w(27r + 4)`, `27r + 4 = 2^(18a+2)`). A
translated program needs a power-of-two length too.

- **Upstream's `D A`**: length `2^d`. `M64` uses it.
- **Half pushes `D H` (`H H` = push, as in `FH73`)**: length `L + 2m =
  64w(33r + 8)`. With `27r + 4 = 2^k`, `33r + 8 = (11·2^k + 28)/9`, which for
  `k ≥ 3` is 4 times an odd number above 1. So never a power of two, nor a
  divisor of one, for any `Scale`: the half-push alphabet does not join
  upstream's theorem as proved; it would need a packet design with other
  constants. This bears on `FH73` (`13x2.md` 6.1) as much as on this cell.
- **`D` and `K = D A`** (every command pops, the walking register): length
  `L = 1344rw`, with the factor 21. Same verdict.

A no-op command would fix both (pad `D` to `D N`, push to `H H`), but two
arrival states give two command kinds.

## 5. A bounded search on layout M [ran]

`scripts/lab54pq/searchm.c` with `searchm_tests.py` (468 tests: every valid
queue up to four bits under every string of up to three commands, and 300
random strings of four to seven commands on queues up to five words; one
command at a time, the tape checked after each). Layout M as in section 2:
before and after every command the tape reads blanks, the queue as bits,
`x^j` with `j ≥ 1`, the register (a fixed `0 1 1`), and the blank where the
turn state `R` turns. Fixed: the sweep `A0 A1 B0 B1` and the turn `R_`. An
entry is chosen only when a test first reads it (40 actions, and the halt
once), as in `binary13/tablesearch.c`; a list of recently failed tests is
re-run at each node to prune. Extra entries can be fixed on the command line
(`s,k,w,d,n`; in zsh the list needs `${=FIX}`, a plain `$FIX` passes one
argument and the run is meaningless; the first runs of this lane lost ten
minutes to that).

| fixed | free | states | result |
|---|---|---|---|
| all of `M64` but `Z`'s row | 4 + `Qx` | 6 | control: 3 tables in 146 nodes, `M64`'s `Z` and two variants (one moves the halt to `Qx`: `Z_ -> _ R Q`, `Qx` halt) |
| sweep, `R`, `Ax -> x L P`, the count `P0 P1 Px Q0 Q1` | `A_ B_ Bx P_ Q_ Qx` | 5 | **none**, tree exhausted (714,562 nodes, 11 s) |
| sweep, `R0 R1 Rx R_` | 12 | 5 | none found, stopped at 420 s (26 million nodes); not exhausted |

The second row is the question "does the rest of `(5, 4)` hold the append and
the pop once the sweep, the return and the count are in": it does not, which
is section 3's count with `M64`'s choices. The third row is the wider question
on this layout and is left open by the search; section 3 is the argument for
it. Running it out would want a faster search (the first test that reads a
junk entry often loops to its step budget) or a symmetry cut; not pursued,
since the hand count does not depend on the layout.
