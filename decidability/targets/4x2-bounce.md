# (4, 2): the clean bouncers, with one bounce as a step (2026-12-28)

**Result.** `BounceBatch`, 4 machines kernel-checked, all new: ranks over
side automata that read the tape in alternating stretches (or runs of one
block), found as sweep ranks (section 5). The guess lane's main example
`0LB---_0LC0RD_1LD1LB_1RB1LA` is not among them; sections 3 and 4 are what
was learnt about it: its sweeps tunnel through odd domains, and a walls
level has no potential over any of the side automata tried.

| machine | kind | sides | rank |
|---|---|---|---|
| `1LB---_1RC0LB_1LD0RB_0LA0LC` | B, `(10)^k` | `1.3.f`, 67×22 | 27 s, 66 levels |
| `---0LB_1LC1RD_1RD0LA_1RB0RB` | BT | `1.3.f`, 41×143 | 26 s |
| `0LB---_0RC1LC_1RD0LA_1LC0RB` | BT | `1.3.f`, 75×37 | 35 s |
| `---0LB_1RC1LC_1RD0LA_1LC0RB` | BT | `b1.1.3.f`, 36×48 | 10 s |

`lake build BounceBatch` from clean generated modules (Utmost's oleans
cloned from the main checkout): 56 jobs, 258 s wall, 2,021 s CPU, up to 18
Lean processes at once, about 51 GB resident in all at the peak (sampled
every 3 s), 6.6 GB the largest; every `decided` on `[propext, Quot.sound]`.
Certificates `../data/4x2-bounce-certs.txt`, theorems
`../data/4x2-bounce-proved.tsv`; none of the four is in another
`4x2-*-proved.tsv`. So 107 holes are left.

The clean bouncers among the N holes of `../data/4x2-holes-left.tsv` (111
left): machines that eat whatever garbage the input holds and then bounce
for ever, growing at both ends. By the bouncers survey
(`../data/4x2-bouncers-survey.tsv`) the B kind left in the holes is 6
machines plus one BCU:

```
0LB---_0LC0RD_1LD1LB_1RB1LA    (10)^k two-sided, the guess lane's main example
---0LB_1RC0LC_1RD1LD_1LA0RB
0LB---_1RC0LC_0RD0RA_1LA1RB
1LB---_1RC0LB_1LD0RB_0LA0LC
1LB---_1RC0LB_1LD0RB_1LA0LC
1LB---_1RC0RB_1LD1LC_1RB0LA
1LB---_0RC0LD_0RD1RC_1LA0LB    BCU (a binary counter by 4x2-bouncers.md section 9)
```

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch under the session scratchpad `bounce/`.

## Log

### 1. How `0LB---_0LC0RD_1LD1LB_1RB1LA` eats garbage [ran, hand]

The table: `A0 0LB, A1 halt; B0 0LC, B1 0RD; C0 1LD, C1 1LB; D0 1RB, D1 1LA`.

- **Right sweep** `D0 -> 1RB`, `B1 -> 0RD`: reads `0 1 0 1 ...` and writes
  `1 0 1 0 ...`, so it complements (shifts) the alternating stretch it
  crosses. The cell it has just written and the head cell are always equal,
  a wall that rides with the head.
- **Left sweep** `B0 -> 0LC`, `C1 -> 1LB`: read-only over `... 1 0`.
- The right sweep ends at the first wall ahead. At a `00` wall (B sees 0)
  it turns (`B0`, `C1`, then the left sweep), and the `00` wall and the
  riding wall both disappear. At a `11` wall (D sees 1) a four-step zigzag
  `D1 A0 B1 D0` leaves a `00` wall two cells behind and the sweep goes on.
- Halting needs `A` on a 1; the left sweep meeting `1100` (C sees 0, D sees
  1, A sees 1) halts.

With garbage on one side only, the tape at each far turn (scratch
`farturns.py`) is `(10)^k` followed by the garbage, and **each bounce eats
the garbage from its near end, about one wall a bounce**, leaving the part
beyond the first wall or two untouched. From `D:101010[0]10101` + 80
random cells: walls 39, 38, 37, 34, 33, 30, 29, ..., 17, then the last few
at the right end, then the clean bouncer (`len` grows by 3 a bounce).

### 2. The rank format already carries a bounce checkpoint [hand]

A tempting new criterion: a level `G` weak on every step, a regular set `F`
of checkpoints (say, the turns at a blank end), and levels `(G, R...)` good
on every step that does not start in `F`, with no path from `F` to `F` in
the class graph that avoids a `G`-strict transition. Then `R` may jump at a
checkpoint, as "steps left in this bounce" has to. But this is an ordinary
rank already: put between `G` and `R` the class-constant level
`h(class) = 1` if the class reaches `F` by a path of `G`-weak transitions,
else `0`. It is weak on every `G`-weak transition and strict on every step
from `F` (the target cannot reach `F` again). The search's free `d = 1`
levels are exactly these. So the bounce as a step needs no new Lean; what
it needs is a class graph in which every return to a checkpoint crosses a
`G`-strict transition, which is a property of the side automata.

### 3. The machine in domain coordinates [hand, ran]

Write `t_i = c_i xor (i mod 2)`. An alternating stretch of the tape is a
run of constant `t` (a *domain*), and a wall (two equal neighbours, `00` or
`11`) is a change of `t`. The blank tape is a wall at every pair, domains of
length 1. The clean bouncer is one domain between two blank seas. Scratch
`tview.py` prints `t` (`#`/`.`), `rl.py` the domain lengths.

- **Right sweep** (`D0`, `B1`, a segment always starts in `D`): flips `t` on
  the domain it crosses. The wall at the segment's start rides with the head
  (the flipped cell and the head cell are equal). At the domain's end, with
  `m` cells flipped in the segment: `m` odd is **R1** (`B0`, turn; the riding
  wall and the end wall annihilate); `m` even is **R2** (`D1 A0 B1 D0`: the
  end wall moves two cells left, the sweep goes on in the next domain with
  the phase shifted). So a right sweep **tunnels through odd domains**,
  shifting each wall it passes two cells left, and turns at the end of the
  first even one.
- **Left sweep** (`B0`, `C1`): reads, writes nothing. At the domain's end,
  by the parity of the cells read and the domain beyond: **LB1** (`B1 D1
  A0`: the wall moves one left, the sweep goes on in the next domain),
  **LB0** (`B1 D0`, when the cell behind is `0`: turn, right sweep),
  **LC0** (`C0 D0 B1`, next domain of length 1: a toggle two cells out,
  turn, right sweep), **LC1** (`C0 D1 A0`, next domain longer: the wall
  moves one left, the sweep skips two cells and goes on), and the **halt**
  (`C0 D1 A1`, next domain of length exactly 2).
- Walls in a fixed window, counted between sweep steps (`totw3.py`, 300
  random starts) [ran]: R1 takes 2; R2, LB1 and LC1 move one and keep the
  count (R2 takes 2 when the wall lands on another); LC0 takes 2 or moves
  one. LB0 is the exception: the cell it rewrites behind the wall becomes a
  new wall, and the right sweep it starts carries another, `+2` in 148 of
  ~13,000 events, all as `C0 D1 A0 B1` (an LC1 whose skip lands the sweep on
  a 1 next to a 0). So the window count is not monotone, and neither is
  `W - L` (walls inside the hull minus its length), which it equals up to a
  constant. (An earlier version of this note said they never rise; the
  per-step check behind that saw the `+2` steps and took them for transients
  inside zigzags.) Static walls only move left; the one that moves right is
  the riding wall, which dies at the next R1.
- What the garbage does: a far-off garbage block is crossed by an R2 tunnel
  when its domains are odd, which can leave a *new* small bouncer between
  the block and the far blank; that one eats the block from the far side
  (the `C:110[0]0010...` run, turns 109–186). Two domains `[a][b]` resolve
  in three bounces whatever `a` and `b` are (`two.py`: `[38,42] -> [34,1,46]
  -> [33,49] -> [85]`): the parities line up and a sweep passes the wall.
- Bounces between new minima of the hull's wall count `W` [ran, 500 random
  starts up to 60 cells]: at most 6 R1 turns (counts `0:906 1:415 2:85 3:24
  4:1 5:3 6:1`). So the garbage is eaten at a bounded rate per bounce, but
  `W` itself rises by 1 now and then (a blank wall taken into the hull),
  and `W - #(interior domains of length 1)` still rises 16 times in 11,767
  bounces (`1,3,1,3 -> 6,2,2`).

### 4. Dead ends for a per-step rank on this machine [ran]

All with the exact walls level (hull walls, state-aware increments, the
potential free on `(0,0)`; scratch `gwalls2.py`, Bellman-Ford): no
bookkeeping failure off `(0,0)`, but always a class cycle on which the walls
rise by one, so no potential exists.

- Learnt sides refined by the nearest cell and wall patterns (51×9): cycle
  of length 9.
- Exact windows of `r` cells each side (`winsides.py`), `r = 2, 3, 4`
  (61×13, 86×21, 127×37 states; 14,448 and 37,592 classes at `r = 3, 4`):
  cycles of length 15, 17, 19, near the right end. The `r = 2` cycle is
  realized by real tapes for 2 steps only (`realize.py`): lumping beyond the
  window, with zigzags that reach 3–4 cells and the domain parities that
  decide R1 against R2 out of sight.
- Domain-aware sides (`domsides.py K E [flag]`: the last cell, the current
  domain's length exact to `E` then its parity, the `K-1` domains before,
  whether a wall lies beyond): `K = 1, E = 3, flag`, 95×23 states with the
  learnt set: a cycle of length 17. `utmost rank --sweep` over these sides
  (90 s) stops with 2,562 transitions left after 39 levels, each strict on a
  handful; over `K = 2, E = 1`, 11,318 left after 21.
- LP over linear combinations of domain counts by length class (interior
  and end domains, lengths 1, 2, 3, 4, then parity) on 1,479 R1-to-R1
  bounces: only the constant measure is never rising. The measure has to
  see more than domain lengths: where the walls are, as `W - L` does.

### 5. Side automata that read alternating stretches give ranks [ran, kernel]

`docket4x2/bdom.py sides K E [flag]` is section 4's domain automaton, given
to the rank search through `UTMOST_RANK_SIDES` (the search takes the product
with its learnt closed set's sides); `bdom.py search` runs `utmost rank
--sweep` over a list with a sequence of variants (`K.E[.f]`), `bdom.py
--emit` writes `Generated/M4N2Bounce/` and `lean/BounceBatch.lean` (Lake
target `BounceBatch`).

With `1.3.f` (the current stretch's length exact to 3 then its parity, and
whether a wall lies beyond it), 45 s, two threads:

- `1LB---_1RC0LB_1LD0RB_0LA0LC` (a `(10)^k` clean bouncer of the list):
  rank in 27 s, 66 levels over 67×22 side states. Kernel-checked alone:
  `lake build BounceBatch` 199 s wall, 514 s CPU, 6.5 GB peak; `decided`
  on `[propext, Quot.sound]`.
- Of the 16 BT bouncers in the holes: `---0LB_1LC1RD_1RD0LA_1RB0RB` (26 s,
  41×143) and `0LB---_0RC1LC_1RD0LA_1LC0RB` (35 s, 75×37). Seven more stop
  early with few transitions left (22 to 216): the search ran out of level
  shapes, not time.
- `BounceBatch` with the three [kernel]: `lake build BounceBatch` 48 jobs
  (Utmost's oleans cloned from the main checkout), the two new machines
  180 s wall, 1,310 s CPU, about 10 Lean processes of 2 to 4.9 GB at once;
  all three `decided` on `[propext, Quot.sound]`.
  `../data/4x2-bounce-certs.txt` (5.0 MB), `../data/4x2-bounce-proved.tsv`.
- The other six of the list do not: `0LB---_0LC0RD_1LD1LB_1RB1LA` 2,562
  left at 90 s; `---0LB_1RC0LC_1RD1LD_1LA0RB` 259 (search done at 59 s);
  the BCU 836 at 150 s; the block machines `0LB---_1RC0LC_0RD0RA_1LA1RB`
  (`1101`) and `1LB---_1RC0RB_1LD1LC_1RB0LA` (`1110`) and
  `1LB---_1RC0LB_1LD0RB_1LA0LC` from 1,000 to 10,000 left. The block
  machines' stretches are not alternating ones, so this automaton is the
  wrong reader for them.

### 6. Stretches of other blocks, and the rest of the list [ran]

`bdom.py` also builds the automaton for stretches that are factors of `U U U
...` (variant `bU.K.E[.f]`, the phases of `U` tracked by a subset
construction as in `gsides.block_side`; `b10` is the alternating one). The
blocks the bouncers grow (scratch `period.py`, the dominant period of the
tape after 30,000 steps): `00101` for `---0LB_1RC0LC_1RD1LD_1LA0RB`,
`011101` for `0LB---_1RC0LC_0RD0RA_1LA1RB`, `0111` for
`1LB---_1RC0RB_1LD1LC_1RB0LA`, `001` for the two `0LA1LB_1RC0L?_0LA0RD_1RB---`,
`01` for `1LB---_0RC0LD_1RB1RA_0LB0LC`, and runs of `1` for the rest of the
BT machines (the T part is a translated cycler writing `1`s).

- Pass 3 (40 s a try, two variants each): `---0LB_1RC1LC_1RD0LA_1LC0RB`
  ranks with `b1.1.3.f` in 10 s. The long blocks multiply the class count
  with the learnt set's sides past what the search can use (372,236 and
  1,883,226 transitions left for `b00101` and `b011101`); `b0111` leaves
  47,487, `b001` 6,694 and 13,093. M1 with `2.2.f`, `2.3.f`: 51,206 left,
  worse than `1.3.f`.
- Near misses, where the search stops early with 22 to 130 transitions left
  because no level of its shapes is strict on any of them:
  `0LA1LB_1RC0LA_0LA0RD_1RB---` (22, `1.3.f`), `0LA1LB_1RC0LC_0LA0RD_1RB---`
  (45), `0LB---_1LC0RD_1RB0LD_1RB0RA` (81, `b1`), `0LA1RB_1LC1RC_1RD0LC_0RA---`
  (80), `0LB---_1LC0RD_1LD0LD_1RB1LA` (115, `b1`), `1LB---_1LC0RC_0RD0LA_0RC1RB`
  (130, `b1`). The 22 of the first are all `A1 -> 1LB` with `0011` to the
  right of the head (`UTMOST_RANK_DUMP=1`).

### 7. What is open [open]

- **`0LB---_0LC0RD_1LD1LB_1RB1LA`.** Best per-step attempt: stretch sides
  `1.2.f` leave 1,976 transitions (search done at 52 s), `1.3.f` 2,562 at
  90 s, `1.4.f` 2,457, `1.3` 3,143, `2.2.f`/`2.3.f` 51,206. What a rank
  would have to carry, from section 3: a garbage measure that tolerates
  LB0's two new walls, and below it a count of the walls still ahead in the
  sweep's direction, which falls by one at each R2 or LB1/LC1 the tunnel
  passes. Section 4 says the first of these has no potential over any side
  automaton tried, so the obstacle is the measure, not the sides. The
  bounce as a step (way in 2 of the brief: a Lean family whose step is a
  whole sweep, a regular rewrite of the domain sequence) is still the
  direct route; section 3's event table is its specification. Not started.
- **Near misses** of section 6 (six BT machines, 22 to 130 left, search
  done early; four times the SAT budget changes nothing). Their leftovers
  are short halting runs lumped with long ones, e.g. `A:110[1]0011`, which
  halts in 6 steps.
- **Block bouncers** (`00101`, `011101`, `0111`, `001`): the block
  automaton is right in kind, but its product with the learnt closed set's
  sides is too big for the search (10^4 to 10^6 transitions left).
- The BCU (`1LB---_0RC0LD_0RD1RC_1LA0LB`, a binary counter) wants weights
  `2^i`, as the counters lane's digit patterns give; 836 left at 150 s.
- No Collatz-like behaviour anywhere in the list: every machine here is a
  bouncer, a translated cycler, or a binary counter, and halts or settles.
