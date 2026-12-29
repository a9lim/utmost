# Rule 110: de Bruijn searches for stationary guns and slow gliders

Started 2026-12-29. Lane: push the literature lane's complete de Bruijn
search ([`rule110-literature.md`](rule110-literature.md), item 4 and the
`dbfs.py` log entry) as far as the Mac allows, in two directions:

1. **Stationary guns**: a bi-infinite `(P, 0)`-periodic row with different
   periodic components on its two sides (ether, an `A` stream, a `B`
   stream), which is what a lab-stationary gun is. Never searched, here or
   in print.
2. **Slow gliders** at the slow-window periods from `(29, -4)` up, with a
   visited set compact enough for the Mac.

Scripts: [`scripts/rule110/debruijn/`](scripts/rule110/debruijn/).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## Where it stands (2026-12-29)

(in progress)

## Log (appended as work proceeds)

- Read `rule110-literature.md`, `literature/debruijn.py`, `dbfs.py`, the
  supply lane's "Where it stands", the left lane's §1–2, `swap/st.py`.
- **Three engines [ran]** (`debruijn/`, C, built into the session
  scratchpad with `clang -O3 -march=native`):
  - `dbg.c`: `dbfs.py`'s BFS with an open-addressing hash set (about 16
    bytes a node against `dbfs.py`'s ~270), from any periodic source word
    to any target word, either direction (`--back`), witness rows
    (`--wit`), and `--comp`: Tarjan on `F \ B`, listing every periodic
    component a row can end in after leaving the source for good.
  - `dbc.c`: the same search in a sheared-column formulation (a state is two
    columns of the space-time cylinder `Z^2 / <(p, d)>`, cut along
    `s(t) = floor(d t / p)`). Much smaller for small `p` (`(7, 0)`: 401 states
    against 1,508 nodes; `(15, -4)`: 45,549 against 1.04 M) but no smaller
    once `p` passes about 18 (`(22, -4)`: 3.91 M against 3.95 M; `(26, -6)`:
    11.1 M against 9.0 M). Kept as a cross-check, not used further.
  - `dbl.c` (layered BFS, no global set) and `dbd.c` (DFS, threads, memory
    proportional to the depth). **The reachable part of the window diagram
    is a tree [ran]**: on every null control the number of paths from ether
    through non-ether nodes equals the number of nodes `dbg.c` builds
    (`(11, -2)` 3,972; `(18, -2)` 669,098; `(25, -2)` 69,490,640;
    `(26, -6)` 8,985,910, all equal to `dbfs.py`'s forward sets) or exceeds it
    by 0.06% (`(22, -4)`: 3,950,768 paths, 3,948,236 nodes). A node has one
    predecessor inside the reachable part, almost always. So a depth-first
    tree search with no visited set at all is complete and costs the same
    work: `(25, -2)` in 0.4 s and a few MB on 8 threads, where `dbfs.py`
    took 109 s and 19 GB.
  - What the tree search proves when it ends: every path off the source
    cycle dies without meeting the target, so no row exists with the source
    on the left and anything but the source (target included) on the right
    (with `--back`, mirrored). A path past `--maxdepth` is cut and reported
    (`UNDECIDED`): that is a cycle off the source, e.g. the `E^n` family at
    `(15, -4)`, which makes `(15, -4)` a hit anyway.
- **Controls [ran]**, every change: `A (3, 2)`, `B (4, -2)`, `C (7, 0)`,
  `D (10, 2)`, `A^2 (6, 4)`, `Bbar (12, -6)`, `E (15, -4)` all found by all
  three engines, with the literature lane's node counts reproduced exactly
  by `dbg.c` (12, 26, 488, 1,838, 111, 7,121, 27,471 non-ether nodes on
  ether-to-ether paths); null controls `(11, -2)`, `(18, -2)`, `(22, -4)`,
  `(25, -2)`, `(26, -6)` all none, with `dbfs.py`'s forward sets reproduced
  (plus the 14 ether nodes). `verify.py` re-checks witnesses by a plain list
  simulation (padding by the end words, `p (k + 1)` steps): all control
  witnesses periodic, and a witness with one middle cell flipped fails (3 of
  3).
- **What a stationary gun's sides can be [hand].** Write st.py's
  convention: translating by `(t, x)` moves ether by `x + 4t (mod 14)`,
  widths `A = 6`, `B = 8`. At a cell fixed right of a gun of period
  `(P, 0)` the ether phase moves by `-4P` per period and each object
  passing it rightward by minus its width; left of the gun each object
  passing leftward adds its width. So per period the right side emits total
  width `w_R = -4P` and the left side `w_L = 4P (mod 14)`.
  - With ether on one side, `4P = 0`, i.e. `P = 7r` (NKS's lattice), and
    the other side emits total width `0 (mod 14)` per period.
  - With `A`s only on the right, `6 n_A = -4P`, so `n_A = 4P (mod 7)`;
    with `B`s only on the left, `8 n_B = 4P`, so `n_B = 4P (mod 7)` too.
    Equivalently, two consecutive `A`s (or `B`s) differ by `(t, 0)` modulo
    the glider's period with `t = 2 (mod 7)` (an increment `(t, 1)` would
    need `4t = 7 (mod 14)`).
  - Rate, for gliders kept apart by ether fragments: Martinez et al.'s
    staircase `111110^n` packs `A`s 6 cells apart (`t = 9`), and `B`s pack
    8 cells apart (`t = 16`, `00010011` repeated; `t = 9` placed this way
    overlaps, `streams.py`). On that picture a one-sided gun emitting only
    `A`s needs 7 per period, `P >= 63`; only `B`s, `P >= 112`; and the
    smallest zero-width mixes of known right-movers (`D1 = 11`, `D2 = 5`,
    speed `1/5`) are `A + 2 D1` and `3 A + 2 D2`, over 100 steps a period
    with the `D`s apart. The picture is not complete (next item), so these
    bounds only orient; the searches below don't use them.
  - Two-sided guns of `A`s and `B`s alone: `P = sum of A increments = sum
    of B increments`, increments `= 2 (mod 7)`, `>= 9` for `A`, `>= 16` for
    `B`. The smallest are `P = 16` (`A` every 16, `B`s packed solid), 23,
    30, 32, 37, 39, 44, 46, 48.
  - Compact packings break the increment picture: Cook's compact `A^4`, the
    background `(0111)^k` (`A`s 4 cells apart) and an 18-cell `B` background
    (`111110101110011000`, `B`s 4.5 cells apart) are `(3, 2)`- or
    `(4, -2)`-periodic without ether inside them, so the right streams are better taken as **every ring invariant
    under `(3, 2)` and `(P, 0)`** (`rings.c`: closed walks in the `(3, 2)`
    window diagram, whose essential part is the zero node plus one strongly
    connected component of 26 nodes holding ether; `(4, -2)`'s is zeros plus
    40). Its spatial period divides `2P / gcd(P, 3)` (`2P / gcd(P, 4)` for
    `B`).
- **Positive controls for the two-stream searches [ran].** `(7, 0)` from
  ether with `--comp`: the one component right of ether is zeros (the
  period-7 wall). `(14, 0)` with `--back --comp`: the one component left of
  ether is the background `(1110)^k`. `(16, 0)` from the `A` stream to the
  `B` stream: a stationary `A`-`B` annihilation front exists (26-node path,
  the row checked periodic over 6 periods by `verify.py`). `(9, 0)` from the
  dense `B`-family background `111110101110011000` (`B`s 4.5 cells apart,
  no ether): a stationary boundary into a 12-cell background
  `011000001110` (periods `(6, -4)` and `(9, 0)`), which is IJUC 2006's
  `(0, 9)` "boundary gun", found here as a boundary between two non-ether
  lattices.
- **Stationary guns emitting `A`- or `B`-family streams: none for
  `P <= 36` [ran]** (`guns.py --rings`, `rings.c`, `dbd`). For every `P`
  from 7 to 36, every `(3, 2)`-and-`(P, 0)`-periodic ring (one per stream,
  zeros and ether left out; 1 to 17 a period, 182 in all) was searched
  leftward with `dbd --back`, and every `(4, -2)`-and-`(P, 0)`-periodic ring
  (1 or 2 a period where any exist, 13 in all) rightward. All `NONE`
  except the dense `B` background `111110101110011000` at `P = 9, 18, 27,
  36`, where the paths that don't die all enter the 12-cell background
  `011000001110` (9 entry steps each time, with its 9 time phases as a quiet
  target, `--returns-ok`), and right of that background nothing but itself
  at `P = 9, 18, 27, 36` (`NONE`). So **no `(P, 0)`-periodic row with
  `P <= 36` has an `A`-family stream on its right and anything else on its
  left, or a `B`-family stream on its left and anything but the `(0, 9)`
  boundary into that non-ether background on its right**: no stationary
  gun of period up to 36 emits `A`s (single, staircase or compact, any
  arrangement) rightward or `B`s leftward into anything ether-based,
  whatever it emits on its other side, ether included. Largest trees:
  `P = 34`, an `A` ring, 8.89 G paths (100 s); `P = 36`, the dense `B`
  background, 8.98 G (111 s). Logs: session scratchpad
  `dbl/guns_rings_*.txt`.
- **`(29, -4)`: no localized structure [ran]** (`dbl 29 -4`, 5.2 s, 3 GB
  peak; 292,394,160 nodes, depth 48). So every slow glider (lab speed in
  `(-20/77, 0)`) has period at least `(32, -2)`.
