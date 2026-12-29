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

- **Slow gliders: none with period up to `(37, -8)`, and none at
  `(41, -10)` [ran].** Every slow-window period below 29 was already empty
  (literature lane). Here `(29, -4)`, `(32, -2)`, `(33, -6)`, `(37, -8)`
  and `(41, -10)` are closed by complete searches. Each one ends `NONE`:
  every path off the sources dies without reaching ether. `(36, -4)` holds
  Cook's `F`, which the same engine finds (via its own roots; the whole
  `(36, -4)` tree, about `8 x 10^11` paths, was not searched, so other
  structures of that period are not ruled out). So a glider slower than
  the gun (lab speed in `(-20/77, 0)`) has period `(36, -4)` or one of
  `(39, -2)`, `(40, -6)`, `(43, -4)`, `(44, -8)`, `(46, -2)`, `(47, -6)`,
  `(48, -10)`, ... The open ones are estimated at 0.5 to 26 hours each on
  the Mac, and `(46, -2)` at about a week (jobs below).
- **A new periodic background at `(32, -2)` [ran].** It is a 122-cell row
  `X` with `F^4 = shift by 15 (mod 122)`, so its lattice holds `(32, -2)`,
  `(28, -17)` and `(36, 13)`. It contains no full ether period. A row
  `ether | X^inf` exists (checked by simulation), and right of `X` only
  `X` can follow. This is what made `(32, -2)`'s tree infinite. The
  certificate for `(32, -2)` puts `X`'s four time phases in the source set.
  Whether `X` is in McIntosh's or Martinez's catalogues of Rule 110
  backgrounds is **[open]**.
- **Stationary guns: none emitting `A`- or `B`-family streams for
  `P <= 36` [ran].** For every `P <= 36`, no `(P, 0)`-periodic row has an
  `A`-family stream on its right (any packing: staircase, compact `A^n`,
  `(0111)^k`) with anything else on its left. Likewise no row has a
  `B`-family stream on its left with anything but the `(0, 9)` boundary
  into the 12-cell non-ether background on its right. That is 141 stream
  rings, all certified. At `P = 7` the stronger one-sided statement holds:
  besides ether's excursions and the zero wall, right of ether there are
  only 13 backgrounds and left of it only 12. All 25 are stationary, with
  first symmetry `(7, 0)`, and both lists are certified. So at `P = 7` no
  gun has ether on either side. `P = 37` has 18 rings and an estimated
  `8.2 x 10^11` paths, about 1.5 hours.
- **Engines [ran].** `dbd.c` is the main engine. It is a DFS tree search
  with no visited set, complete because the reachable diagrams are trees
  (paths = nodes on every null control), at about `1.6-2.4 x 10^8` paths/s
  on 8 threads in tens of MB. It has heavy-root splitting, background
  discovery (Brent's cycle detection with depth-fixed checkpoints) and
  `--via` controls. The controls are rerun after every change: `A`, `B`,
  `C`, `D`, `A^2`, `Bbar`, `E` hits; `F` via its own roots at `(36, -4)`;
  the null counts of `(11, -2)` ... `(26, -6)` reproduced exactly, also
  under forced splitting. Every hit was re-checked by plain simulation
  (`verify.py`). The gun results were rerun on the committed engine with
  identical outcomes.
- **Jobs left, each over the Mac's 15-minute line (a9's OK, or jobe):**
  - Slow gliders, from Knuth estimates at `1.6 x 10^8` paths/s (and
    estimates can run 4x low): the whole of `(36, -4)` `8 x 10^11` paths,
    about 1.5 h (beyond `F`); `(40, -6)` `3.0 x 10^11` paths, about 30
    min; `(44, -8)` `7.6 x 10^11`, 80 min; `(39, -2)` `1.3 x 10^12`, 2.3 h;
    `(48, -10)` `3.2 x 10^12`, 5.5 h; `(43, -4)` `4.5 x 10^12`, 8 h;
    `(47, -6)` `1.5 x 10^13`, 26 h; `(46, -2)` `1.1 x 10^14`, about a week.
  - Guns: `P = 37` about 1.5 h; the trees grow roughly 50x from 36 to 37,
    so `P >= 38` is a jobe question.
  - Command: `dbdw p d ether ether --threads N --find-backgrounds`. Any
    backgrounds found go into the source set for a final certificate run.
- **[open]**: one-sided lists at `(14, 0)` and up don't close. Right of
  ether there sits a positive-entropy family of stationary `C`-type
  backgrounds (72 found before the depth cut, all with first symmetry
  `(7, 0)`), so "everything right of ether" is not a finite list there,
  and guns emitting other families (`D`, `E`, ...) would need their own
  stream rings, as `A` and `B` got here.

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
  ether with `--comp`: the one component right of ether that a row cannot
  also leave back into ether is zeros (the period-7 wall). (Corrected
  later: `--comp` lists only the components of `F \ B`. Components a row
  can enter from ether and also leave back into ether lie in `F` and `B`
  both, and at `(7, 0)` there are many, 9-, 11-, 20-, 22- and 36-cell
  `C`-family backgrounds among them; `dbd --find-backgrounds` lists 15, and
  `verify.py` confirms the row `ether | (000011010)^inf`. The gun results
  below don't rest on `--comp`: a `dbd` `NONE` means every path off the
  source dies, whatever it would have reached.) `(14, 0)` with `--back --comp`: the one component left of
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
  zeros and ether left out; 1 to 17 a period from `P = 8`, 130 in all) was
  searched leftward with `dbd --back`, and every `(4, -2)`-and-`(P, 0)`-periodic
  ring (at `P = 9, 16, 18, 23, 25, 27, 30, 32, 34, 36`, 11 in all) rightward. All `NONE`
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
- **`dbd.c` grows [ran].** An incremental worker (the light cone kept by
  absolute position, a child adding one cell a row, both children in two
  bit lanes) runs about 2x the plain one: `(30, 0)`'s `B` ring in 2.8 s
  against 5.4 s, same counts on every control. Node sets are hash tables
  (the 4096-bit filter plus linear scan cost 4x once a background of 488
  nodes was in `SRC`). `--estimate` (Knuth's random-walk estimate of the
  tree, which runs low by 4x or more: rare deep bushes dominate),
  `--roots` (a slice of the prefix), `--layers` (level widths below some
  roots), `--deep` (a visited set past a depth, then breadth-first; complete,
  and its outcome `UNREACHABLE` is kept apart from `NONE`), and
  `--find-backgrounds` (below). `trunk.c` follows a long-lived path under a
  wide tree. Controls rerun after each change: all hits found, all null
  counts unchanged (`(25, -2)` 69,490,640 paths, `(26, -6)` 8,985,910,
  `(22, -4)` 3,950,768), including with the deep region forced at depth 1-3,
  where every positive control is found in the breadth-first phase and the
  nulls' node counts equal their path counts.
- **`(33, -6)`: no localized structure [ran]** (1,458,532,337 paths, every
  one ending, 6.6 s).
- **`(32, -2)`: no localized structure, and a new background [ran].**
  The tree from ether does not end: one prefix root's subtree keeps 5-25 M
  nodes a level for over 800 levels, with level counts repeating exactly
  (levels 74, 79, 84 ... equal levels 684, 689, 694 ...). None of 2,000
  sampled level-700 nodes lives 40 more levels; `trunk.c` finds the one
  level-700 node all level-1000 nodes descend from, then follows that trunk
  (parent links kept 130 levels back, 28 s, 13.7 GB peak; that is the memory
  ceiling of the method) until it returns to its start after **122 steps**.
  So the trunk is a cycle: a periodic row `X` of spatial period 122,
  `11001100111011000011101011001000110000101100010011110111111000111000010111110111010001101001100110011100011101101000111111`,
  with `F^4 = shift by 15 (mod 122)` and hence `F^32 = shift by -2`,
  checked by plain simulation; its four time phases are four distinct rings,
  each a `(32, -2)` background. It contains no ether lattice (a translation
  `(4, 15)` moves ether by `15 + 16 = 3 (mod 14)`). `verify.py` confirms a
  row `ether | X^inf` (130-cell witness, periodic over 3 periods). From `X`
  rightward every path dies within 50 levels without meeting ether
  (1,679,980,701 paths, 7.3 s): right of `X` there is only `X`. The bushes
  hanging off its cycle are what made the tree wide (about 1.7 G nodes a
  lap). With `SRC = ether` plus the four phases of `X` (502 nodes) and
  `TGT = ether`: **`NONE`, every one of 47,845,915,266 paths off the
  sources ends without reaching ether, deepest 122 below the prefix**
  (202 s, 8 threads, 42 MB), and `--find-backgrounds` found no further
  cycle. That is the certificate: a row with ether on both sides that met
  `X` would leave its last `X` node by a path this search walked. So no
  `(32, -2)` glider exists, and right of ether at `(32, -2)` the only
  possibilities are ether and (through a finite transition) `X`.
- **`--find-backgrounds` [ran].** In these trees a path alive far below its
  root follows a cycle with short bushes hanging off it, so Brent's cycle
  detection along the stack (checkpoints fixed by depth, `cyc-min + 2^j - 1`,
  so backtracking into bushes keeps them) finds each background the first
  time a path closes it, cuts its nodes from then on, and prints it. Cutting
  is only for finding; the certificate is a rerun with the backgrounds in
  `SRC`. Checks: from the dense `B` background at `(9, 0)`, `(18, 0)`,
  `(27, 0)` it finds the 12-cell background's three rings; at `(32, -2)`
  with `X` alone in `SRC` it found `X`'s other three time phases (each
  checked as a rotation of `F^t(X)`).
- **Gun searches rerun on the committed engine [ran]**: `guns.py 7 36
  --rings` on the current `dbd.c`, all 141 outcomes identical to the first
  runs (largest tree again 8,894,085,052 paths). The first runs' tally of
  "182 and 13 rings" in an earlier entry was a miscount; it is 130 `A`
  rings and 11 `B` rings, corrected above.
- **`(36, -4)` positive control [ran]**: the whole tree is too big for the
  Mac (Knuth estimate `8 x 10^11`; a plain run spent 3 minutes in heavy
  roots). Restricting the roots and splits to windows of Cook's `F` row
  (`--via`, from `st.py`), the search finds `F` (146-cell witness, periodic
  over 2 periods by `verify.py`).
- **`(37, -8)`: no localized structure [ran]** (10,536,138,931 paths, all
  ending, deepest 63 below the prefix, 57 s, 65 MB, no background found).
- **`(41, -10)`: no localized structure [ran]** (20,616,503,833 paths,
  deepest 35, 128 s, 70 MB, no background; Knuth's estimate `2.06 x 10^10`
  was right this time).
- **Estimates for the rest of the window [ran]** (Knuth, 10^6 walks):
  `(39, -2)` `1.31 x 10^12`, `(40, -6)` `2.97 x 10^11`, `(43, -4)`
  `4.48 x 10^12`, `(44, -8)` `7.56 x 10^11`, `(46, -2)` `1.15 x 10^14`,
  `(47, -6)` `1.52 x 10^13`, `(48, -10)` `3.16 x 10^12` paths. Guns at
  `P = 37`: 18 rings, `8.2 x 10^11` (the largest ring `6.4 x 10^11`).
- **One-sided lists at `(7, 0)` [ran]**: `--find-backgrounds --returns-ok
  --zero-dead` from ether finds 13 backgrounds rightward and 12 leftward,
  each with first symmetry `(7, 0)` (no smaller time step with any shift).
  Rerun with them in the source set: `NONE` both ways (7,900 and 28,759
  paths). At `(14, 0)` the same search finds 72 and is still going at the
  depth cut (48 M paths past depth 40,000): stationary `C`-type trains of
  positive entropy.
