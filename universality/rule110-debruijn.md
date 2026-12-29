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
- **`(29, -4)`: no localized structure [ran]** (`dbl 29 -4`, 5.2 s, 3 GB
  peak; 292,394,160 nodes, depth 48). So every slow glider (lab speed in
  `(-20/77, 0)`) has period at least `(32, -2)`.
