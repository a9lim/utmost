Tools of the crawlers6 lane (`../../../targets/4x2-t18.md` §18; the notes cite them as `c6/…`).
C files build with `cc -O2`; the Python ones run from this directory (they import `sim.py`).
`Can S r` is T17 with C on the first 1 of the runs `r` (single gaps; a 0 entry adds a gap), the
two zeros `0 0` to its left and `S` beyond (nearest first). The lazy searches pick `S` cell by
cell when first read, `|S| ≤ LS`, and take arguments `LS FUEL r1 .. rn`.

- `sim.py`: raw T17 with canonical points (C on the 1 a turn leaves). `show2.py WORD q pos`:
  one line per round (tape, C, run list, first difference `d`, record flags).
  `full2.py S [extra]`: the same for `Can S extra`.
- `mono.py`: simple counts (span, ones, runs, …) over consecutive rounds; none is monotone (§18a).
- `rec.c`, `h3.c`, `lazyh4.c`: the record-low forms of §18c, all dead.
- `exs.c` (exhaustive `S` of one length), `per.c` (periodic `S`), `lazy.c` (largest growth):
  how much left part each growth costs (§18a, §18c).
- `lazyL1.c` (lazy) and `l1rand.c` (random starts): (L1) of §18d, dead on random starts.
- `lazyL2.c`: the deepest round between two growths (L*), per gap (§18d).
- `lazyrel2.c`, `pr.c`: (P) of §18f, the canonical points after the first growth relative to
  `R0` (lazy and random). `tails.c`, `lazyleaf.c` + `tailsof.py`: what the tape right of
  `R0 − 3` holds after each growth.
- `tailabs.py`: the tail with any entry state at any visit; reaches every word, so (P)
  can't be proved from the tail alone (§18g).
