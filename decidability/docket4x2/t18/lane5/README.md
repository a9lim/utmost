Tools of the crawlers5 lane (`../../../targets/4x2-t18.md` §14–17, `../../../targets/4x2-crawlers.md` §4).
C files build with `cc -O2`; the Python ones run from this directory.

- `ov.c SPEC L N SEED FUEL`: right and left overshoot of halting runs from random words.
- `lz.c SPEC q BL BR FUEL [CAP]`: lazy DFS over every word of `[-BL, BR-1]` (cells chosen when first
  read), state `q` on cell 0; largest overshoot of a halting run past each end.
- `lazy.c LS FUEL a1 .. an`: T17 from `Can S [a1..an]` (C on the first 1, `0 0 S` to its left) with
  `S` chosen lazily, `|S| <= LS`; largest right overshoot of a halting run and its `S`.
  `lazyg.c`, `lazystar.c`: the same search, reporting where growth rounds start and how far left
  the gaps between growths reach.
- `star.c`, `gcanon.c`: the same statistics on random starts.
- `m17.py`: raw T17 with canonical configurations and growth events marked.
- `adv.py` (C pass on run lists, left-pass tokens over blocks), `exact.py` (checks that model
  against the raw machine), `gen17.py` (growing run lists), `stretch2.py` (what a growing run list
  does before it reads its left part), `lexfall.py` (the whole tape falls at every round).
