Probe scripts of the zigzags lane (T23, T22, T13); notes in `../../targets/4x2-zigzags.md`.
`cyc.py` is T23's cycle model (`cycle23`, checked against `sim_cycle`); `absw.py` reads the
tape from the nearest barrier; `pmax3.c` is the turn-bound check (`cc -O2 pmax3.c`; args:
trials, max span, seed, 1 for T23 or 0 for T22); `t13lexb.c` the T13 probe (`-DEX=1`; args:
trials, max span, seed, L|R, steps). The `lp*.py` files are the dead potential searches.
