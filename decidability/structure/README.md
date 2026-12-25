# Structure of the `(2, 3)` class: scripts and lists

- `cases.py`, `crossing.c` — the case split of
  [`../targets/2x3-structure.md`](../targets/2x3-structure.md): which case each
  orbit representative falls in, and the window test of case C7.
- `residue.txt` — the 14,743 representatives no case covers.
- `residue_norank_partial.tsv` — the residue machines for which
  `utmost rank` found a closed set but no rank at the default effort: 35 of
  the 13,000 it was run on (2026-12-25, two runs capped at ten minutes on a
  24-core machine; the other 12,965 got a closed set and a rank). Columns as
  `utmost rank --out` writes them.
- `residue_unsearched.txt` — the 1,743 residue machines those runs did not
  reach (lines 8,001 to 8,500 and 13,501 to 14,743 of `residue.txt`). At
  least two of them keep the search busy for more than three minutes each.
