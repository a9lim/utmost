Scripts for `decidability/collatz-below.md` (a halting `3x+1` machine below
the `C` frontier). All run from a directory holding a compiled `schain`.

- `schain.c`: the S-chain tree enumeration (usage and options in its head
  comment: OFFSET, REST=D, HALTK, MAXDEF, TESTS, SPLIT; a seed table fixes
  entries).
- `extstat.py CORES m N SCHAIN`: extends each core (a table with unread
  entries) to m states and tallies where the searches die.
- `free.py`, `free2.py`, `drop.py`: seeded searches around a table (free K
  entries; keep some fixed; drop a state).
- `segcheck.c`: checks a table segment by segment on S forms for a range
  of n. `seg.py`, `use2.py`, `small.py`: segment costs, entries read per
  value, entries read only by small values.
