Bench and probes for `universality/7x3-variants.md`. Run from this directory.

- `systems.py`: `N0`, `N1`, `M0`, `M1` by runs (section 1's form), checked
  against `../after-14x2/strict.py` (`Norm`), and the dual-rail identities
  of section 8, and the queue weights of section 9 (`weight_check`). About
  fifteen seconds.
- `segments.py`: the balanced segment layouts of section 10 (closure search,
  affine test, growth blocks); `check` asserts section 10's claims up to
  `P = 9` in two seconds.
- `v37b.py`: `V37b` at the command level and in group form, the staircase
  invariance and the regimes by program mean (section 5). About ten seconds.
- `probe_*.py`: the short probes of section 4 (dead entries, survivors,
  growth). Each under twenty seconds.
