Probe scripts of the bounce lane (`../../targets/4x2-bounce.md`), for the
`(10)^k` bouncer `0LB---_0LC0RD_1LD1LB_1RB1LA` and its kin.

- `sim.py`: parse a spec, step, print a configuration (`Q:LEFT[HEAD]RIGHT`).
- `tview.py SPEC CFG STEPS LO HI`: the tape in domain coordinates
  `t = c xor (i mod 2)` (`#`, `.`) at each turn.
- `rl.py SPEC CFG STEPS`: the domain lengths at each turn, the head's domain
  as `<cells left|cells right>`.
- `two.py CFG STEPS`: the domains at each R1 turn until one domain is left.
- `totw3.py SPEC N`: walls in a fixed window, change per event.
- `gaps.py SPEC N SEED`: R1 turns between new minima of the hull's walls.
- `gwalls2.py PARTIAL`: the exact walls level over a certificate's side
  automata (a `UTMOST_RANK_PARTIAL` line), the potential free on `(0, 0)`;
  prints a class cycle on which the walls rise when there is one. Needs
  `evalcert.py`, `dfeat.py` and `../lplevels.py`.
- `winsides.py R`: side automata knowing the `R` nearest cells, for
  `UTMOST_RANK_SIDES`.
- `realize.py`: tries to follow a class cycle with real tapes.
