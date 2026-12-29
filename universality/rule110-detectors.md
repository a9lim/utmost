# Rule 110 detectors: the detector side, finished

Started 2026-12-28. Lane: make the detector side of the Rule 110 route
complete, so that if `R110.Universal R110.eventD` lands (sibling lane,
`rule110-eventd.md`) every cell it can move is ready. Pieces: (1) `R110D36`
at `(3, 6)` in Lean (`halts_iff`, `witness`), with its 106 bare
mis-simulations handled; (2) `(4, 4)` with the extra symbol a `1` cell,
the search finished; (3) the other `(3, 6)` candidates' events.
Background: [`rule110-engine.md`](rule110-engine.md) §2–4.

Scripts: [`scripts/rule110/detectors/`](scripts/rule110/detectors/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

### 1. `R110D36` at `(3, 6)`: how it works, and the pad

`R110D36 = 0RA3RA4RB1LA2LA0LB_2LA4RA4RC5LB4RC---_4LC4RA3RC3RA5RA3RB`,
symbol values `001010`: blank, `1`/`2` a cell at rest (`0`/`1`), `3`/`4`
a cell the pass has written (`0`/`1`), `5` a marked `0`.

**How it works [hand, traced by `trace.py`].**
- Pass: `A B C` on `1`/`2` are `R110F`'s pass, writing `3`/`4` (`A1 = 3RA`,
  `A2 = 4RB`, `B1 = 4RA`, `B2 = 4RC`, `C1 = 4RA`, `C2 = 3RC`).
- Walk home: `A` on `3`/`4` turns them back into `1`/`2` going left
  (`A3 = 1LA`, `A4 = 2LA`); `A0 = 0RA` turns at the left end. `A` is both
  the first pass state and the walker, which is how three states suffice.
- Row ends `0 1` (pass ends in `B`): `B0 = 2LA` writes the new wall at rest
  and walks home.
- Row ends `1 1` (pass ends in `C`): `C0 = 4LC` writes the new wall as `4`
  and reads `new_{b-1}`. A `3` (row ended `1 1 1`): `C3 = 3RA`, `A4 = 2LA`,
  home. A `4` (row ended `0 1 1`): `C4 = 5RA`, `A4 = 2LA`, `A5 = 0LB` blank
  that cell, a *hole*, and `B` stands left of it.
- The hole walks left over the run of `1`s: `B4 = 4RC`, `C0 = 4LC`,
  `C4 = 5RA`, `A4 = 2LA`, `A5 = 0LB` (five steps a cell; the cell the hole
  leaves is `2`).
- At the first `0` the hole stops: `B3 = 5LB` marks `0`s with `5` going
  left. At a `1` (`B4 = 4RC`), `C5 = 3RB` restores the nearest mark and `B`
  reads the next cell: another `5` halts (`B5 = ---`, two `0`s in front);
  the hole means one `0`, so `B0 = 2LA` fills it and `A` walks home.
- Past the left end of the row, `B0 = 2LA` writes a `2` on the blank, `A0`
  turns, `A2 = 4RB` and `B` reads the `5` it left: halt.

So the round on `x` halts iff `x` ends `0 1 1` and the run of `1`s ending
`next x` has two `0`s in front of it, or reaches the left end after at
least one `0`: with the pad, exactly `R110.eventD`. Without it, a run that
reaches the left end of the tape with no `0` in front (`next x` all `1`s,
only in the first rounds of rows a few cells wide) makes `B0` write a stray
`1` left of a hole: the 106 bare mis-simulations.

**The pad [ran].** `d36check.py` (its own simulator and Rule 110, the
statement `halts_iff` makes: rows `prefix ++ 1` with leading zeros kept,
tape `0 :: x`, round = an `A0` turn): every row of `N` cells ending in `1`,
30 rounds: `N = 14`: 6,154 halt in the first `eventD` round, 2,038 run
exactly with no event; `N = 16`: 24,584 and 8,184; no mis-simulation. The
pad is the one `R110D63` uses, so `R110D36`'s Lean statement is word for
word `R110D63`'s, on the same encoding `0 :: x`, and one
`Universal eventD` serves both cells.

**Lean [lean].** `lean/Universality/R110D36.lean`: `R110.D36.halts_iff`
(for every `Valid x`, the machine from `(false :: x).map rest` in `A`
halts iff `∃ k, eventD (iter next k x)`), the same statement as
`R110.D63.halts_iff`, and `R110.D36.witness : Universal eventD →
UniformUTMWitness D36.machine`. Axioms `[propext, Quot.sound]` for both.
Proof: `pass` (reads `1`/`2`, writes `3`/`4`), `home` (the converting walk
and turn), `round_b`, `round_c1`, `round_c0`, with `walk` (the hole, by
induction on the run, ending in `marks2` or `halt_end`), reusing
`D63.parts`, `D63.front_eq` and `D63.false_mem_outs` for the CA side.
`lake build Universality.R110D36`: 9 jobs, a second each; the module is
additive (imports `R110D63`, imported by `Universality.lean`). The table
literal is `utmost lean`'s output, diffed line for line.

