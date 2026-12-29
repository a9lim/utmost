# `V37b` at mean 2: can a domain carry a signal? Working notes

Started 2026-12-28, one lane. Inputs: [`v37b-medium.md`](v37b-medium.md)
(sections 2 and 5 above all), [`v37b-mean.md`](v37b-mean.md),
[`7x3-variants.md`](7x3-variants.md) sections 3 and 5,
[`reversible.md`](reversible.md) section 6, [`strict-chase.md`](strict-chase.md)
sections 4 and 7. Scripts: [`scripts/v37b/`](scripts/v37b/). Marks: **[ran]**,
**[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

Mean 2 means `P = 2^k`, `σ = 2P` (register `4P`). Group form as in
`v37b-medium.md`: a group `s^a t` read at entry `q` emits `t^(q − a) s`,
`a > q` halts.

## 0. Log

- (start) Read the inputs. First thing worth writing down is a reading of
  `v37b-medium.md` section 2 that the earlier probes did not use: a
  perturbation that keeps the sector (moves an `s` between groups) is a
  set of `±1` units carried by the *reference* run's `D`, so it cannot
  change the reference. Section 1 below.

## 1. Domains do carry moving defects: dipoles, not charges **[ran]**

`v37b-medium.md` section 5 put one charge (a hole or a double) into a
domain, and that halts on every non-constant program. A charge changes the
sector, though: everything to its right is read one phase off per
generation (the shear), and a domain read off its phase is not a domain.
The defect that keeps the sector is a *unit*: one `s` moved by one group
(`+1` at `i`: an `s` from group `i` to `i + 1`; `−1` at `i`: from `i + 1`
to `i`). That is a hole and a double side by side, a dipole.

`scripts/v37b/dipoles2.py` puts one unit at every place of one period of
`n` copies of each placed domain (`walls.placed`) and runs 60 to 120
generations. Units that survive and move (speed in groups per generation,
relative to the domain):

| program | domain (phase, tail) | `+` units | `−` units |
|---|---|---|---|
| `2 2 2 2` | `1111` (vacuum) | every place, speed 1 | every place, static |
| `1 1 3 3` | `2101` (2, 2) | 3 of 4 places, speed 4/3 | 1 place, static |
| `0 1 6 1` | `3001` (2, 3) | 2 places, speed 2 | none |
| `0 0 4 4` | `4000`, `3100` | static | static |
| `1 2 1 4` | `2011` | every unit halts | every unit halts |

So a period-4 domain can carry a moving signal; what it can't carry is a
charge. (The other `2 2 2 2` domains `1120`, `1210`, `2020`, `2110` have
static units only.)

## 2. What two units can do when they meet: nothing but halt **[hand, ran]**

`v37b-medium.md` section 2: for two runs of one program in one sector
(same `X0`, `S0`, `p0`), `Δ(m) = D'(m) − D(m) = A(m) − A'(m)` and each
`Δ(k)` is pushed onto `(D(k), D(k) + Δ(k)]` (or `(D(k) + Δ(k), D(k)]` when
negative), `D` the reference run's. Three things follow that the earlier
note didn't draw out.

**(a) Units never cancel.** A `+` contribution from `k` and a `−` one from
`k'` can share a place `m` only if `k < k'` and
`D(k') − D(k) < Δ(k) + |Δ(k')|`. But `D'(k') − D'(k) = Σ_{k<i≤k'} b'_i`
and the perturbed run reads those groups without halting, so every `b'_i ≥ 0`
and `D(k') − D(k) ≥ Δ(k) − Δ(k')`. So while the perturbed run lives, **the
number of units is exactly conserved**, not just non-increasing.
`scripts/v37b/nocancel.py` checks the push-forward formula at 264,855
places of 1,168 random same-sector pairs (programs of any mean, `P ≤ 8`)
and finds no place hit by both signs.

**(b) Order is preserved.** If `Δ ≥ 0` everywhere then every contribution
is positive, so `A ≥ A'` holds along the whole stream: inside a sector the
system is monotone and its `l1` distance is an invariant. It is the
discrete analogue of Kruzhkov's `l1`-contraction for entropy solutions of a
scalar conservation law, which fits the forced-Burgers reading of
`v37b-medium.md` section 5.

**(c) Units are test particles.** Their paths are fixed by the reference
(a `+` unit at `k` goes to `D(k) + 1`, a `−` unit to `D(k)`), each
independently of the others except that same-sign units at one place go to
consecutive places. In a placed domain the two maps are lifts of degree-one
monotone circle maps of `Z_B`, so `+` units have one rational speed `ρ+`
and `−` units one speed `ρ− ≤ ρ+`, two units of one sign stay within one
period of each other for ever, and a `+` behind a `−` approaches it when
`ρ+ > ρ−`. When it gets there the run halts, because by (a) it can't
cancel. A unit can't move or change a wall: the perturbed run is the
reference plus the units, wherever they are.

`scripts/v37b/pairs.py` (two units in a long block of one domain, 100 to
150 generations): in the vacuum `1111`, `+` then `−` halts in 44 of 44
placements, `+ +`, `− −` and `− +` survive with both units in 44, 44 and 40
(4 invalid); in `2101` on `1 1 3 3`, `+` then `−` halts in all 25 valid
placements; in `3001` on `0 1 6 1`, in all 11. No pair ever annihilated.

So the gate set of dipoles is: pass (same sign, or separating), and halt
(opposite signs meeting), with the halt timed by the reference alone. That
is the timed halt a construction needs, and it is all they do. Whatever a
universal construction at mean 2 computes has to be computed by the
unit-free part of the run, which is fixed by the sector `(X0, S0, p0)`
plus a conserved, bounded number of units: two runs of one sector stay
within `l1` distance `X0 · S0` of each other for as long as both live.
Walls are where that leaves to look.
