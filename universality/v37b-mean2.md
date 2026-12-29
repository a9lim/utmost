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

## 3. The stream is the orbit of a region under one bijection (any mean) **[hand, ran]**

Section 2 is the shadow of a stronger fact, which holds at every mean.
Draw the stream as in `7x3-variants.md` section 5 (the `m`-th `t` is the
point `(m, A(m))`) and let `R = {(x, y) : x ≥ 1, y < A(x)}` be the region
under the path. With

    Ψ(x, y) = (X0 + Q(x) − y,  S0 + x − 1),

a bijection of `Z²` that depends only on the program, `p0`, `X0` and `S0`,
`Ψ` maps column `x` of `R` onto row `S0 + x − 1` of `R`: the cell
`(x, A(x) − j)` goes to `(T(x) + j, S0 + x − 1)`, `T(x) = D(x)` the `t`
written by the end of emission `x`, and the cells right of `T(x)` in that
row are exactly those under the path (the `(S0 + x)`-th `s` is the one
closing emission `x`). So, while the run lives,

    R = L ⊔ Ψ(L) ⊔ Ψ²(L) ⊔ …,
    L = R ∩ {y < S0} = {1 ≤ x ≤ X0, y < A0(x)} ∪ {x > X0, y < S0},

and a cell is under the path iff its backward `Ψ`-orbit, followed until it
drops below height `S0`, lands in `L`. Nothing in this is a simulation:
`A(X)` for any `X` is a search over backward orbits whose length is the
generation of `X`. `scripts/v37b/region.py` compares the membership test
with the simulated stream on random programs of any mean (`P ≤ 8`, entries
`≤ 5`) at the 71,049 cells within two of the path whose orbits use only
groups the run read (64,353 under, 6,696 over), and on the 17.9 million
cells of the boxes below them; no disagreement.

What it says.

- **`V37b` is linear except for the halt.** The run is a fixed set, the
  forward orbit of `L` under a fixed lattice bijection, read until the
  first place where it stops being a staircase with steps `a ≤ q`. (`Ψ`
  carries the moves `down` to `right` and `left one, down q_x` to `down`,
  and that second fact is the halt test of every generation.) No part of
  the dynamics feeds back into the geometry.
- **Superposition.** Two words of one sector have `L` and `L'` differing
  in the finitely many cells between their initial paths, so their regions
  differ by the `Ψ`-orbits of those cells, each one independent of the
  rest. The units of section 2 are those cells as they cross the path.
  Every run of a sector is one background region plus at most `X0 · S0`
  point orbits.
- **At mean 2 the orbits are explicit.** With `u = x − y`, `Ψ` is the
  integer standard map `u' = u + f(x)`, `x' = x + u' + S0 − 1`,
  `f(x) = Q(x) − 2x + X0 − S0 + 1`, `f` periodic mod `P`. Mod `P` it is a
  permutation of `Z_P²`, so on each of its cycles the orbit is a
  quasi-polynomial in the generation (linear in `u`, quadratic in `x` when
  the cycle's kick sum is nonzero). That is `P | σ` (the finite carry of
  `v37b-medium.md` section 3) in its exact form. At a Collatz-like map the
  linear part changes with the residue; here it never does, so each orbit
  carries no information beyond its cycle and its start.

## 4. Domains at period 8, by a search that doesn't enumerate words **[ran]**

`v37b-medium.md` section 5 looked for domains with `domains.py`, which
tests one lag only (the first child of some group read at that group's own
phase, `r ≡ 0`), and found none of 8 groups on 12 random period-8
programs. A domain can sit in place at any lag: `(u, p)` is in place at
every lag `≡ r (mod P)` when its cyclic emission is `u` rotated by `r`
(rotating the reference group to `u_i` changes `r` to
`r + D(i − 1) − i`). `scripts/v37b/domsearch.py` finds all of them by a
recurrence: output `E_j` fixes input `u_{(j + r) mod B}`, so with `u_0`
chosen to emit a `t` and the wrap of `s` onto `E_0` guessed, only about
`|r|` entries are free, and `r` runs over `(−B/2, B/2]`. It matches brute
force on every word at `B = 8` (`1 1 3 3`: 72 solutions, `0 0 4 4`: 30,
two period-8 programs: 0), and every solution it returns is checked to be a
rotation fixed point (1,313 on 34 programs). `B = 16` takes under a
second, `B = 24` 10 to 60 seconds.

On `1 1 3 3` it finds 6 placed domains of 4 groups and 14 of 8, against
`domains.py`'s 3 and 9; the new ones (`0112`, `0211`, …) sit at the other
lags.

**Period 8.** Of 300 random period-8 programs of mean 2 (entries `≤ 6`,
not of period 4), 17 have any domain of 8 or 16 groups and 283 have none
(`scripts/v37b/domsurvey8.py`); every one with a domain of 16 has one of 8.
On 12 random programs with entries `≤ 4`, 11 have no domain at 8, 16 or
24 groups (`scripts/v37b/dom8.py`), and on those 11, 2,000 random words
each halt or empty within 10 generations, while on the twelfth
(`0 2 1 1 3 4 2 3`, 6, 8 and 26 domains) 3 runs live, as cycles of 2 to
4 groups (`scripts/v37b/survive8.py`). So at period 8 the medium mostly
doesn't exist: a random program kills everything at once.

Where domains exist, so do moving units (`scripts/v37b/cyclic.py`, which
runs a cyclic word at any lag: `c' = E` rotated back by `r`). Speeds
relative to the domain, from 40 copies over `30B` generations:

| program | domain (`p`, `r`) | moving units |
|---|---|---|
| `0 2 1 1 3 4 2 3` | `22110110` (4, 2) | `−` at 8/3 |
| | `12120101` (4, 3) | `+` at 16/3 |
| | `12010112` (6, −3) | `+` at −8/3 (leftward) |
| `0 2 1 0 4 5 1 3` | `32100200` (4, 1) | `+` at 8/3 |
| | `13030010` (4, 3) | `−` at 16/3 |
| `1 1 2 3 1 4 2 2` | `12120101` (2, 1) | `+` at 2 |
| `0 1 2 3 2 3 0 5` | all 16 | two static placements each |

So period 8 does carry signals, in the few programs that have a medium at
all; section 2 says what they can do, which is pass or halt.
