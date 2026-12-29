# Rule 110: a uniform blank source for the swap layout

Started 2026-12-29. Lane: the right-side engine of route (a) in
[`rule110-map.md`](rule110-map.md) §3. Does any object ahead of a trailing
gun turn the gun's `B` stream into uniform blanks that ride with the swap
tape's right end ([`rule110-swap.md`](rule110-swap.md)) without backing
into the gun? Is there any other autonomous uniform `F` source?
Background: [`rule110-dress.md`](rule110-dress.md) (what persists ahead of a
gun), [`rule110-tag.md`](rule110-tag.md) (the `X` world and the `+78`
shift per crossing), [`rule110-supply.md`](rule110-supply.md) (`eta`).

Scripts: [`scripts/rule110/blank/`](scripts/rule110/blank/) (`drift.py`
imports the swap lane's `st.py`, `catalog.py`, `lib2.py`; under a second).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

The lane stopped early. The tag lane found route (a) dead in the clean
model: `F` blanks write one lasting symbol, so the tag system is unary. A
blank source would still be part of any swap layout, though, so what was
found is written down here.

## Where it stands (2026-12-29)

**No autonomous uniform blank source exists ahead of a gun in the clean
model, and the reason is kinematic plus one divisibility count.**

1. **`F` blanks can't come from the right or from the left [hand, from the
   speed table and catalog; ran for the tables].**
   - *From the right.* In the gun's frame an `F` drifts toward the gun at
     `+0.149` cells per step, and everything else between the tape and
     the gun moves the other way (`E` family `−0.007`, `G` `−0.074`, `B`
     `−0.240`). So every `F` made there reaches the gun unless a datum eats
     it first, and an `F` ahead of the gun kills it in every placement
     [read, dress].
     - The `B`s it meets on the way only help it along. In classes 0–2 the
       `B` crosses and pushes the `F` 5–12 cells further toward the gun.
       Class 3 gives `D1 A^2`, the `D1` becomes `E1` on the next `B`, and
       that `E1` is an accumulator.
   - *From the left.* In the tape frame an `F` moves right at `7/45`, while
     data and leaders move right at `14/15`, and `A + F` reacts in 6 of 6
     classes (5 give `Ebar`, 1 gives `Bbar C2`). So an `F` crossing the tape
     is caught by the next `A` that crosses it. The tape itself is no
     barrier: `F + Ebar` crosses in 6 of 12 classes, and the `Ebar` is moved
     about 15 cells left.
   - *From a stationary or slow source.* An `F` falls behind the tape in
     the lab (`−1/9` against `−4/15`). So `C2 + E3 → Bbar F C2 A4`, the
     one `C`-restoring `F` maker [read, map], can't feed a tape end, even
     given an `E3` stream.
   - *So:* `F` blanks can be made only at the tape's end, by an emitter that
     data can cross (so made of `Ebar`s), at most one per datum, and any
     surplus kills the gun. A uniform `F` stream has a surplus whenever the
     computation's append rate dips, so that is a source driven by the
     data, not an autonomous one. No `X + B` outcome in the catalog
     produces an `F` at all (below).
2. **Blanks of the `E` family wait, but a source fed by `B`s has to divide
   by about 30 or more [hand].**
   - Let a structure eat `k` of the gun's `B`s per period and come back
     as itself. Its period is then `P = k (77, −20) − m (4, −2)`, so that
     the next `B` meets it in the same class, and `eta(P) = 8k + 14m`, with
     `eta = 4t + 15x`, `eta(gun) = 8` and `eta(B period) = −14`.
   - Not backing into the gun needs `eta(P) ≤ 8k`, so `m ≤ 0`.
   - Laying `E`-speed blanks behind it at spacing `s` (in `eta`) needs
     `eta(P) = s` per blank. So `s ≤ 8k`: a blank costs at least `s/8`
     `B`s.
   - In the tag lane's `X` world every datum shifts the characters by
     `+78` and leaves the waiting blanks where they are. So new characters
     sit `s − 78` apart, and blank spacing has to be at least `78` plus a
     character gap. A 10-cell gap gives `s ≥ 228` and `k ≥ 29`.
   - *So:* a `B`-to-blank converter is a divider of ratio at least about
     30, running in a frame within `8/1155` of the gun's. This is the
     `B`-side mirror of the period-3 barrier on the `A` side.
3. **The clean catalog ahead of a gun has no such divider, and nothing
   that gets away from the gun [ran, `drift.py`, `out_drift.txt`].** No
   `X + B` outcome moves `X` away from the gun.
   - *Absorbers.* `E^n → E^(n+1)` in one class for each `n` from 1 to 7.
     The left edge stays put and the right edge grows 0–7 cells per `B`,
     3.9 on average, against the gun's recession of 0.53 cells per period.
     So the accumulator closes on the gun at about 3.3 cells per period,
     which is how the dress lane saw it die.
   - There is no carry: no `E^n + B` splits, so `E^n` counts and never
     emits.
   - `G1 → G^2` runs to the tape. `C1 → C2 → D1 → E1`, `C3 → E1`,
     `D1 → E1` and `D2 → Ebar A` all end in the `E` accumulator.
   - *Crossers.* `B` crosses `Ebar` (`eta +262`, 17.5 cells toward the gun)
     and kicks out an `A^2`, which annihilates the next two `B`s. So an
     `Ebar` ahead of the gun turns three `B`s into one `Bw10` going left,
     while it moves 17.5 cells toward the gun, and the gun recedes by only
     1.6 cells in that time. It is the one emitter on the list, and it
     dies at the gun. `F` is as in item 1.
4. **What's left [open].** A bound-state divider of ratio at least 30 ahead
   of the gun, outside the catalog. The dress lane's two-object dressings
   and 6,000 junk patches found nothing that persists ahead of a gun but
   `B`- and `G`-family objects [read]. With route (a) dead, this isn't
   worth pushing on its own.

## Log

- Read STATUS §"Rule 110 on finite rows", map, dress, swap, the head of
  supply, the tag lane's log as of 09:40, and the swap and supply tools.
- Speed table in `eta` and in the gun's frame, the `X + B` table for 15
  gliders, `E^n` edge growth, `A + F` and `F + Ebar` (`drift.py`,
  `out_drift.txt`, 1 s). The "cells moved" figures for `Ebar` and `F` come
  from core starts at one common time, so they depend on phase to within a
  few cells. The `eta` values are exact.
