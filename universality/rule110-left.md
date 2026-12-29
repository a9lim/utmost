# Rule 110's left front and the ossifier stream

Started 2026-12-28. Lane: on a finite configuration over a 0 background,
Rule 110's leftmost 1 moves left at speed 1, faster than any signal from
inside, so whatever the left side supplies is a fixed function of the
seed's leftmost part. Question: what exactly does the front supply (on
zeros, against ether), can a seed choose it, and can a fixed gadget turn it
into Cook's ossifier stream? Companion to [`no-shuttle.md`](no-shuttle.md)
§1 and §7.

Siblings (read, not edited): Cook spec and bench at
`agent-a67b798d89ce383d2/universality/rule110-cook.md`, right wall at
`agent-aba788f6357f57511/universality/rule110-wall.md`, halting and TM side
at `agent-a6cdbd171a64f97b2/universality/rule110-halt.md`.

Scripts: [`scripts/rule110/left/`](scripts/rule110/left/).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read `no-shuttle.md` (whole), its scripts `gun110.py`, `track110.py`,
  `interface110.py`; Cook 2004 §3.1 (glider table), §4.3 (left side);
  Cook 2009 §1.4–1.5 (block construction).
- Cook's ossifier, **[read]**: four `A^4`s (an `A^4` is four closely packed
  `A` gliders, width `4·6 = 24 ≡ 10 (mod 14)`), so one ossifier is 16 `A`s.
  Cook 2009 writes the left side as `[A]^v B [A]^13 B [A]^11 B [A]^12 B`
  repeated, a `B` block holding one `A^4`, an `A` block one strip of pure
  ether between `A`-slope seams (blocks repeat every 3 rows), with
  `v = 76·#Y + 80·#N + 60·#nonempty + 43·#empty` over the appendant list.
  Cook 2004 §4.3: consecutive `A^4`s inside an ossifier are "↗5" from each
  other (so an invisible that crosses one crosses all), and the gap between
  ossifiers has the form `A^4 (6k+5) A^4`, `k` large.
- Ether lattice **[hand]**: periods `A = (3, +2)` and `B = (4, −2)` (time,
  cells) generate the ether's lattice `L`, index 14 in `Z²`; ether is
  stationary (`(7, 0) ∈ L`), spatial period 14, and `(t, x) ≡ (0, 4t + x)
  (mod L)`, so a translation `(t, x)` moves ether by a width `4t + x mod
  14`. In the front's frame `(T, −T)` this is `3T mod 14`: ether alone has
  period 14 there.
- **Front-frame periods are powers of two [hand].** With offset `o` from
  the leftmost 1, `x_o(t+1) = F(x_{o-2}(t), x_{o-1}(t), x_o(t))`, and as a
  map of `x_o` this is `id` for `x_{o-1} = 0`, `set 1` for
  `(x_{o-2}, x_{o-1}) = (0, 1)`, `not` for `(1, 1)`. Offset 0 is 1, offset 1
  is 1 from step 1 on, offset 2 alternates, and an offset whose two inputs
  have period `P` has period `P` or `2P`. So at every fixed depth the
  front's pattern is eventually periodic with period a power of two, and
  any stream it emits is invariant under `(t, x) → (2^j, −2^j)`. In the
  ether lattice `(2^j, −2^j) ≡ 3·2^j (mod 14)`, which must equal the total
  width of the gliders emitted per period: for `2^j = 32`, `96 ≡ 12`, two
  `A`s' worth (an `A` is 6): one `A^2`, or two `A`s, per 32 steps, not one
  `A`. To be checked.
