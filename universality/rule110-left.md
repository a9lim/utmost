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
- Tools [ran]: `r110.py` (big-int stepping; ether phases; defects as
  boundaries between ether patches, width with Cook's sign, checked by an
  `A` and a `B` annihilating), `gliders.py` (small gliders by insertion),
  `front.py`, `survey.py`, `track.py`, `attractors.py`, `classify.py`.
  A first defect finder that counted uncovered cells hid narrow gliders
  sitting on a seam (zero uncovered cells); the patch-boundary version
  does not.

## 1. The front has exactly six eventual states [ran + hand]

`attractors.py` builds the front's eventual state depth by depth from the
recurrence above. With the two inputs periodic of period `P` (a common time
origin), a depth is **forced** if a `set 1` occurs in the period (one
sequence, period `P`), a **doubling** if not and the number of `not`s is odd
(period `2P`; the two starting values differ by a shift of `P`, which fixes
every shallower depth, so it is only a choice of time origin), or **free**
if not and the number is even (two complementary sequences: two genuinely
different states). Depths 2, 3, 5, 7 double (period 16), and then:

| state | free depths (choice) | period | deep pattern (lab) | certificate `(o0, K, τ)` |
|---|---|---|---|---|
| 0 | 38: 0, 40: 0, 41: 0 | 32 | non-ether background moving at `−1/2` | (135, 2, 4) |
| 1 | 38: 0, 40: 0, 41: 1, 48: 0 | 32 | same kind | (261, 2, 4) |
| 2 | 38: 0, 40: 0, 41: 1, 48: 1 | 32 | same kind | (217, 2, 4) |
| 3 | 38: 0, 40: 1 | 32 | **ether + one `A^2` (width 12) per 32 steps**, defects 12–14 cells | (70, 5, 3) |
| 4 | 38: 1, 40: 0 | 32 | **ether + one width-12 pair per 32 steps**, defects 17–18 cells | (123, 5, 3) |
| 5 | 38: 1, 40: 1 | 64 | a few defects, then a background moving at `−1/2` | (383, 2, 4) |

No free or doubling depth occurs past 48 on any branch to depth 20,000
(4 s). The certificate makes that a proof rather than a run: from depth
`o0` on every depth is forced and `S[o + K](t) = S[o](t − τ)` holds at
`o0` and `o0 + 1`; a forced depth is a function of the two above it, so
the relation propagates to every deeper depth, and the state is known at
all depths. The deep pattern moves `K` deeper per `τ` steps in the front's
frame, lab velocity `K/τ − 1`: `+2/3` (the `A` line `(3, 2)`) for states
3 and 4, `−1/2` (the `B` line `(4, −2)`) for the rest.

So the brief's "front on zeros makes a non-ether period-32/64 pattern" and
"front against ether lays ether and `A`s" are the same object seen from two
seeds: a single 1 on zeros reaches an `A`-stream state too (`front.py 4000
400 zeros 1`: ether behind the front, a width-12 defect every 32 steps,
moving at `2/3`). The `−1/2` states lay down no ether.

**What reaches the data.** In states 3 and 4 the front's stream is the only
thing it sends right: one width-12 object (two `A`s) per 32 steps, i.e.
spacing `32 · 5/3 = 160/3` cells (gaps 53, 52, 55 repeating) and one
arrival every 80 steps at a fixed cell. In states 0, 1, 2, 5 the front
sends nothing right at all: its pattern moves left at `1/2`, so it never
leaves the half-line `x < −t/2`, and what the data sees from the left is
whatever the seed put between, plus the far edge of that background,
an interface receding at `1/2` (looked at below). No state emits single
`A`s, `A^4`s, or anything other than the width-12 pair.
