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
  width of the gliders emitted per period. (Superseded: with the sign as
  first written this gave "two `A`s per 32 steps"; with Cook's sign, see
  "Correction (widths)" below, the stream object has width `−96 ≡ 2`, and it
  is five `A`s.)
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
| 3 | 38: 0, 40: 1 | 32 | **ether + one five-`A` object (width 2) per 32 steps**, defects 12–14 cells | (70, 5, 3) |
| 4 | 38: 1, 40: 0 | 32 | **ether + one five-`A` object (width 2), other arrangement, per 32 steps**, defects 17–18 cells | (123, 5, 3) |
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
400 zeros 1`: ether behind the front, a width-2 defect every 32 steps,
moving at `2/3`). The `−1/2` states lay down no ether.

**What reaches the data.** In states 3 and 4 the front's stream is the only
thing it sends right: one A-speed object per 32 steps, spacing
`32 · 5/3 = 160/3` cells at a fixed time (gaps 53, 52, 55 repeating), one
arrival every 80 steps at a fixed cell; the stream's symmetry group is
generated by `(3, 2)` and `(32, −32)`. In states 0, 1, 2, 5 the front sends
nothing right at all: its pattern moves left at `1/2` (state 5: ether with a
`B` every 32 cells; states 0 and 2: `B`s packed every 16 cells, no ether),
so it never leaves the half-line `x < −t/2`, and its far edge is the last
`B`, followed by clean ether (`ether:4`, `ether:7` caps, `t` up to 8000).

**Correction (widths).** The first version of the defect finder had the
width sign backwards; it is now Cook's (`A = 6`, `A^n = 6n`, `B = 8`),
checked on Martinez et al.'s canonical strings: in ether written as
`EM = 11111000100110` repeated, `EM^k 111110 EM^k` is one `A` and
`EM^k 11111010 EM^k` one `B`; each `B` annihilates one `A`, and `n` `B`s
annihilate `111110^n`. So the stream objects have width 2, not 12.

**The stream object is five `A`s [ran].** `bcount.py` inserts `k` canonical
`B`s into the ether just ahead of one stream object: widths go
`2 → 10 → 4 → 12 → 6 → nothing` for `k = 0..5`, and a sixth `B` survives.
After four `B`s what is left is exactly a canonical single `A`
(`ident.py`, space-time windows). By eye (`render.py`, and side by side
with the `A^4` of Cook 2009's block `B`, read from the Cook lane's
`blocks.txt.gz`), the state-3 object is **Cook's `A^4` with one more `A`
packed on its trailing (left) side**: rows `#####.#####...###.###`,
`###...#..##.###.#`, `#..##.#..##.#####.###` against Cook's `###.###...`,
`#..##.###.#`, `#####.###.#####`. (Cook's `A^4` is the compact form; the
staircase `111110^4` is four `A`s at a wider packing.) The state-4 object is
also five `A`s, arranged differently (a staircase pair and a compact part).

So the front emits, every 32 steps, an `A^4` of exactly the kind Cook's
ossifiers are made of, with a single `A` stuck behind it. No state emits
anything else, and the rate is fixed: one object per `80/7` `B`-units of
`A`-line spacing (the `(32, −32)` period projected onto the `B` direction).
Cook 2009's ossifier `B A^13 B A^11 B A^12 B` has its `A^4`s about 400 cells
apart (an `A` block is about 28 cells, two ether periods, 6 `B`-units), and
`v` blocks between ossifiers: the front's stream is about seven times
denser than the inside of an ossifier and hundreds of times denser than the
ossifier stream as a whole.

**Which seeds reach which state [ran].** `which.py` matches the front's
first 160–200 offsets against the six states at every time shift.
Shortest seeds on zeros: `1` → 3, `1001` → 5, `100001` → 4, `101000011` →
2, `101001001` → 0. Among all seeds of length 13 (2048 with both ends 1):
state 5 1077, state 3 610, state 4 269, state 2 51, state 0 41. Among 2000
random 60-cell seeds: 5 1126, 3 461, 4 300, 0 65, 2 48. **State 1 was never
reached** (those, the 300-seed and 1770-seed batches, about 4000 in all);
whether some finite seed reaches it is **[open]**. Bare ether cut against
zeros reaches state 3 at 12 of the 14 phases and state 2 at phases 4 and 7.
So a finite seed can choose between "nothing ever" (0, 2, 5) and the
five-`A` stream in two arrangements (3, 4); it cannot choose the rate, the
glider type, or any other stream.

**Transients [ran].** A bare ether cut is dirty: in its first few hundred
steps it sends a few `A`s, `A^2`, `A^4` rightward and leaves a stationary
`C`-like object (`cleancap.py`, `cap.py`). No prefix up to 6 cells, at any
of the 14 phases, gives a clean cap (nothing right-moving or stationary
besides the stream itself). Junk made of `A`s can be cancelled by `B`s
placed ahead of it. A stationary leftover is worse than it looks: by §2 any
slow glider in the stream turns into the eater `E3`, so a dirty cap that
leaves a `C` behind replaces the front's stream by `E3`'s thinned one (one
`A` per 213 steps) rather than blocking it.

## 2. Gadgets in the stream: eaters that divide and recede [ran]

`probe.py`, `probe2.py` (glider-level pictures), `chain.py`, `gadget.py`,
`stage.py`, `longrun.py`. A gadget is a chain of gliders inserted in the
ether ahead of a front in state 3 or 4 (the front's exact eventual pattern
to depth 700, continued by ether of matching phase). Glider words, found by
`gliders.py` and now with Cook's widths, are in `r110.GLIDERS` (`C2 = 000`,
`C1 = 0^9`, `C3 = 0^11`, `Ebar = 0^7`, `F = 0`, `B = 00000011`, … inserted
into `ES`-phase ether). A gadget is called periodic when a window of ±80
cells around it repeats exactly under a translation `(dt, dx)` in the
stream's symmetry lattice, `a (3, 2) + b (32, −32)`, checked at two times.

**Every stationary or slow glider becomes the same eater.**

| front | gadget (any of) | period `(dt, dx)` | objects eaten per period | velocity | output per period |
|---|---|---|---|---|---|
| state 3 | `C1 C2 C3 D1 D2 E Ebar F` | `(213, −18)` | 3 (15 `A`s) | `−6/71 ≈ −0.0845` | one `A` (width 6), outputs 160 cells apart |
| state 4 | `Bbar C1 C2 C3 D1 D2 E Ebar F G` | `(331, −46)` | 5 (25 `A`s) | `−0.139` | two width-12 objects, 96 cells apart, pairs 267 cells apart |

Call them `E3` and `E5`. The placement does not matter (five distances,
two states); `B` and `Bbar` (which annihilate `A`s) and `G` do not settle
in 6000 steps. Width balance holds per period: `3·2 = 6` (`E3`),
`5·2 ≡ 2·12` (`E5`). The first collision is forced, since an `A^n` and a
`C2` collide in only one way (cross product of their `(A, B)` periods
`(1, 0)` and `(1, 1)`), and the eater is then an attractor: "anything in the
way" turns into it. So the stream can be eaten forever by a single `C2`, and
the eater recedes from the computation, which matters because Cook's tape
drifts left without bound (appended on the left, consumed on the right).

**A second stage.** Fed by `E3`'s single `A`s, any `C` becomes an eater of
period `(1689, −154)`: 8 `A`s in, one `A` out (1280 cells apart), velocity
`−0.0912` (`E8`). It is *faster* than `E3`, so it catches it: run from 200
cells apart, the two meet and both are destroyed by `t ≈ 25,000`, after which
the stream flows freely. **[dead]** as a chain. Fed by `E5`'s pairs, a `C`
(or `Ebar`) becomes an eater of period `(1450, −100)`: 4 `E5` periods (20
stream objects, 100 `A`s) in, one width-12 object out (1067 cells apart),
velocity `−0.069`, *slower* than `E5`, so the two separate (`F4`). A `D2`
instead gives `(647, −102)`, one `A` per 2 periods, `−0.158`, faster than
`E5`. So state 4 → `E5` → `F4` is a two-stage divider by 20 whose stages
move apart, every stage a single `C2` in ether.

The speed of an eater fed by objects `S` cells apart (fixed time) that
pushes it `δ` cells left per object eaten is `v = −2δ / (3(S − δ))`
**[hand]** (checks: `E8`, `δ = 19.25`, `S = 160`, gives `−0.0912`). So
later stages, fed more sparsely, are slower, which is the order a chain
needs (each stage at least as slow as the one to its left), except where a
stage pushes much harder per object than the one before it (`E3` → `E8`).

**A third stage breaks the state-4 chain.** `C2@200, C2@1500, C2@4000`
(`longrun.py`, 100,000 steps): the third `C2`, fed by `F4`'s width-12
objects (1067 cells apart), settles moving at about `−0.137`, so each of
them pushes it about 180 cells, ten times what `E8`'s `A`s do. It catches
`F4` by `t ≈ 40,000` and both are destroyed, leaving `E5` alone. **[dead]**
as a chain of plain `C2`s. The failure is the same as `E3 → E8`: an eater's
speed is set by how hard its input pushes, and the outputs of these eaters
push harder than their inputs.

**Two `C2`s close together** (30–100 cells apart) do not make a deeper
divider: the first objects knock the pair out as an `A`-speed object of
width 10 or 12, and the stream then flows past unobstructed.

## 3. What a left side made from the front would still need [hand]

The pieces found, and the gaps between them and Cook's left side:

1. **Raw material, free.** A state-3 front emits Cook's own `A^4` every 32
   steps, each with one extra `A` packed behind it. Nothing from inside can
   reach that trailing `A` before the `A^4` (it is behind, and `B`s, the
   only clean `A`-killers, come from the right), and a lone `A` meeting
   fresh tape data turns a `C2` into a `C1` (Cook 2004 §4.6). So the raw
   objects cannot ossify as they are. A gadget that strips the trailing `A`
   and passes the `A^4` would need a collision that is transparent to an
   `A^4` and absorbs an `A`; with a `C2` that is impossible (one collision
   type, and `A^4 + C2` is destructive), other targets not tried **[open]**.
2. **Thinning, free and receding.** A single `C2` (or almost any slow
   glider) becomes `E3` or `E5`, which eats the stream forever, emits a
   thinned stream, and moves left at `0.085` or `0.139`, much faster than
   Cook's tape drifts (about one character, ~70 cells, per ossifier period,
   `≈ 42 v` steps at a fixed cell: `~0.002` for `v ~ 1000`). Periodicity is
   a finite check (a window repeating under a translation of the stream's
   lattice), which is what a Lean statement would need.
3. **Deep division is the gap.** Cook's ossifiers must come no more often
   than the longest silence of the moving data, `v` blocks (`~6 v` `B`-units,
   hundreds to thousands); the front gives one object per `80/7` `B`-units.
   Dividers chain only if each stage is at least as slow as the one to its
   left, and with plain `C2`s the second (`E3 → E8`) or third (`E5 → F4 →`)
   stage is faster and destroys the chain. A stage that divides without
   being pushed harder (a lighter output, or an eater whose push per object
   is small) is the missing part **[open]**.
4. **Shape is the other gap.** An ossifier is four `A^4`s at fixed gaps
   (Cook 2009: 13, 11, 12 `A` blocks, ~400 cells apart in the compiled
   row), with "↗5" relations between them. The eaters emit one object per
   period (an `A`, or width-12 objects), never a group of four `A^4`s. A
   final stage would have to emit that group per period; nothing of the
   kind was found **[open]**.

So the front supplies the right material (`A^4`s) at the wrong density with
a contaminant, and Rule 110 supplies cheap receding dividers. What is
missing is a divider chain whose speeds are ordered, and a shaper. Neither
is ruled out; both are searches over small glider combinations with a
finite periodicity check as the acceptance test. With the front in a null
state (0, 2, 5) the left side is clean ether forever, and the whole left
supply would have to be an interior gun moving left, a harder object.

**Every third stage tried fails [ran].** Fed by `F4` (state 4, `C2@200,
C2@1500`, third glider at 4000), each of `C1 C3 D1 D2 E Ebar F G Bbar`
either is destroyed by `F4`'s output or catches `F4`; by `t = 80,000` only
`E5` and debris are left in every case (`longrun.py`).
