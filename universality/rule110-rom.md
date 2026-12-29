# Rule 110 on finite rows: does the `B` multiplier read a static tape as a ROM?

Started 2026-12-29. Lane: the lead the grow lane left
([`rule110-grow.md`](rule110-grow.md), "What's left"):
`Ebar + B → B~w10 Ebar A~w12` keeps the `Ebar` and sends data right, so
a uniform stream of `B`s through a fixed tape of `Ebar`s might emit data
timed by the tape's spacings, again on every pass, which is what a cyclic
tag system's program needs. Four questions: (1) the `B~w` family's
chemistry against `Ebar` at every class; (2) whether a stream can pass
the same tape repeatedly with every `Ebar` restored; (3) whether the
data cross the tape and the rest of the row; (4) whether any source in
reach supplies the stream.

Scripts: [`scripts/rule110/rom/`](scripts/rule110/rom/) (on the swap
lane's `st.py`/`catalog.py`, the spacing lane's `slib.py`, the grow lane's
`glib.py`). Marks: **[ran]**, **[hand]**, **[read]**, **[open]**,
**[dead]**.

## Where it stands (2026-12-29)

**No ROM.** Each of the four questions fails on its own, and (3) fails for
every tape.

1. **The chemistry is a three-packet chain [ran].** From a lone `B` the
   left-mover runs `B → Bw10 → (B Bbar)`, keeping every `Ebar`, then at
   the third char either destroys it (3 of 6 classes) or emits an `Aw4`
   (compact `A^3`), which crosses no `Ebar` in any class. So a clean pass
   from `B` reads at most 2 chars. Over every two-member `B`-family packet
   (members up to 60 cells apart, 301 packets with closure) the
   `Ebar`-keeping graph has exactly one cycle, `Bw10 ↔ (B Bbar)`, which
   emits an `Aw4` every second char. Without it no path keeps more than 4
   chars, or 3 with only `A` and `Aw12` as data.
2. **Nothing restores [ran + hand].** On a 2-char tape the left char is
   read by `Bw10` (`ΔL = 432`) and the right by `B` plus two `A`
   crossings (`ΔL ≤ 262 + 2·78 = 418`). So every 2-char tape closes up by
   at least 14 `L`-units per pass. Under a uniform `B` stream it closes
   by 168 per two passes and dies at about 31 cells, 10 passes from 77
   cells. The near field (tight pairs) has catalytic transits (`Bw10 →
   Bw10`, `(B Bbar) → (B Bbar)`) and a `B → A` reflector with nothing
   going left, but each one changes its pair's spacing. Chained, the
   deeper pair's data are absorbed by the shallower one, so only the
   first pair's data come out.
3. **Data never get past a `B` source [ran].** `A^m + B^n` cancels unit
   for unit in every class, for every compact pair tried. So every datum a
   pass emits is spent on a later `B` of the same stream. A `B`-fed tape
   divides its own supply by `1 + m`, and its right output never leaves
   the gap between the tape and the source.
4. **The only `B` source is Cook's gun, and an `Ebar` ahead of it kills it
   [read: supply lane, 150 of 150; hand: why].** Each hit pushes a char
   262 to 432 `L`-units toward the gun, while the `Ebar` frame recedes
   from it by only 8 `L`-units per gun period. The `B`-family exhaust of
   the spacing lane's reader leaves on the wrong side: its `A` leaders
   would have to cross the ROM.

**What's left [open].** Packets of three or more members that the closure
doesn't reach. Near-field clusters beyond pairs (3-char scans sampled
only). A `B` source that recedes from the tape fast enough, which none
known does. Two by-products may matter elsewhere. A tight pair `(245, 49)`
turns a `Bw10` into `Aw12 A A`, sends nothing left and leaves its left
char exactly in place (the right one moves 448/14): a `B → A` reflector,
the opposite direction to the map lane's reflector search. A pair `(273,
21)` passes a `Bw10` unchanged and emits 7 `A` units.

## Log (appended as work proceeds)

- **Conventions.** Instances `(name, v)` are the swap lane's. For an
  `Ebar` displacement `Δ`, `L(Δ) = 4Δt + 15Δx` is 15 times its shift in
  cells in the `Ebar`'s frame (positive = to the right) and `phi(Δ) =
  2Δt − 3Δx`. Together `(L, phi mod 84)` determine `Δ` modulo the `Ebar`
  period `(30, −8)`. Tape separations are the spacing lane's `(L, d)`.
  The `B` family as compact trains: `B` (`B^1`, width 8), `Bw2` (`B^2`),
  `Bw10` (`B^3`), `Bbar` (`B^4`), with `n ≡ width (mod 7)`. `A`-family
  data: `A`, `Aw12` (`A^2`), `Aw4` (`A^3`, core `0`), `Aw10` (`A^4`).
- **The chain from `B` [ran, `rom/chem.py`, under a second].** Packets of
  same-speed left-movers, run against one `Ebar` in every class of the
  lattice of the two periods:

  | packet | classes | outcome | `Ebar` `ΔL/Δphi` | data |
  |---|---|---|---|---|
  | `B` | 2 | `→ Bw10`, kept | 262/68 | `Aw12` |
  | `Bw10` | 2 | `→ (B Bbar)₂₂` (`Bbar` 22 cells behind) | 432/6 | `A A` |
  | `(B Bbar)₂₂` | 3 of 6 | `→ Bw10`, kept | 318/54 | `Aw4 A A` |
  | `(B Bbar)₂₂` | 3 of 6 | destroyed (`Bw10 B`, `D2 Aw10`) | — | — |
  | `(Bw10 B)₃₈` | 2 | `→ (B Bbar)₂₂`, kept | 432/6 | `A` |
  | `Bw2` | 2 | destroyed (`B`, `G1 F Aw4`) | — | — |
  | `Bbar` | 6 | destroyed (`E1` and junk) | — | — |
  | `Bhat` | 6 | destroyed | — | — |

  Widths check: each kept outcome emits data whose `A`-count is the
  packet's width change over 6, mod 7. The cycle `Bw10 → (B Bbar) →
  Bw10` emits 7 `A` units per two chars.
- **`Aw4` crosses no `Ebar` [ran, swap `catalog.py` on `Aw4`].** All six
  classes destroy the char: `D1` (3), `Bbar~w10 F` (2), `C3` (1). `A`
  crosses in 4 of 6 (`ΔL` of the char: −146 at class 66, −62 at 24, +78
  at 80 and 10), `Aw12` in 3 of 6 (+16, −124, −166). So on the cycle, the
  `Aw4` emitted at char `k` hits char `k + 1`, which the `Bw10` has just
  read, and destroys it. A pass from `B` keeps every char only if the
  tape has at most 2 chars. A pass from `Bw10` keeps at most 1, and from
  `(B Bbar)` at most 2.
- **Exact CA agrees [ran, `rom/tape.py`, `rom/scan3.py`].** For `B` into
  2 chars 77 cells apart, both chars are kept. The displacements are
  432/6 (left) and 418/20 (right, which is 262 plus two `A` crossings at
  +78), with data `A A Aw12` and exhaust `B Bbar`. For 3 chars, with the
  outer gap 1155 and the inner gap over every ether-consistent `(L, d)`
  from 13 to 87 cells (158 configurations, both `B` classes), only 4
  configurations keep all three. Two are the tight pair `(315, 21)`
  (below). The other two leave `C2 C1` junk. Every other configuration
  loses one to three chars. With the outer gap tight too (315), none
  keeps all three.
- **The whole `B` family, two members at a time [ran, `rom/zoo.py`,
  `out_zoo40.txt`, 7 s].** Every packet of two of `B Bw2 Bw10 Bbar`,
  members 1 to 40 cells apart at every relative phase, if stable alone,
  plus the closure under left-moving products: 197 packets. Over all
  their classes there are 83 kept outcomes with only crossable data (`A`,
  `Aw12`), 18 kept with other data, and 455 destroyed or unsettled. The
  graph of kept-with-crossable-data outcomes has **no cycle**. Its
  longest path keeps 3 chars (`P159 → P196 → Bw10 → …`): from `B` 2, from
  `Bw10` 1, from `Bw2` and `Bbar` 0. Adding the other kept outcomes, the
  only cycle is `Bw10 ↔ (B Bbar)₂₂`, the `Aw4` one. In the clean model,
  then, no `B`-family left-mover reads more than 3 chars of any tape
  without destroying one. **[dead]**
- **The near field: catalytic pair transits exist, none restores its
  pair [ran, `rom/near.py`, `out_near.txt`, 6 s].** Of the 35 stable tight
  pairs (16 to 33 cells), with seeds `B`, `Bw10` and `(B Bbar)₂₂` in
  every class, the outcomes that keep both chars with no junk are:

  | seed | pair `(L, d)` | exhaust | data | `ΔL/Δphi` (left, right) |
  |---|---|---|---|---|
  | `Bw10` | `(245, 49)`, `(259, 35)` | none | `Aw12 A A` | 0/0, 448/14 |
  | `Bw10` | `(273, 21)` | `Bw10` | `Aw12 A~w12 A A A` | 346/68, 892/68 |
  | `Bw10` | `(399, 63)`, `(483, 63)` | `Bw10` | `Aw10 A A A` | 318/54, 416/82 |
  | `Bw10` | `(315, 21)` | `B` | `C~w4 A A` (a stationary `C~w4`) | 78/60, 316/74 |
  | `(B Bbar)₂₂` | `d = 21, 35`, `L = 343..483` (odd classes) | `(B Bbar)₂₂` | `A A Aw4 A A` | 432/6, 474/6 |
  | `B` | `L ≥ 441` | `(B Bbar)₂₂` | `A A Aw12` | as two separate chars |

  So a tight pair can be a catalyst (`Bw10` and `(B Bbar)` come out as
  they went in, each pass emitting 7 `A` units) or a reflector (`Bw10`
  becomes 4 `A`s and nothing goes left, the left char unmoved). Every one
  changes its pair, though. `(273, 21)` opens to 36 cells, `(399, 63)`
  becomes `(497, 7)`, which isn't catalytic, and `(B Bbar)` widens its
  pair by exactly `(3, 2)` (`ΔL = 42`, `Δphi = 0`) per pass, so after
  about four passes it leaves the window and acts as two chars.
- **`A`-family data cancel `B`-family objects unit for unit [ran,
  `rom/cross_b.py`].** `A`, `Aw12`, `Aw4`, `Aw10` against `B`, `Bw2`,
  `Bw10`, `Bbar`, every class: `A^m + B^n → A^(m−n)` or `B^(n−m)` or
  nothing (`Aw4 + B → A^2`, `Aw10 + Bbar → 0`, and so on). Against `Bhat`
  it gives `C`s, `F`, `Ebar` and junk. No class crosses. So a datum going
  right meets every later left-mover of the stream that feeds the tape,
  and is used up at one `B` unit per `A` unit. **[dead]** for any `B`
  source to the right of the tape. With `m` data units per pass, the tape
  takes one `B` in `1 + m` and its output never passes the source.
- **The gun as source [read + hand].** The supply lane ran it
  (`supply/ahead.py`). An `Ebar` ahead of Cook's gun kills the gun in all
  150 placements (gaps 0 to 340 cells, 8,000 steps). The arithmetic for
  any tape there: the `Ebar` frame recedes from the gun at `8/1155`
  cells per step, which is exactly 8 `L`-units per gun period `(77,
  −20)`. A pass takes `1 + m` periods (one `B` hits, `m` are cancelled)
  but pushes the char it hits by 262 (`B`), 432 (`Bw10`) or 318 (`(B
  Bbar)`) `L`-units toward the gun. Crossings by data from chars to the
  left add +78, −62 or −146 each. With `m = 4` (the 2-char read) the
  budget is 40 `L`-units against 418 for the right char and 432 for the
  left. Every tape ahead of the gun backs into it.
- **Every 2-char tape closes up [hand + ran, `rom/stream.py`].** Two chars
  far enough apart to be read separately: the right char is hit by the
  arriving `B` (+262) and crossed by the two `A`s the left char emits
  (each +78, −62 or −146, or absorbed), and the left char is hit by
  `Bw10` (+432, both classes). So the right char moves toward the left
  one by at least `432 − 418 = 14` `L`-units per pass, and restoring the
  spacing would need two crossings worth +170 in all, more than the +156
  the catalog allows. Exact run, 60 `B`s at 60.5 cells (`S = (77, −20) +
  12 (3, 2)`), into `(1155, 21)`: the settled separations go
  `(1155, 21) (1141, 35) (987, 21) (973, 35) (819, 21) (805, 35) (651,
  21) (637, 35) (483, 21) (469, 35)`, then the pair breaks. That is −14 at
  `d = 21` (both `A`s cross at +78) and −154 at `d = 35` (+78 and −62),
  168 per two passes. Each pass's 4 data units cancel the next 4 `B`s
  (the stream's count drops by 5 per pass). At the gun's own spacing (18.5
  cells) the tape breaks on the second `B`.
- **Near-field transits don't chain [ran, `rom/chain2.py`].** Two
  copies of a catalytic pair with a gap over every ether-consistent
  `(L, d)` from 33 to 107 cells, the seed in every class:
  - `(B Bbar)` through two `(343, 35)` pairs keeps all four chars in 3 of
    936 outcomes, and two `(357, 21)` pairs in 15 of 936.
  - `Bw10` through two `(399, 63)` pairs keeps all four in none of 312,
    and through two `(483, 63)` pairs in none of 284.
  - `Bw10` through two `(273, 21)` pairs keeps all four in 74 of 312.
    But every kept run shows only one pair's data (`Aw12 A~w12 A A A`).
    In the trace (`rom/trace.py`, gap `(1561, 77)`) the `Bw10` passes the
    right pair, which opens to 49 cells, and then the left pair. The left
    pair's data never cross the right pair: it absorbs them and stays two
    `Ebar`s at a new spacing (displacements 1032/12 and 1368/12, against
    346/68 and 892/68 alone). So a chain of such pairs outputs the first
    pair's data and buries the rest.
- **Zoo to 60 cells [ran, `out_zoo60.txt`, 12 s].** 301 packets:
  145 outcomes kept with crossable data, 27 kept with other data, 812
  destroyed or unsettled. Same graph as at 40 cells: no cycle with
  crossable data, longest path 3; with every kept outcome, the one cycle
  `Bw10 ↔ (B Bbar)`; without its `Aw4` edges, no cycle, longest path 4.
  The other kept data are `Aw4`, `Aw10` variants, `A~w12` variants and
  `G1`, a left-mover relative to the tape that runs into the unread
  chars.
- **Why `B` sources other than the gun are out of reach [hand].** A `B`
  stream has to come from the right of the tape. On a finite row that is
  the wall side, and the wall emits nothing leftward until it is lit.
  The left front emits right-movers (`A^4 + A`). The spacing lane's
  reader emits `B`-family exhaust (`Bbar`, `B~w4`, `B Bbar A`,
  `B B~w2 A`) timed by its tape, but leftward from a reader fed by `A`
  leaders from the left. A ROM fed by that exhaust would sit between the
  leader source and the reader, so the leaders would cross its chars,
  which they absorb in 2 classes of 6, and its data would cancel the
  exhaust. A source that works would have to recede from the tape in the
  `Ebar` frame by the push of each pass (at least 262 `L`-units per `B`
  for the char it hits, less the crossings), and no such source is
  known.
