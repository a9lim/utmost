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
   (compact `A^3`) that crosses no `Ebar` in any class. So a clean pass
   reads at most 2 chars, and over every two-member `B`-family packet
   (197 packets with closure) at most 3. The only `Ebar`-keeping cycle is
   `Bw10 ↔ (B Bbar)`, and it emits an `Aw4` every second char.
2. **Nothing restores [ran].** The 2-char read moves the chars apart by
   `ΔL = −14`, `Δphi = +14` per pass. The near field (tight pairs) has
   catalytic transits (`Bw10 → Bw10`, `(B Bbar) → (B Bbar)`) and a
   reflector with no exhaust, but each changes its pair's spacing.
3. **Data never get past a `B` source [ran].** `A^m + B^n` cancels unit
   for unit in every class for every compact pair tried. So every datum a
   pass emits is spent on a later `B` of the same stream. A `B`-fed tape
   is a divider of its own supply, and its right output never leaves the
   gap between the tape and the source.
4. **The only `B` source is Cook's gun, and an `Ebar` ahead of it kills it
   [read: supply lane, 150 of 150; hand: why].** Each hit pushes a char
   262 to 432 `L`-units toward the gun, while the `Ebar` frame recedes
   from it by only 8 `L`-units per gun period.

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
