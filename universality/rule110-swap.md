# Rule 110 from finite rows: the swapped layout

Started 2026-12-28. Lane: Cook's layout puts the complex supply (the table)
on the right, where there is no engine, and ossifiers on the left. The
opening the Cook lane named: a single `A` crosses an `Ebar` at 4 of 6
phases, so a **moving tape of `Ebar`-family gliders** could be read by
`A`-family leaders arriving from the left, the side with an engine. This
lane asks whether that layout has the reactions it needs (read,
accept/reject, append), which tag-like system it runs, what each side then
has to supply, and where halting shows.

Siblings read: `rule110-cook.md`, `rule110-left.md`, `rule110-wall.md`,
`rule110-halt.md`; running beside this one, `rule110-engine.md` (a slow
`E`-emitter at the wall, which is this layout's right-side supply too).

Scripts: [`scripts/rule110/swap/`](scripts/rule110/swap/).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## State of the swapped layout (2026-12-28, lane wrapped up early)

Short version: the reactions are not closed off (clean reads and clean
appends both exist), but the swap removes no engine. The right still needs
a uniform supply of `E`-family "blanks", the left has to produce the whole
table as an `A`-family stream, and halting still needs the depth-5 wall
detector. The details follow.

### 1. What the layout forces [hand + ran]

- **The tape is `Ebar`s.** Among `E`-speed gliders, `Ebar` is the only one an
  `A` crosses (4 of 6 classes). Compact `A^4` crosses it at 2 of 6. No
  `A^2`/`A^3`/staircase `A^4` crosses any `E^n` or `Ebar` (table in the log).
  So characters, and anything components must pass, are clusters of `Ebar`s
  only.
- **It's a FIFO: read on the left, written on the right.** A leader from
  the left meets the leftmost character first. Data must cross the tape
  to its right end and stop there.
- **The right end needs a converter that moves with the tape.** The tape
  moves away from the fixed wall at `-4/15`. Nothing `D`-family crosses an
  `Ebar` (`D1/D2 + Ebar` in the wall lane's catalog never cross), and `W`
  absorbs every `A`, so the passive wall can't turn data into characters.
  Three options remain: (a) a stream of blanks from a right-side engine;
  (b) a reusable converter riding at the tape's end (a "moving mirror");
  (c) something made at the read point that drifts right through the tape
  and lands at its end. (c) is ruled out [hand]: an `F` made at the read
  point is caught by its own datum at a fixed tape-frame distance
  (`δ/5`), which isn't the tape's end, and `A + F` never crosses. (b) has
  a width price: if it comes back as itself, `6k ≡ 7j (mod 14)` for `k`
  `A`s in and `j` `Ebar`s out, so `k ≡ 0 (mod 7)` and `j` is even.
- **The 7-`A` rule [hand].** The same arithmetic constrains the rest.
  Total Cook width is conserved mod 14, `A`s have even width and `Ebar`s
  width 7. A read whose products are only `Ebar`s (an acceptor that single
  `A` components can cross) needs a leader of `7k` `A`s. A rejector that
  erases a component and comes back as itself needs components of `7k`
  `A`s. `A`s only lower the `E` family (`E^n → E^{n-1}`, `Ebar → E2 → E1 →
  D1/C3`), so a high-capacity `E^n` rejector can't be built from leader
  `A`s and `Ebar` characters.

### 2. Reactions found [ran]

- **Read.** A single-`A` leader against a two-`Ebar` character
  (`search_read2.py 1 2`, `out_read_1x2.txt`; 528 placements, 2 s): 238
  placements are clean, meaning the leader is used up and only `E`-speed
  products remain, in two forms. `[E2, Ebar]` (absorbed by the first
  `Ebar`) and `[Ebar, E2]` (crosses the first, absorbed by the second).
  Which form you get is set by the second `Ebar`'s class. So a character
  can decide how the leader dies, and the products differ. Both contain an
  `E2`, though, which absorbs the next `A` (`E2 + A → E1` in all classes),
  so neither product is an acceptor that `A` components pass. That fits
  the 7-`A` rule. A leader of 7 `A`s, or a rejector, hasn't been searched
  **[open]**.
- **Append.** `A + E4 → Ebar` at 2 of 3 classes (the third gives `E3`),
  and in both converting classes the `Ebar` lands at the same place
  relative to the blank (`v = v_E4 + (2, 14)`). A train of 3 `A`s against 3
  `E4` blanks (`ossify.py 3`, `out_ossify3.txt`, 36 s): 1,480 of 8,820
  placements turn every blank into one `Ebar` with nothing else left over.
  Each datum converts the first blank, and later data cross the new
  `Ebar`s. The data spacings that work are `(phase, gap) = (0, 21..29)`,
  `(1, 18..20)`, `(2, 16..23)`, each for nearly every blank spacing. So
  appending is chemically available. The datum's class doesn't move the
  character, so a bit has to live in counts or in spacing set elsewhere
  **[open]**. `A + F → Ebar` (5 of 6) means `F`s would also work as blanks.

### 3. The tag system [hand]

With a read that consumes one character and an acceptor/rejector for the
appendant behind the leader, this is cyclic tag on a moving queue, which
is universal (Cook). The missing pieces are exactly the ones Cook needed
an "oracle" for: a leader that leaves an `Ebar`-only acceptor (7k `A`s), a
rejector, and the next leader absorbing either one.

### 4. What each side needs [hand + ran]

- **Right.** A uniform `E4` (or `F`) stream. The condition is the reverse
  of Cook's ossifiers. Blanks must come at least as fast as characters are
  appended over every long window, or the conversion point walks into the
  engine. Extra blanks wait harmlessly at the tape's end, because the
  tape-frame picture is a fixed array of slots, filled from the left by
  data and emptied from the left by leaders. Even so, it's still an engine
  with no input, the object the engine lane is after (any uniform `E`-family
  emitter of `E4`s or `F`s would do).
- **Left.** The whole table as a periodic `A`-family stream, with leaders
  of at least 7 `A`s by §1. The front's `A^4 + A` objects cross an `Ebar`
  at no phase (Cook lane), so they can't be components as they stand.
  `E3`'s output (single `A`s, 160 cells apart, left lane) is the right raw
  material, and Cook's guns are a second `A` source. No modulator with a
  program-length period is known. That's harder than Cook's ossifier
  supply, which is one shape repeated.

### 5. Halting [ran + hand]

- **What the cheap wall detector sees (`wallhit.py`, `out_wallhit.txt`,
  0.4 s).** On the ether-class wall `W`, a `D1` or `D2` arrival shows the
  5-suffixes `00001`/`00011` (the halt lane's depth-5 event) at every one
  of 280 placements each. `A`, trains of 2, 3, 4 or 7 `A`s, and parked
  `C1/C2/C3` never do. So in any layout, a halting channel to that
  detector has to deliver a `D` to the wall. This is the same detector the
  halt lane priced at 18 entries in `(8, 3)`. With the engine lane's §1 (no
  wall stays in `P3`) and the halt lane's depth-4 blindness, nothing at
  depth 4 or less sees any halt.
- **In the swapped layout.** The halt itself happens in the middle, as in
  Cook's: appending stops, blanks pile up, the tape drains, and a leader
  meets an unconverted `E4` at the read point. A `D` can't reach the wall
  from there, because `D`s don't cross `Ebar` and no `A`-family object
  crosses `E4`. One channel exists on paper. Make the halting state grow
  the tape linearly in the number of reads; before halting, a TM
  simulation's tape grows sublinearly in reads. Then the conversion point
  overtakes a fixed blank rate only after a halt. The data then reach the
  right engine, and if an `A` turns one of its parts into a `D` (as `A +
  E1 → D1` does at 2 of 3 classes), the `D` hits the wall. That's "halts ⇔
  the data outrun the blank supply", read by the depth-5 detector
  **[open, speculation]**. So the swapped layout offers no halting event a
  cheaper sweep could see.

## Log (appended as work proceeds)

- Read the four sibling notes and their tools (`wall/lib.py` `compose`,
  `wall/classify.py`, `cook/collide.py`, `left/r110.py`).
- **The shape of the layout [hand].** In the tape's rest frame (moving left
  at `-4/15`) tape characters are stationary, leaders and components
  arrive from the left at `14/15`, and anything that must reach the tape's
  right end has to be a tape-frame right-mover: `A` (`14/15`), `D`
  (`7/15`), `C` (`4/15`) or `F` (`7/45`), all crossing every character in
  between. So a leader necessarily meets the *leftmost* character first:
  the tape is read on the left and written on the right, a FIFO. What a
  read produces that must act on the components behind the leader has to
  move left, so the acceptor/rejector is a left-mover (Cook's is a
  right-mover), and the next leader is the natural place to absorb it.
- **Tool [ran]:** `swap/st.py` treats each glider as a world line: an
  instance is the reference glider (core after `ES`-phase ether at `x = 0`,
  `t = 0`) translated by `v = (vt, vx)`, mod its period. `Field` builds a
  row from instances (checking that adjacent ethers agree), `identify`
  reads every defect back as `(type, v)` (unknown periodic defects are
  registered on the fly), and `klass(g1, v1, g2, v2)` is `v2 - v1` mod the
  lattice of both periods, so two placements with the same class are the
  same collision. `catalog.py` enumerates every class of a pair and prints
  outputs and the displacement `Δv` of outputs that keep the input's name.
  A first version keyed phases by core string and alignment only and
  misread a `C2` phase as `C1` (same cells, different right ether), so keys
  now carry the width. `lib2.py` adds `E4..E8` (made as `E^n + B → E^{n+1}`).
  Results in `swap/out_A_E.txt`, `swap/out_A_misc.txt` (each run under a
  second).
- **What a single `A` does to `E`-speed gliders [ran].** Classes are mod the
  pair's lattice (6 for `A`/`Ebar`, 3 for `A`/`E^n`):

  | left-mover | outcomes over the classes |
  |---|---|
  | `Ebar` | crosses at 4 of 6; absorbed into `E2` at 2 |
  | `E1` | `D1` (2), `C3` (1) |
  | `E2` | `E1` (3 of 3) |
  | `E3` | `Ebar` with the `A` passing on (2); `E2` (1) |
  | `E4` | **`Ebar` (2)**; `E3` (1) |
  | `E5`..`E8` | `B` plus `Ebar`, `F`, `C1`, `C2` (2); `E^{n-1}` (1) |
  | `F` | `Ebar` (5 of 6); `Bbar C2` (1) |

  So an `A` only ever lowers the `E` family (`E^n → E^{n-1}`, `Ebar → E2 →
  E1 → D1/C3`), and `Ebar` is the only `E`-speed glider it can cross.
  `A^2..A^4` (staircase or compact) against `Ebar`/`E1..E3` never cross
  except compact `A^4` at 2 of 6 (Cook's), and mostly ossify into `C`s or
  `D1`. Crossing displacements of a single `A` through `Ebar`, in `B`-units
  of the `A`'s position mod 6 (the forced half unit from the `Ebar`'s width
  removed): classes 0, 1, 4, 5 shift the `A` by 2, 1, 4, 1 and the `Ebar`
  by 4, 2, 2, 4.
- **Prior art from the scout (main's message, 2026-12-28) [summary, not
  opened here].** Castronuovo–Dennunzio–Margara (arXiv:2610.34096) ask for a
  finite context whose 0/1 evolutions differ by one glider, and found none
  in 400 random contexts; Hajizadeh–Lawrence (arXiv:2612.35115) note that
  Cook's gun builds from Martínez's `D1 + C1 + Ebar` triple collision only at
  ether spacings `(1, 1)` and `(4, 5)`. Neither is about a layout with a
  moving tape, so neither changes the questions here; the second matters
  for §4 below only as a reminder that Cook's gun, an interior engine that
  sends `A`s right, can be built from a collision, so the left side has two
  kinds of engine (the front, guns), both emitting `A`-family streams.
- 2026-12-28, wrap-up: read search, append search and wall-hit probe (all
  above); stopped at main's request after the engine lane's `P3` result.
  Not done: 7-`A` leaders, rejectors, moving-mirror search, `Y/N` encoding.
