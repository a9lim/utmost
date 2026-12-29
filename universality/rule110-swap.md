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
