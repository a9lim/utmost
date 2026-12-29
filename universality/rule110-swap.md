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
