# Rule 110 on finite rows: a tag system hard-wired into the swap layout

Started 2026-12-29. Lane: route (a) of [`rule110-map.md`](rule110-map.md)
§3, the swap layout ([`rule110-swap.md`](rule110-swap.md)) with uniform
leaders from the left, uniform blanks on the right, and the program in the
read reactions. In order: (1) the `F`-blank encoding check, (2) the tag
system the reactions implement, (3) a uniform `F` source and a
`B`-to-blank converter on a trailing gun.

Scripts: [`scripts/rule110/tag/`](scripts/rule110/tag/).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## Where it stands (2026-12-29)

*Superseded in part:* isolated two-body reads do see spacing and a read can leave no remnant ([`rule110-spacing.md`](rule110-spacing.md)); route (a)'s current state is row A1 of [`rule110-map.md`](rule110-map.md) §3.2.

**Route (a) fails at the write step in the clean model [dead], and its
read step has an obstruction of its own.** The map's `F`-blank question
has a crisp answer, and it is no.

- **Crossing a tape is a two-state transducer [ran, exact CA].** After
  any crossing an Ebar sits at a fixed offset from the A that crossed it
  (the imprint lemma), so a tape is its word of phase differences `d`, and
  an A carries one bit of state, `X` or `Y`. `X` A's cross `{21, 35}*`
  and `Y` A's cross `{21, 63}*`, each as the identity.
- **Only the `X` world is rigid [ran].** Classes 10 and 80 move a char
  +78 in the tape frame; 24 and 66 move it −62 and −146. So a `Y` tape
  holding both 21 and 63 closes up 5.6 cells per crossing (exact CA: it
  breaks after 24 crossings from 160-cell spacing), and the only
  two-symbol tape that lasts is `{21, 35}` under `X` A's.
- **Blanks write one rigid symbol [ran, model = exact CA].** What a later
  A sees is the new char's phase against the *writer*, not the blank.
  There `A + F` has three offsets, not four (`d` = 7, 21, 77), and an `X`
  datum keeps only the 21. `E4` gives an `X` world nothing. In the `Y`
  world `E4` does write two symbols, so the map's "mixed `E4` tapes can't
  be crossed" is wrong as stated, but those tapes drift apart and fail.
  No catalog blank (`F`, `E3`–`E8`, `G1`, `Bbar`) writes a fresh 35, the
  second `X` symbol. The data have to be single A's: compact `A^4`
  doesn't come out as itself, and staircases don't cross.
- **So the hard-wired tag system is unary.** With uniform leaders, every
  write is the same symbol; one symbol, or one marker at a time, gives
  affine dynamics.
- **And the read point can't delete a char [ran, catalog closure].**
  Every A-family hit on a tape char leaves a loop object
  (`Ebar → E2 → E1 → D1/C3 → C2 → C1 → F → Ebar`). Only A's and
  `B`-family or `G1` left-movers leave, so a FIFO read leaves a remnant
  behind every time, at best a transparent ghost. This holds for the
  swap layout as a whole, not just route (a).
- **What's left [open].** The `X` tape keeps its spacing exactly, and
  `F` writes record the data's timing in it. So information can sit in
  spacing, but only chemistry beyond isolated two-body collisions could
  read it: Ebar clusters whose crossing depends on their spacing, or reads
  that touch two chars at once. That is a search for new composite
  objects, with no evidence for or against yet.
- **Not done here.** Step 3 (a uniform `F` source, the `B`-to-blank
  converter) moved to the r110blank lane. Given the above, an `F` source
  would feed a unary tape. It still matters as an engine, but not for
  this route.

## Log (appended as work proceeds)

- **The imprint lemma [ran, catalog tables].** In all four crossing
  classes of `A + Ebar` (10, 24, 66, 80 mod 84) the outgoing pair is the
  same configuration up to translation: the Ebar ends at `φ = u' − 217`
  (`≡ u' + 35` mod 84), `u'` the A's position after crossing. Only the A's
  shift `eps(c)` (35, 21, 63, 21) depends on the class. `A + E3 → Ebar A`
  ends in the same relation (`r − eps ≡ 35`). So whatever an Ebar's phase
  was before an A crossed it, afterwards it is fixed by that A.
- **Crossing is a two-state transducer [ran, `tag/xducer.py`; exact CA,
  `tag/cross.py`].** Write a tape of Ebars as its phase differences
  `d_i = P_{i+1} − P_i` (mod 84; each `d ≡ 7` mod 14, six values). An A at
  class `c` crosses iff `c ∈ S = {10, 24, 66, 80}`; by the imprint lemma its
  class at the next Ebar is `s + d` with `s = c − eps(c)`, and it rewrites
  that `d` as `eps(s + d)`. After one Ebar `s` is `X = 59` (classes 10, 80)
  or `Y = 3` (classes 24, 66). Entry state for an A whose gap to the
  previous crosser is `g`: `s0 = 35 − g`. Table (`xducer.py`):

  | state \ d | 7 | 21 | 35 | 49 | 63 | 77 |
  |---|---|---|---|---|---|---|
  | `Y` = 3 | X, 35 | Y, 21 | dead | dead | Y, 63 | X, 21 |
  | 17 | Y, 21 | dead | dead | Y, 63 | X, 21 | X, 35 |
  | 31 | dead | dead | Y, 63 | X, 21 | X, 35 | Y, 21 |
  | 45 | dead | Y, 63 | X, 21 | X, 35 | Y, 21 | dead |
  | `X` = 59 | Y, 63 | X, 21 | X, 35 | Y, 21 | dead | dead |
  | 73 | X, 21 | X, 35 | Y, 21 | dead | dead | Y, 63 |

  Outputs are always in `{21, 35, 63}`. `X` passes `{21, 35}*` and `Y`
  passes `{21, 63}*`, each as the identity and keeping its state, so a
  tape once crossed is crossed again unchanged by every A of the same
  state, and a tape holding both a 35 and a 63 is crossed by nothing.
  Exact CA, 8 A's: `X` on `21,35,35,21,35,21,21` and `Y` on
  `21,63,63,21,63,21,21` both cross with the word preserved (Ebar spacing
  80 cells; at 40 the `Y` run breaks, see next item); `21,63,35,21` kills
  the first A at the third Ebar as predicted.
- **Only the `X` world is a translation [ran, catalog displacements].**
  Per crossing the Ebar moves in the tape frame by `η = 4t + 15x`:
  class 10 → +78, 80 → +78, 24 → −62, 66 → −146. So `X` tapes (classes 10
  and 80) translate rigidly, and their spacing is kept for ever. In a `Y`
  tape a 63 (class 66) that follows a 21 (class 24) closes on it by 84 per
  crossing, 5.6 cells; a char near the read point has been crossed about
  as many times as the tape is long, so a `Y` tape with both symbols
  collides after boundedly many crossings. That's the 40-cell failure
  above. The sustainable two-symbol tape is `{21, 35}` under `X` A's and
  nothing else (single A's, single-Ebar chars).
  Exact CA (`tag/drift.py`, `out_drift.txt`; Ebars 150 cells apart): the
  `X` word `21,35,21,35` keeps its spacing to within ±5 cells (the
  observation phase) over 24 crossings; the `Y` word `21,63,21,63` closes
  its two (21, 63) gaps from 161 to 48 and from 156 to 35 cells over 20
  crossings, opens the (63, 21) gap from 157 to 273, and breaks at 24.
- **What the blanks write, seen from the next A [ran, `tag/fifo.py`; the
  cascade model and the exact CA agree on every settled run].** What a
  later A meets is the new Ebar's phase against the *writer* (the char to
  its left was imprinted by the same datum), not against the blank. In
  that frame `A + F` puts the Ebar at only three offsets, and `A + E4` at
  two:

  | blank | class at blank | fresh `d` | next `X` datum | next `Y` datum |
  |---|---|---|---|---|
  | `F` | 10 | `Bbar C2` | junk | junk |
  | `F` | 24 | 7 | makes it 63, flips to `Y`; later `X` data die there | makes it 35, flips to `X`; later `Y` data die there |
  | `F` | 38, 52, 66 | 21 | 21 | 21 |
  | `F` | 80 | 77 | dies | makes it 21 |
  | `E4` | 10 | 63 | dies | 63 |
  | `E4` | 24 | 77 | dies | makes it 21 |
  | `E4` | 38 | `E3`; the next datum crosses it, leaving 7 (`X`) or 77 (`Y`) | as 7 above | as 77 above |

  The map's four `F` phases are the same Ebars measured from the blank;
  the four collapse to three from the writer, and the classes that differ
  (38, 52, 66) all give `d = 21`. With uniform data and blanks the class
  at the blank steps by `gB − g − d` per datum, so the datum's phase
  against the blank grid picks the symbol; runs with each class held
  fixed (`fifo.py F 80 228 21,35,21 4 cB0 81 exact`, and the `E4` and `Y`
  sweeps; `out_fifo.txt`) show each row of the table. The one
  disagreement is `F` class 80, where the model's `D1` debris meets the
  receding `F`s in the CA and the run ends clean but two chars short:
  not isolated, and not a write.
- **So single-A data write one sustainable symbol into `F` blanks [dead,
  from the two items above].** In the rigid `X` world a fresh char has to
  become 21 or 35; `F` gives 21 only (7 turns into an `X`-killing 63, 77
  kills the datum), and `E4` gives nothing. In the `Y` world `F` again
  gives 21 only (7 becomes a `Y`-killing 35), and `E4` gives two symbols,
  63 and 21 (exact CA: `fifo.py E4 24 284 21,63,21 5 10 11` writes 63s,
  `... 24 11` writes 21s), but a `Y` tape with both closes up as above.
  The map's `E4` argument (`S ∩ (S + 18) = ∅`) used the blank frame and
  assumed a crossing leaves the tape's phases alone; mixed `E4` tapes are
  in fact crossable in the `Y` world, and what kills them is drift.
- **Data are single A's [ran, `tag/packets.py`, `out_packets_A4.txt`;
  swap lane for the staircases].** Staircase `A^2`–`A^4` cross no Ebar.
  Compact `A^4` crosses in classes 12 and 40, but comes out as another
  A-family object (`A~w10`), and moves the char by −136 or −66, so it is
  neither a repeatable datum nor rigid. It never turns an `F` into a lone
  Ebar: it gives `D1` (3 classes), `F` plus three A's, `B C2`, or `E2`
  plus two A's.
- **No catalog blank writes a second rigid symbol [ran, `tag/blanks.py`,
  `out_blanks.txt`].** Over `F`, `E3`–`E8`, `G1` and `Bbar` in every
  class, the lone-Ebar writes in the writer's frame are `d ∈ {7, 21, 63,
  77}`; an `X` datum needs a fresh 35 (or 49, which it turns into 21) for
  a second symbol. `E5`'s `B + Ebar` writes become 63 or 77 for an `X`
  datum once the `B` has eaten the next one [hand: the next datum
  imprints the char to the left first]; `G1`'s two lone-Ebar classes
  give 21 plus a stray `C1`.
- **The read point can't delete a char [ran, `tag/closure.py`,
  `out_closure.txt`; hand].** The receiver loop `{Ebar, E1–E4, C1–C3, D1,
  D2, F}` is closed under isolated collisions with every A-family packet
  (`A`, `A2s`, `A3s`, `A4s`, `A4`; every class): each outcome leaves at
  least one loop object, and what escapes is passing A's and left-moving
  `B`, `Bbar` or (twice) `G1`. Every loop object is E-speed or slower, so
  in the tape frame a char's remnant stays put or drifts right into the
  next char; it never leaves. A FIFO read in the clean model therefore
  leaves a remnant per read. The best a remnant can do is end as a
  transparent Ebar, a ghost the later A's cross, and after a ghost every
  A is in `X` or `Y`, which can't tell 21 from 35 without dying
  downstream (table: no row has an `X` survivor beside a death on
  `{21, 35}`).
- **What the reactions implement, then [hand, from the items above].**
  Uniform leaders mean the set of crosser states is fixed by chemistry,
  so the tape lives in one world. In `X` every write is 21; in `Y` every
  `F` write is 21 and `E4`'s two symbols drift. So the queue is unary,
  and a hard-wired tag system over one symbol, `1 → 1^k`, has trivial
  dynamics. A single marker doesn't rescue it: a 35 needs a `Y` crosser
  and then kills every later `Y` one, so a uniform leader either never
  makes it or breaks on it; and even a queue holding at most one marker
  under fixed productions iterates an affine map on the count behind the
  marker.
- **What the tape does carry: spacing [hand, open].** `X` crossings
  translate every char by +78, so the spacing between chars is kept for
  ever, and an `F` write puts the char where its `F` stood at the hit
  (`F`s recede from the tape at 7/45 in its frame). So the tape records
  the data's timing exactly. The isolated-collision model can't read it.
  Chars close enough to interact (Ebar clusters whose crossing table
  depends on their spacing), or reads that see two chars at once, are
  the one way left for this route, and that is new chemistry, not a
  check.
