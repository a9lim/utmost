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

(in progress; see the log)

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
  sweeps) show each row of the table.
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
