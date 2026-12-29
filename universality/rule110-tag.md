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
