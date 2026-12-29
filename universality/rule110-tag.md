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
