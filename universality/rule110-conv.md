# Rule 110: converters of the front's stream into a pluggable single-`A` stream

Started 2026-12-29. Lane: a periodic converter that eats the left front's
`A^5` stream ([`rule110-left.md`](rule110-left.md) §1) and emits single `A`s
whose gap-class word a parked `C2` plugs, for the halt half of a lit-wall
layout ([`rule110-plug.md`](rule110-plug.md), [`rule110-eventd.md`](rule110-eventd.md));
or a reason the obvious constructions can't make one. Background:
[`rule110-source.md`](rule110-source.md) (the class `phi`, the pair table,
the converter zoo, `satconv.py`), [`rule110-supply.md`](rule110-supply.md)
(the clean-collision closure, `cascade.py`).

Scripts: [`scripts/rule110/conv/`](scripts/rule110/conv/) (`convlib.py`
builds the front's row with junk and identifies defects with the swap lane's
`st.py`; `period.py` finds a converter's exact period; `frame.py` draws it in
its own frame). Marks: **[ran]**, **[hand]**, **[read]**, **[open]**,
**[dead]**.

## Where it stands (2026-12-29)

No converter found. What the lane leaves is a map of which constructions
can reach a pluggable stream at all, and searches that close the obvious
ones.

- **Stage arithmetic [hand, `slots.py`].** A stage fed by a front-made
  stream with `n1` objects per period, eating `q` of its periods and
  emitting `r` copies of a word `w`, needs `8 q n1 = r (10 |w| + 14 K(w))
  (mod 84)`. For every known thinned stream the cheapest pluggable target
  is reached by a *modulator* (every `A` passes, displaced), not a divider:
  `E3`'s `(1)` to `(4, 4)` at period 2 (alternate `A`s displaced by
  `phi = 42`), `T3`'s `(4, 4, 3)` to `005` at period 3, `P4`'s `(1, 3)` to
  `(01)^2`, `0035` or `0251` at period 4, the `(5)` emitter's to `045` at
  period 3. Dividers emitting one `A` per period stay odd (the plug notes'
  parity); the first pluggable divider from `E3` eats 9 and emits 2.
- **The clean model has no modulator for these streams [hand + ran].**
  The `A`-crossable catalog gliders are `Ebar` (4 classes) and `G1` (1);
  on odd-class uniform trains (`E3`'s `k = 1`, the `(3)`s) every crossing
  orbit is a fixed point (no reclass), on the `(5)` emitter's `k = 5` the
  only 2-cycle gives `(1, 3)`, and the shift `E3 -> (4, 4)` needs (42)
  occurs only on `k = 0` input. Every single-object clean stage on every
  front-made word (`cascade.py`) lands in `{(1), (5), (3), (1, 3)}`.
- **Kinematics closes it a second way [ran].** Crossed `Ebar`s move at
  `-0.20` to `-0.44` in every odd-class train (`ebarspeed.py`), while every
  known thinner recedes at `-0.07` to `-0.14`; a stage between a thinner
  and a parked plug must move between the thinner's speed and 0. So a
  crossed glider downstream of a thinner always catches it.
- **What thinner plus glider makes [ran].** `E3` plus one more glider at
  every phase and distance to 170 cells (`pair.py`, 2,002 runs) gives `E3`,
  `E3 + E8`, the `(5)` emitter and `T3`, nothing else; `T3` plus a glider
  (869 runs) and `T3`'s 1,350 three-flip junk mutants give the same set;
  two-blob junk (3,000 seeds, both states) the same; `E5` plus a glider
  (state 4, 1,950 runs) only `E5`. `T3` itself is `E3`'s core with a plug
  loop cut short by a crossing and its `Ebar` fed back into the core.
- **SAT at small widths [ran].** No converter within 22 cells at `n = 2`
  (`005`), any speed; none within 20 cells at `n = 5` (`0015` family) or
  `n = 6` (`44`, minimal period) at lab speeds `-0.30` to 0; no period-2
  modulator of `E3`'s stream within 20 cells at any admissible speed
  (within 24 at three speeds). `E3` itself fits in 16. State 4's eaters
  don't fit in 30, so these widths say nothing about state 4.

**Open.**

- Wide bound states: everything multi-emitting found so far (`T3` at 94
  cells, `P4`) is wider than any SAT window that finishes on the Mac. The
  jobe-sized runs that would push the widths, in order of value:
  - `E3`-stream modulators (`fsat.py 3 28 20000000 W 2:142:160 --minper
    --train=0,160`), 19 instances, about 5–10 minutes each at `W = 28`.
  - `n = 2` at `W = 30` (`census.py 30 20000000 W 2:11:31:1` in
    `source/`), 21 instances, about 5–10 minutes each by the growth seen
    from `W = 22` to 26; the source lane's `W = 50` census is the next
    step after it.
  - `n = 6 --minper` at `W = 28` near `E3`'s speed (`fsat.py 3 28 ... 6:70:86
    --minper`): unknown at 2 million conflicts, so a budget of 20–50
    million.
- A plug other than the parked `C2`. `T3`'s stream fails the pair table at
  one turn alignment in three, because the `C2` loop resets every 7 `A`s and
  so steps through the word's three alignments. A plug whose cycle absorbs
  a multiple of 21 `A`s, with no reset in between, would meet `T3`'s word
  at one alignment only. Not looked at here.
- **`E5` plus one glider, every phase [ran]** (`pair.py 4 C2
  D2,D1,Ebar,C2,G1,F,E2 0 12 40000`, 1,950 runs, 6 CPU-minutes;
  `out_pair4_C2.tsv`). `E5` 1,361, dead 549, the rest transients that die
  by step 80,000 (the `D2` ones at phase 3 emit single `A`s behind an
  `A^4` for a while, then the stream flows). No converter of `E5`'s pairs
  into single `A`s.
