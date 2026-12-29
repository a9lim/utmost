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

## Log (appended as work proceeds)

- Read `rule110-source.md`, `rule110-plug.md`, `rule110-left.md`,
  `rule110-supply.md` §1–5, the source lane's `srclib.py`, `satconv.py`,
  `census.py`, `conv.py`, `search.py`, `replay.py`, the supply lane's
  `cascade.py`, the plug lane's `plib.py`.
- **`T3` exactly [ran]** (`period.py 3 515 20 60000 30 60 200`, 1 s). The
  source lane's seed-515 converter has period `(1582, -172)` = `23 (32, -32)
  + 282 (3, 2)`, so `n = 23`, `a = 282`, velocity `-0.1087`, and spans 94
  cells: an eater core and a `C2`-like stationary part (in its frame) about
  90 cells to its right (`frame.py`). It reaches that state only after
  about 30,000 steps; before that it leaves stationary `C1`s in the lab
  that the output dissolves.
- **`E5`'s output is not single `A`s [ran].** Its two objects per period
  are width-12 `A`-family defects (`A~w12`, an `A^2`), 96 and 170 cells
  apart. If something split each into two single `A`s in place, the result
  would sit in the `n = 5`, `m = 4` slot (`K = 0`), the one with `0015`,
  `0051`, `0105`, `0345`; but the split would have to open each pair to a
  class-0 or class-5 gap (24 to 30 cells), and nothing known splits an
  `A^2` [hand].
- **Which slots each stage can reach, by the class relation [hand +
  `slots.py`].** A periodic stage fed by a stream `S` (period `P_S`, phi-sum
  `Phi(S) = phi(-P_S)`) has its own period `P` in `S`'s lattice, so if it
  eats `q` periods of `S` and emits `r` copies of a word `w` per period,
  `q Phi(S) = r (10 |w| + 14 K(w)) (mod 84)`. Every front-made stream has
  `Phi = 8 n1`. With the output capped at the input's `A` count (single-`A`
  sources) the least `q` per source is (`out_slots.txt`):
  - `E3`'s `(1)` (`n1 = 3`): `(4)` twice at `q = 2` (`n = 6`), then
    `045` at `q = 3`, `0451` and `(05)^2` at `q = 4`, six length-5 words at
    `q = 5`.
  - the `(5)` emitter (`n1 = 10`): `045` at `q = 3`; `(01)^2`, `0035`,
    `0251` at `q = 4`.
  - `P4`'s `(1, 3)` (`n1 = 20`): `(01)^2`, `0035`, `0251` at `q = 2`.
  - `T3`'s `(4, 4, 3)` (`n1 = 23`): `005` at `q = 1`.
  - In every case the cheapest stage passes every `A` (ratio 1): it is a
    *modulator*, displacing the `A`s by a word `delta_i` with
    `phi(delta_{i+1}) - phi(delta_i) = 14 (k'_i - k_i)`. A stage that eats
    some `A`s needs a larger `q` (the first divider from `E3` with a
    pluggable output eats 9 and emits two `A`s in class 4).
  - Concretely: `E3 -> (4, 4)` needs every other `A` displaced by `phi = 42`
    (a 14-cell ether shift is one such vector); `T3 -> 005` needs the three
    `A`s of a period displaced by phi steps `(28, 28, 28)`, `(28, 14, 42)`
    or `(14, 28, 42)`, depending on the rotation.
  - The divider half of the brief's "thin, then reclass" is the parity rule
    already in the plug notes: a stage emitting one `A` per period from any
    front-made stream emits an odd class. So the reclass stage has to be a
    modulator or a multi-emitter.
- **Clean stages on every front-made word [ran]** (supply lane's
  `cascade.py`, all 38 single-object starts, closure followed): from `E3`'s
  `(1)` (`228` mod 252), the `(5)` emitter's `(5)` (`88`), `T3`'s word in
  both orders (`102, 186, 116` and its reverse), and `P4`'s `(1, 3)` in all
  three mod-252 forms that its `n = 20` allows, the closure is `{(1), (5),
  (3), (1, 3)/(3, 1)}`, every stage a divider by 8, 15 or 120, or
  transparent. No start on `T3`'s word is transparent: every one eats 14 of
  15 or 119 of 120. Nothing pluggable.
- **Why no clean modulator exists for these streams [hand, from the
  catalog].** The only catalog gliders an `A` crosses are `Ebar` (classes
  10, 24, 66, 80 mod 84, the `A` displaced by phi 35, 21, 63, 21) and `G1`
  (one class, 80 mod 126). An `Ebar` meeting `A`s with increment `g` (mod
  84) moves its class by `c -> rel(c) - g` (`rel` = -182, -196, -154, -196).
  Its 2-cycles are `10 <-> 24` at `g = 46` (class `k = 2`, displacement
  difference 14), `10 <-> 66` at `g = 4` (`k = 5`, difference 28) and
  `24/80 <-> 66` at `g = 74` (`k = 0`, difference 42); at `k = 1` and
  `k = 3` every crossing orbit is a fixed point, so every `A` is displaced
  alike. So `E3`'s `(1)` can't be reclassed by crossings at all, the `(5)`
  emitter's only modulation is the `(1, 3)` the closure finds, and the
  difference 42 that `E3 -> (4, 4)` needs occurs only on `k = 0` input.
- **Crossed objects outrun every known thinner [ran]** (`ebarspeed.py`: an
  `Ebar` right of the first `A` of an exact uniform train, 30 phases, 40
  `A`s). Where an `Ebar` is crossed it moves at `-0.20` to `-0.44`
  (`k = 1`: `-0.21` at spacing 76, `-0.24` at 160, `-0.25` at 300; `k = 3`:
  `-0.25` to `-0.44`; `k = 5`: `-0.27` to `-0.31`); the other phases
  become `E8`-like dividers (`-0.09` to `-0.10` at `k = 1`). A `G1` either
  becomes such an `Ebar` or a divider. The thinners recede far slower:
  `E3` `-0.085`, `T3` `-0.109`, `E5` `-0.139`, `E8` `-0.091`, `F4`
  `-0.069`. So a crossed modulator downstream of any of them catches it
  within a few thousand steps; a persistent stage between a thinner and a
  parked plug has to move at a speed between the thinner's and 0, which
  no catalog glider that `A`s cross can do.
- **`T3`'s neighbourhood is rigid [ran]** (`mutate.py 3 515 20 60000 3`:
  all 1,350 junk strings within three bit flips of seed 515's, 60,000
  steps, 8 CPU-minutes; `out_mutate_515.tsv`). `E3` 1,211, the `(5)`
  emitter 74, `T3` itself 19, `E3` followed by `E8` (`n = 24`, `k = 1`) 9;
  the rest are dead converters, the stream flowing freely into old output.
  No other word at `n = 23`.
- **Two-blob junk [ran]** (`zoo.py`, two random blobs of 6–30 cells 0–80
  cells apart, 40,000 steps, 1,500 seeds per state, about 10 CPU-minutes;
  `out_zoo3_2blob.tsv`, `out_zoo4_2blob.tsv`). State 3: `E3` 751, `E3 + E8`
  34, `(5)` 32, `T3` 14, dead 646. State 4: `E5` 1,125, `(5)` 13, dead 332.
  The same zoo as the source lane's single blobs, nothing in a new slot.
- **How `T3` works [ran]** (objects in its own frame every 40 steps over
  one period, a script in the scratchpad; the frame picture from
  `frame.py 3 515 20 60000 1582 -172 -60 300 8 200`). An `E3`-like core
  eats the stream and emits an `A` about every 200 steps; a `C2` parked
  about 96 cells to its right (in the frame) takes them: `C2 -> C1 -> F ->
  Ebar` on three `A`s, the fourth crosses the `Ebar` and leaves (one output
  `A`), and the `Ebar` runs back into the core, which answers with two `A`s
  38 cells apart (the class-3 gap) and a new `C2` that drifts out to 96
  again. So `T3` is a core, a plug loop cut short by a crossing, and the
  loop's `Ebar` fed back; its word is fixed by those collision classes.
- **`E3` plus one glider, every phase [ran]** (`pair.py 3 C2
  Ebar,C2,C1,C3,G1,F,E2,D2 0 12 40000`: the second glider at every
  time-phase, 0 to 12 ether periods after the first, 2,002 runs, 6
  CPU-minutes; `out_pair3_C2.tsv`). `E3` 543, `E3 + E8` 112, the `(5)`
  emitter 70, `T3` 35, dead 1,210. So `T3` and the `(5)` emitter are what
  `E3` and a second glider make; nothing else periodic.
- **`T3` plus one glider [ran]** (`pair.py 3 seed:515:20 Ebar,C2,G1 0 40
  80000 6 4`, 869 runs, 9 CPU-minutes; `out_pair3_T3.tsv`). `T3` survives
  in 366, falls back to `E3` in 235, to the `(5)` emitter in 29, to
  `E3 + E8` in 7; dead 230. No new word.
- **SAT at small widths [ran]** (`source/census.py` and `conv/fsat.py`,
  the source lane's encoding; `fsat.py` adds the front's state and
  `--minper`, which excludes an output invariant under `P/q` for a prime
  `q | gcd(n, a)`). Calibration: `E3` is a model at `W = 16` (0.4 s) and not
  at `W = 12`; `E3` doubled is the model at `n = 6`, `a = 78`, `W = 20`,
  and `--minper` makes that instance UNSAT (6 s).
  - `n = 2` (`005`), `W = 22`, every `a` from 11 to 31: UNSAT (2 to 32 s
    each, 4 CPU-minutes; `out_census_n2_W22.txt`); `a = 32` (stationary)
    is the zero wall again. With the source lane's `a <= 10` at `W = 50`:
    no `n = 2` converter within 22 cells at any speed.
  - `n = 6` (`44`), `W = 20`, `--minper`, `a` from 47 to 96 (lab speeds
    `-0.30` to 0): UNSAT, 50 of 50 (5 CPU-minutes;
    `out_fsat3_n6_W20_minper.txt`).
  - `n = 5` (`0015`, `0051`, `0105`, `0345`), `W = 20`, `a` from 39 to 79:
    UNSAT, 41 of 41; `a = 80` is the zero wall (4 CPU-minutes;
    `out_fsat3_n5_W20.txt`).
  - State 4 is out of reach at these widths: `E5` (`n = 5`, `a = 57`) is
    UNSAT at `W = 20` and unknown at `W = 30` after 2 million conflicts
    (264 s), so state 4's eaters are wider than 30 cells in this encoding.
  - Cost grows fast with `W`: `n = 2` at `W = 26` takes 1–2 minutes an
    instance (56 s at `a = 16`, 124 s at `a = 26`).
  - `n = 6`, `W = 28`, `--minper`, `a = 77, 78, 79` (an `E3` with a
    period-2 rider at about `E3`'s speed): unknown after 2 million conflicts
    (about 300 s each; `out_fsat3_n6_W28_minper_E3speed.txt`).
- **Modulators in `E3`'s stream by SAT [ran]** (`fsat.py --train=0,160`:
  the same encoding with an exact uniform `k = 1` train, spacing 160, as
  the input; `n` counts input `A`s per period). Calibration: at `n = 1`,
  `W = 20` the solver finds the crossed `Ebar` at `a = 59` (velocity
  `-42/177 = -0.237`, the simulated `-0.24`) and nothing at `a` = 55–62
  otherwise. A stage that takes two of `E3`'s `A`s per period can emit, by
  the class relation, only `(1, 1)` (unchanged), `(4, 4)`, `(0, 2)` or
  `(3, 5)`, so `n = 2` with `--minper` is a direct search for the
  `E3 -> (4, 4)` modulator.
  - `W = 20`, `a` from 142 (riding with `E3`) to 160 (stationary): UNSAT,
    19 of 19 (2 CPU-minutes; `out_tsat_E3stream_q2_W20.txt`).
  - `W = 24`, `a = 142, 151, 160`: UNSAT (54–87 s each;
    `out_tsat_E3stream_q2_W24.txt`).
  - So nothing within 24 cells, at any speed a stage behind `E3` can
    have, alternates `E3`'s `A`s. The other sources' cheapest modulators
    (period 3 or 4 in `A`s at spacings of 400–1,800 cells) have periods of
    thousands of steps, out of reach of this encoding on the Mac.
- **`E5` plus one glider, every phase [ran]** (`pair.py 4 C2
  D2,D1,Ebar,C2,G1,F,E2 0 12 40000`, 1,950 runs, 6 CPU-minutes;
  `out_pair4_C2.tsv`). `E5` 1,361, dead 549, the rest transients that die
  by step 80,000 (the `D2` ones at phase 3 emit single `A`s behind an
  `A^4` for a while, then the stream flows). No converter of `E5`'s pairs
  into single `A`s.
