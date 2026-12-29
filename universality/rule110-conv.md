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

(in progress)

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
