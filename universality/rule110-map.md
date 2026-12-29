# Rule 110 on finite rows: one dependency map for `Universal eventD`

Started 2026-12-29. Lane: architecture by reasoning. One map of what a
finite-row construction for `R110.Universal R110.eventD` needs, with what
supplies each part in Cook's layout and in the swapped one, and the status
of every closure; then routes the map shows nobody examined, and whether an
impossibility (full or partial) can be stated exactly. Background: the
thirteen sibling notes `rule110-{cook,left,wall,swap,passes,ends,engine,
detectors,eventd,halt,source,program,supply}.md`.

Scripts: [`scripts/rule110/map/`](scripts/rule110/map/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.
Where a mark cites a sibling note, the status is that note's.

## Where it stands (2026-12-29, being written)

(filled in as the map settles)

## Log (appended as work proceeds)

- Read all thirteen sibling notes, `R110.lean` (`Universal`, `Valid`),
  `R110D63.lean` (`eventD`) and `Utmost/Universality.lean`.
- **The interface has no computability field [hand].** `Universal E` asks
  for a function `encode` and a proof; nothing in the type makes `encode`
  computable. The project's convention (`#print axioms` showing only
  `propext`, `Quot.sound`) is what rules out the classical inhabitant
  `encode M q t := if HaltsFrom M q t then r₁ else r₀` (with `r₁` a row
  that fires `eventD` and `r₀` one proved never to). Worth keeping in mind
  when the witness lands; it changes nothing in the CA question.
- **The front's eaters are not gates for left-movers [ran]**
  (`map/e3inject.py`, `map/e3track.py`; under 10 s each). The question: can
  a signal sent left by a computation modulate the front's power stream at
  the converter that thins it, leaving the converter working? That would be
  a powered reflector, the piece every layout lacks. Test: state-3 front, a
  `C2` (it becomes `E3`), 6,000 steps to settle, then an `Ebar`, `E1`, `F`
  or `G` spliced into `E3`'s clean output stream (a `k = 1` train, 160 cells
  apart) 520–1,320 cells to the right, in all six classes against the train
  (`map/phased.py` makes the phase-shifted words; the left lane's chain tool
  only reaches two of the six), 12,000 more steps.
  - `Ebar`, crossing classes (3 of 6): it drifts at about `−0.237` (the free
    `−4/15` slowed by the crossings, exactly what the class arithmetic below
    predicts), reaches `E3` and kills it; the raw `A^5` stream then flows.
    24 of 24 such runs.
  - `Ebar`, absorbing classes, and `E1` in every class: the glider falls
    into the `C2` receiver loop (`E2 → E1 → D1 → C2 → C1 → F → Ebar`,
    watched step by step in `e3track.py`), which in this stream is the left
    lane's `E8`: it creeps toward `E3` at about `0.007` and destroys it
    later (the left lane's `E3 → E8` failure). `E3` is still periodic at
    `T = 18,000` only because the catch-up takes about 75,000 steps.
  - `F` kills `E3` in 20 of 24; `G` mostly vanishes en route (`G + 3A`
    has total width `10 + 18 ≡ 0`, a hole of three `A`s in the stream) or
    kills it.
  - State 4: an `Ebar` never reaches `E5`, since `E5`'s output is `A^2`
    pairs, which no `Ebar` crosses (swap lane); 24 of 24.
  So in the front's stream a left-mover reaches the converter only to kill
  it. Together with the gun results (nothing from the right reaches a live
  gun except as an escort), neither known engine can be modulated by
  anything the computation sends back. **[ran, these gliders and classes]**
- **Why `Ebar`s lock onto Cook's gun and onto nothing else known [hand,
  checked on both].** Put `η(t, x) = 4t + 15x` (the supply lane's
  functional; it vanishes on the `Ebar`'s period `(30, −8)`). For any
  source with period `P` emitting one `A` per period, a crossing `Ebar` at
  a fixed class moves from one collision to the next by `T = P + a(3, 2)`,
  and `η(T)` equals the sum of the crossing jumps `η(δ)` (free flight adds
  nothing). It sits still in the source's frame only if `T = P`, i.e. the
  jumps over one cycle add up to `η(P)`. Now `η(P) = 15 P_t (v_P + 4/15)`
  measures how far the source's speed is from the `E` speed, and the jumps
  are a few tens (`−62`, `78` on the gun's stream). Cook's gun has
  `η(77, −20) = 8`, so a two-collision cycle closes (`−62 + 78 = 16`);
  `E3` has `η(213, −18) = 582`, so no cycle closes, and the fixed-class
  `Ebar` runs at `T = P − 12 (3, 2) = (177, −42)`, speed `−0.237`, as
  measured above. **Escorts need an engine within about
  `η_max / (15 P_t)` of the `E` speed.** The program lane's "it works
  because the gun's speed is within 3% of `4/15`" is this inequality, and
  among known engines only the gun meets it.
