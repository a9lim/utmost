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
- **Cook's gun dies in the front's lit stream [ran]** (`map/gunfront.py`,
  a few seconds a run). The gun's word cut between `ES` windows and dropped
  400–1,470 cells into the ether ahead of the front: in states 3 and 4 no
  `(77, −20)`-periodic window is left within 1,500 cells of where the gun
  should be by `t = 8,000`, 12 of 12 placements each; in state 5 the gun
  runs, 12 of 12. A `C2` in front of it doesn't shelter it: the gun
  (`−0.260`) outruns the eater it makes (`−0.085`) and meets the raw
  stream. (Its `B`s can't hold the stream off: one `B` per 77 steps, five
  needed per `A^5` object, which arrive at the gun about every 58 steps.)
- **So the known power comes in two regimes [hand, from the run above and
  the sibling notes]**, which mix only behind a shield that eats the whole
  stream for ever and that the gun never reaches (the swap layout's tape
  and blanks are meant to be one; a single receding eater isn't).
  1. *Lit front (states 3, 4).* The power is the front's `A^5` stream and
     what its converters make of it (`E3`, `E5`, `E8`, `F4`, `T3`, `P4`, the
     `(5)` emitter), all `A`-family, all moving right. Guns die. Every slow
     object becomes an eater (left lane), and left-movers that reach a
     converter kill it (above).
  2. *Null front (states 0, 2, 5).* Nothing comes from the left. The only
     perpetual engines are guns, and a live gun erases everything to its
     right into escorts (supply lane's clean model; 2,268 of 2,268 and 800
     junk seeds by simulation) and walks at `−20/77` into everything to its
     left. So no lab-stationary structure coexists with a live gun except
     the wall, and a computation in this regime runs on finitely many
     gliders with no engine but guns. Whether finitely many gliders in ether can
     interact forever is open, and every search for a restored mirror
     (wall lane) says no so far.
- **No single catalog glider is a powered reflector, in the clean model
  [ran, exhaustive over the model]** (`map/emitters.py`, built on the supply
  lane's `cascade.py`; 21 s). The object every layout below ends up needing
  is a *restored catalyst fed by `A`s from the left that sheds left-movers
  for ever* (it would be Cook's table regenerator, the swap layout's blank
  maker, Durand-Lose's bouncing reflector and a halt relay at once). In the
  cascade model a shed left-mover that escapes is an object that crosses
  every later `A`, so such a catalyst shows as an object list that grows
  without bound. Over every single-object start (12 glider types, every
  class; 38 starts) on every ether-consistent periodic `A` word of 1, 2, 3
  or 4 increments mod 252 (18, 153, 1,938, 26,163 words; 1,074,336 runs):
  837,211 end in a cycle (the object persists or is eaten, `A`s leave to
  the right), 182,044 leave nothing, 55,081 are pure absorbers, and **no
  run grows**. (Counts by `n`: 411/114/159, 3,821/978/1,015,
  54,457/12,438/6,749, 778,522/168,514/47,158.) So the reflector, if it
  exists, is a bound state, an object outside the catalog, or fed by
  something other than single `A`s (the front's `A^5`, `E5`'s `A^2` pairs).
- **Pairs of catalog gliders aren't powered reflectors either, in the clean
  model [ran]** (`map/emitters2.py`; 4 s and 57 s). Every ordered pair of
  single-object starts, the second at every offset mod 14 (the cascade
  rejects the ether-inconsistent ones as `bad: no class`), on every
  periodic `A` word of 1 or 2 increments: 87,754 and 572,238 consistent
  runs. None grows. 19 and 508 outlast 3,000 `A`s; rerun to 300,000, every
  one of them is a 4-object cycle of exactly 4,096 `A`s that lets one `A`
  through: four receiver loops in tandem, each an 8-to-1 divider (single
  objects on the word `(60)` already show `8 → 1` and `64 → 1`), which is
  the supply lane's `E8` and two-loop tandem one level further. Pairs on 3
  or 4 increments would take 10–20 minutes on the Mac and weren't run.
- **`F` blanks write the datum's class into the character [ran, catalog
  tables].** The supply lane's `cascade.table` gives, for `A + F`, an
  `Ebar` at `φ`-offsets `−234, −234, −248, −262, −304` from the `F` in
  classes 24, 38, 52, 66, 80 (class 10 gives `Bbar C2`). So relative to a
  uniform `F` blank the new character sits at one of four phases set by the
  datum, unlike `E4` blanks, where both converting classes land the `Ebar`
  at the same place (swap lane). For `E4`'s third class (it makes `E3`),
  the next `A` turns the `E3` into an `Ebar` at one offset in both of its
  converting classes (`A + E3 → Ebar A`, classes 10 and 24, both `−234`
  from the `E3`).
- **`E4` blanks give two characters, and no tape mixing them is crossable
  [ran, catalog tables + hand].** With `lib2`'s `E4`: `A + E4` gives an
  `Ebar` at `−248` from the blank in classes 10 and 24 and an `E3` at
  `−248` in class 38; the `E3` route then puts its `Ebar` at
  `−248 − 234 ≡ 22 (mod 42)` against the direct `4`, a phase difference of
  18 (one `A`'s `φ`, since the `E3` is finished by the next `A`, which goes
  on). But an `A` crosses an `Ebar` only in classes `S = {10, 24, 66, 80}`
  mod 84, and `S ∩ (S + 18) = S ∩ (S + 60) = ∅`. An `A` crossing a
  uniform-blank tape steps its class by a fixed amount (`g − eps(c)`) per
  character plus the phase difference where the symbol changes, so from
  any class only one of "same symbol next" and "other symbol next" keeps it
  in `S`: the tape a given `A` can cross is fixed by the `A`'s starting
  class. Mixed `E4` tapes are therefore read once and never crossed, which
  is what the swap needs data to do. `F` phases differ by 14, 56, 70
  (`S + 14`, `S + 56`, `S + 70` each meet `S` in two or three classes), so
  `F` blanks escape this argument; they also move at `−1/9` against the
  tape's `−4/15`, so their slots drift in the tape's frame and the class
  bookkeeping changes **[open]**.
