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

## Where it stands (2026-12-29)

- **The map (§1) closes on the machine side and opens only at supply.**
  The detectors and `R110F` are in Lean, and the halt half works in
  isolation (eventd lane). Every open entry is a supply entry. They come
  down to two objects: an `E`-family source fed by nothing from the left
  (Cook's table, or the swap layout's blanks), and an `A`-family source the
  program can shape (the swap's table, or, more cheaply, Cook's ossifier
  divider and shaper).
- **Why it closes there (§2).** Three facts are behind it. Valves [ran, catalog]: nothing
  right-moving crosses a `C`, and `A`s cross no `E`-speed glider but `Ebar`.
  The crossing principle [hand, catalog]: whatever a structure fed by
  `A`s from the left sends back gets past those `A`s only as `Ebar`s. Two
  power regimes [ran]: with a lit front the `A^5` stream kills guns (12 of
  12 in each lit state), and with a null front the only engines are guns,
  which erase whatever lies to their right.
- **New negatives [ran].**
  - The front's converters aren't gates: a left-mover reaching `E3` kills
    it (24 of 24 in crossing classes).
  - No single catalog glider (1,074,336 runs) and no far-apart pair
    (652,992 runs) is a powered reflector on any periodic `A` word of up to
    4 increments (pairs: up to 2), in the clean model.
  - `Ebar`s lock only onto an engine within `η_max / (15 P_t)` of `E`
    speed, and of the known engines only Cook's gun is that close.
  - Uniform `E4` blanks write two symbols, and the mixed tape *is* crossed
    in the CA, but its characters close up and break, so `E4` fails
    anyway. *Corrected by the tag lane* ([`rule110-tag.md`](rule110-tag.md)): the argument
    below measured from the blank and assumed crossings keep phases.
- **The four routes (§3).**
  - (a) A uniform-input model, a hard-wired tag system in the swap fed by
    uniform leaders and uniform blanks, is dead in the clean model:
    measured from the writer, `F` writes give only one lasting symbol, so
    the tag system is unary, and no read from the left deletes a
    character. *Corrected by the tag lane* ([`rule110-tag.md`](rule110-tag.md)).
  - (b) Regeneration is a powered reflector, and that is closed as above.
  - (c) The front gives a choice of three outputs. Its gadgets are
    receding finite-state transducers: dividers (`8^k`; 4,096-to-1 seen)
    and timers.
  - (d) Escorts carry zero bits per period. "32" counts basins, not
    states, and the payload leaves only at the gun's death, at a time the
    seed fixes.
- **Impossibility (§4).** There is no full one. The partials above are
  stated exactly. There is also a conditional decidability theorem for
  clean, gun-free rows with a null front. Its hypothesis, that such rows
  have finitely many collisions, is open, and it is the cheapest
  impossibility-shaped piece left.

## 1. The map

What a finite row needs for `R110.Universal R110.eventD`, by component.
"Cook" is Cook's 2004 layout, where a stationary `C2` tape is read on its
right by table material arriving from the right and written on its left by
ossifiers from the left. "Swap" is the swap lane's layout, where an `Ebar`
tape moves at `−4/15`, is read on its left by `A`-family leaders and is
written on its right by data `A`s meeting blanks. The status column says
what closes each entry and whether that closure is a proof, a search bound
or nothing yet.

| # | component | Cook | swap | finite-row supplier, and status |
|---|---|---|---|---|
| 1 | TM sweep exact on rows | — | — | `R110F` **[lean]** |
| 2 | halt detector | — | — | `eventD`: `R110D63` (6,3), `R110D122` (12,2) **[lean]**; `R110D36` (3,6) **[ran]** |
| 3 | encoding computable | — | — | not in `Universal`'s type; ruled in by the axiom convention **[hand]** |
| 4 | right cap | wall `W` | `W` | settles to `W`, absorbs `A`s, `D → F` (that is `eventD`), holds parked `C`s **[ran, wall]**; a check per row, not a lemma |
| 5 | left cap | front | front | six eventual states, three outputs (none; `A^4+A` in arrangement 3 or 4) **[ran + certificates, left]** |
| 6 | tape | stationary `C2`s | `Ebar` FIFO at `−4/15` | the initial tape is part of the row, so free. Cook **[read]**; swap reactions exist **[ran, swap]** |
| 7 | read | table leader at the tape's right end | `A`-family leader at the left end | Cook **[read]**; swap: single-`A` reads exist, an acceptor needs `7k` `A`s **[ran + hand, swap]**, none found **[open]** |
| 8 | accept / reject | Cook's chemistry | none known | Cook **[read]**; swap **[open]**. Rejected `A`s can't cross the waiting blanks without writing junk (`A + E4 → Ebar`), so a rejector has to kill its component at the read point **[hand]** |
| 9 | table (program) | left-moving, periodic, from the right | `A`-family, periodic, from the left | Cook: the region right of the tape gets nothing from the left (§2.1), so it needs an autonomous programmable `E`-family source. None: 7.2M seeds at `W` **[ran, wall]**; the gun's frame freezes at period 2 **[ran, program]**, closed in the clean model **[hand + ran, supply]**. Swap: the left engines can't be modulated by the computation **[ran, here]**; uniform single-`A` trains reach no period above 2 in the clean model **[ran, supply]**; converters from `A^5` at `n = 2, 6, …` unresolved (`n = 2`, `a ≤ 10` excluded by SAT) **[open, source]** |
| 10 | append / ossify | ossifiers (4 × `A^4`) from the left | uniform blanks (`E4`/`F`) from the right | Cook: the front gives `A^4 + A` at the wrong density with a contaminant; the dividers recede out of speed order, and there's no shaper **[open, left]**. Swap: append reactions exist **[ran, swap]**; `E4` blanks write one crossable symbol **[ran + hand, here]**; blanks can't be powered from the left (§2.2) and have no source **[open]** |
| 11 | exhaust | `Ebar` invisibles going left for ever | rejects (row 8) | Cook, lit regime: invisibles overtake the converter chain and kill it **[ran, here]**; null regime: harmless, and in a gun's stream they lock as escorts **[ran, program]** |
| 12 | power | the periodic background | the periodic background | lit front or guns, not both unshielded **[ran, here]** |
| 13 | wall quiet until the halt | right of the tape dark if the table source is dark rightward | lit by data, rejects, a trailing gun | window lemma: a `D` gets through only if `A`s stay out of its path for `3.5ℓ` steps **[hand, eventd]** |
| 14 | wall fires after the halt | Cook's halt is an `F` going *left*; no channel to `W` | "data outrun the blanks" **[open, speculation, swap]** | dark wall: parked `C1` plus 5–6 `A`s; lit by single `A`s of a pluggable class: `C2·D`, 1,440 of 1,440 **[ran, eventd]**. Cook: valve-opening (§3) **[open, speculation]** |

Rows 1–8 and 13–14 are either closed or reaction chemistry that can be
searched in seconds. Rows 9–12 are the supply, and every open entry in
them is an engine.

## 2. Three facts the map turns on

**2.1 Valves [ran, two-glider catalog (wall lane §3); hand].** `A` and `D`
each have exactly one collision with a `C`, and neither comes out the
other side (an `A` ratchets the `C` down a step, a `D` destroys it), so
nothing that moves right crosses a stationary `C`. `A`s cross no `E`-speed
glider except `Ebar`, in 12 of 18 placements: `E4`, `E3` and `F` are
converted (`A + E4 → Ebar/E3`, `A + E3 → Ebar A`, `A + F → Ebar`), and `E1`,
`E2`, `E5`–`E8`, `G`, `B` absorb or annihilate. So a `C` tape cuts the row
in two, and so does a layer of waiting blanks. Whatever lies to the right
of a valve runs on its own: it gets nothing from the left, so its supply
has to be autonomous. In Cook's layout that region holds the table source.
In the swap it holds the blank source.

**2.2 The crossing principle [hand, same catalog].** A structure fed by
`A`s from the left that emits left-movers has to send them out through the
`A`s still coming in, on a line, where every emission meets every later
`A`. Of the catalog's left-movers, only an `Ebar` in a crossing orbit gets
far, and `E3`, `E4` and `F` turn into `Ebar`s on the first `A` they meet.
So any left-fed reflector sends back `Ebar` trains and nothing else. The
consequences:
- In the swap, blanks can't be left-fed, since the power `A`s would write
  junk characters on the way in.
- In Cook's layout, a table regenerated from read-point `A`s would have to
  be all `Ebar`s.
- The one source on the right this principle allows is fed from the
  right: a `B → blank` converter riding ahead of a trailing gun.

**2.3 Two power regimes [ran].**
- *Lit front* (states 3 and 4): the power is the `A^5` stream and what
  receding converters make of it. A gun in it dies (12 of 12 in each lit
  state), and so does a gun behind a single eater. Left-movers that reach
  a converter kill it.
- *Null front* (states 0, 2 and 5): nothing comes from the left. Guns are
  the only perpetual engines. In the clean model a live gun turns
  everything to its right into escorts (supply), and it walks at `−20/77`
  into everything to its left.

**Put together [hand]:** every layout examined needs, to the right of a
valve, a perpetual `E`-family source fed by nothing from the left: a
programmable one for Cook, a uniform one for the swap. The one autonomous
engine known is Cook's gun. In the clean model it erases what lies to its
right and freezes what it carries at period 2.

## 3. The four routes the brief asked about

**(a) A model whose only infinite input is uniform.**
- *In Cook's chemistry* a uniform table is cyclic tag with one appendant,
  which is trivial [hand].
- *In the swap*, a tag system with its productions hard-wired into the
  read chemistry is the natural candidate:
  - uniform leaders come from the left (`E3`'s single-`A` train already is
    one);
  - each character passes a character-dependent subset of the leader's
    `A`s, and those `A`s cross the rest of the tape and write the
    production into uniform blanks.
  - A crossing is a uniform translation of every character to its right,
    so the tape's relative spacing survives it.
  - With `E4` blanks the write has two symbols, but no mixed tape can be
    crossed (log, `S ∩ (S + 18) = ∅`) [ran + hand], so `E4` doesn't work.
    *Corrected* ([`rule110-tag.md`](rule110-tag.md)): the mixed tape is
    crossed, but in the Y world its characters close up and break.
  - With `F` blanks there are four phases whose differences keep crossing
    classes, so `F` isn't ruled out [ran, catalog; open]. *Dead*
    ([`rule110-tag.md`](rule110-tag.md)): the next `A` sees the new
    character against its writer, not the blank, which leaves three
    phases, of which only one survives in the one world whose tapes last.
- *Status:* alive on paper. It would trade the swap's programmable left
  table for read chemistry, leaving one engine, an autonomous uniform `F`
  source on the right, instead of two. Nothing supplies `F`s: `W`'s `D → F`
  is `eventD` itself, and `A + C1 → F` is one-shot [hand].

**(b) Program consumed once and regenerated by the simulated machine.**
- Whatever regenerates the table has to turn the computation's own
  products back into input.
- Cook: products made at the read point that go right would have to come
  back as table material through the incoming `A`s, so as `Ebar`s only
  (§2.2), from a reflector fed by `A`s.
- Swap: the table comes from the left, where only the front's converters
  live, and they can't be modulated [ran].
- So (b) is a powered reflector, and none exists among single catalog
  gliders or far-apart pairs on periodic words in the clean model [ran].
- If the regenerated material depends on the data, it is route (a) again.
  *Status:* closed in the clean model. The gap is bound states.

**(c) The left front's six states and the left lane's gadgets as more
than power.**
- After the transient, the front is one of three periodic emitters with
  no input [ran + certificates].
- Its gadgets are finite-state transducers of a periodic input that
  recede at 0.085–0.139. They work as dividers (receiver loops in tandem,
  `8^k` to 1; 4,096 to 1 seen here) and as one-shot timers (`E8` catches
  `E3` at a time set by the distance). Their output is eventually
  periodic, and nothing the computation sends reaches them without killing
  them [ran].
- Two uses that aren't power:
  - a null front is a perfect exhaust sink, since left-movers run off
    into clean ether for ever;
  - in the lit regime the converter chain is exposed to Cook's exhaust
    (map row 11), which is a new gap for Cook's layout.

**(d) Does the gun's period-2 limit cap information per period, or do the
"32 escort choices" give something usable?**
- The 32 are 32 of 38 (glider, class) starts that end in the same escort
  cycle: basins, not states (supply lane).
- What a settled payload holds is a set of escorts at discrete lock
  distances, set by the seed. Each escort is transparent on the escorted
  stream, so the output is the same stream up to translation: zero bits
  per period [hand, from supply + program].
- The content leaves only when the gun dies, as one burst, at a time set
  by what the seed parks to the gun's left: bounded and one-shot.
- The period-2 cap belongs to the gun's frame. In the front's frame,
  finite clean structures reach periods of `8^k`. They are still finite
  state, so the cap is the wrong thing to fight: what's missing is input,
  not period.

**Also examined.**
- *Recursive tag* (one tag system's output feeding another) [dead, hand]:
  moving data goes left and table material comes from the right, so a
  system can only feed systems to its left, and the regress never closes.
- *Halt by opening the valve, for Cook's layout* [open, speculation]:
  - while the machine runs the tape blocks everything moving right;
  - at the halt, ossifiers that miss moving data ratchet the tape away
    (`A`: `C2 → C1 → F`, two `A`s per `C2`) and the left's power floods
    right;
  - with the table source dark rightward and a `C1` parked at `W`, that
    flood is the dark-wall channel (5–6 `A`s fire `eventD`);
  - it needs the flood to get through the table source, and destroying
    the source on the way is fine;
  - it runs only in the lit regime, which row 11 makes hard.

## 4. Impossibility: what can be stated

**Full: no.**
- The clean glider calculus is a signal machine with collision rules, and
  such machines reach universality from finite configurations through
  bouncing reflectors (Durand-Lose, as cited in the program lane).
- Rule 110 has unbounded glider families (`E^n`, `G^n`) and at least one
  bound state outside the clean model (the gun).
- Nothing here rules out another bound state.
- Delvenne's claim of non-universality comes with no proof, and nothing
  here gives one.

**Partial statements, exact:**
1. Nothing right-moving crosses a `C`, and `A`s cross only `Ebar`s among
   `E`-speed gliders **[ran, the two-glider catalog]**. So the region to
   the right of a valve runs on its own **[hand]**.
2. In the clean model, no single catalog glider, in any class, fed by a
   periodic `A` word of up to 4 increments mod 252, sheds left-movers for
   ever. Nor does any far-apart pair on words of up to 2 increments
   **[ran, exhaustive over the model]**.
3. In the clean model, right of a live gun the stream is pristine or
   escorted, and payloads have period 2 **[hand + ran, supply]**.
4. Left-movers that reach `E3` kill it. `Ebar`s can't reach `E5`
   **[ran, these classes]**.
5. Guns in the raw stream of a lit front die **[ran, 24 placements]**.
6. ~~A tape mixing the two symbols that `E4` blanks write can't be crossed
   by single `A`s~~: it is crossed, but closes up and breaks
   ([`rule110-tag.md`](rule110-tag.md)).

**A conditional theorem [hand], and its exact gap.** The *clean
finite-interaction lemma* says that finitely many catalog gliders on
ether, with a null front and no gun, collide only finitely often (with
isolated two-body collisions and `W` as a reflector for `D`). If it holds,
`eventD` is decidable on such rows: simulate the clean model until no pair
approaches and no right-mover is left, which can be checked, and then read
off whether a `D` met `W`. Universality would then need something outside
the clean model (a bound state, or collisions that aren't isolated) or a
lit front.
- *Status:* open. The wall lane's mirror searches and the parity argument
  (a cavity leaks an even number of `E`s) are evidence for it, not a
  proof. It isn't obvious either way, because collisions make gliders
  (`C2 + E3 → Bbar F C2 A4` restores its `C2`).
- *How to prove it:* a potential, or a finite reflection graph over the
  catalog showing every left-to-right reversal consumes a stationary
  object.
- *How to refute it:* a finite clean ping-pong. Either would be worth
  having.

**What a full impossibility would still need:**
- control of bound states beyond the clean model, i.e. "no gun but
  Cook's", which is what the 7.2M-seed and SAT searches bound and don't
  prove;
- the lit regime's converter zoo (`E3`, `E5`, `T3`, `P4`, `(5)`, …);
- the unbounded `E^n` and `G^n` families.

## 5. Cheapest next pieces

- The clean finite-interaction lemma (§4). It is a reasoning job over the
  catalog, possibly with one finite search, and it is the only route here
  to an impossibility-shaped theorem.
- `F`-blank bookkeeping for route (a): whether the four phases together
  with the `7/45` drift admit a crossable two-symbol code. This is class
  arithmetic plus a seconds-long run with the swap lane's `ossify.py`
  pointed at `F`s.
- A `B → blank` converter ahead of a trailing gun (§2.2), the one right
  engine the crossing principle allows. It is the wall lane's open object;
  a cascade of the gun's `B` side, mirroring `cascade.py`, would close it
  in the clean model either way.
- Pair reflectors on words of 3 or 4 increments (`map/emitters2.py 3`,
  about 10–20 minutes, so for jobe or with a9's OK).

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
  periodic `A` word of 1 or 2 increments: 86,754 and 566,238 consistent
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
