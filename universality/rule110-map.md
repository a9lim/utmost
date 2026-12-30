# Rule 110 on finite rows: the map for `Universal eventD`

What a finite-row construction for `R110.Universal R110.eventD` needs, every
route tried toward it, what closed each and how firmly, and the reason the
closures share. `Universal eventD` on `R110F` at `(4, 3)` would move
`(12, 2)` and beat `(6, 3)` and `(3, 6)`, since `eventD` detectors are proved
in Lean at all three. This note is kept current: corrections go in place,
and each lane's own note keeps the detail and the history. The lanes:
`rule110-{cook,left,wall,swap,passes,ends,engine,detectors,eventd,halt,
source,program,supply,literature,plug,dress,cavity,tag,blank,conv,spacing,
grow,finite,debruijn,rom}.md`.

Scripts: [`scripts/rule110/map/`](scripts/rule110/map/) and
[`scripts/rule110/synth/`](scripts/rule110/synth/).

Marks:
- **[lean]**: proved in Lean.
- **[ran]**: exact Rule 110 simulation, or the *clean model* where it says
  so. The clean model is isolated two-body collisions with catalogued
  outcomes (the supply lane's model), and its predictions match the CA cell
  for cell wherever checked.
- **[hand]**: an argument on paper from ran facts.
- **[read]**: from the literature.
- **[dead]**: a route closed.
- **[open]**: not settled.

Where a mark cites a lane, the status is that lane's.

## Where it stands (2026-12-29)

- **The machine side is done.**
  - `R110F` runs Rule 110 exactly on finite rows **[lean]**.
  - `eventD` detectors exist at `(6, 3)`, `(12, 2)` and `(3, 6)`
    **[lean]**.
  - `(4, 4)` has no detector with `R110F`'s pass (a 21.2G-node search)
    **[ran, detectors]**.
  - The halt half works in isolation **[ran, eventd, plug]**.
- **Every layout breaks at supply, and for one reason (§3.1).**
  - A layout needs one of two things. One is material reaching the tape
    from its right: Cook's table, the swap's blanks, or route (a)'s uniform
    blanks. The other is a read that emits more than it eats.
  - A source right of a tape that is fed from the left can send back only
    `Ebar`s (the crossing principle), and the powered reflector that would
    do that isn't in the clean model.
  - A source there that isn't fed from the left has to be a gun. The one
    gun known walks left at `20/77` into whatever it feeds, and a tape in
    its wake locks as escorts.
  - No read found emits more than it eats.
- **Underneath that: little gets back into a source, and what does is
  spent on arrival.**
  - The far-field lemma (§2.5, **[hand]**): a signal sent into an
    engine's stream from afar arrives in one of finitely many states
    (a collision class and a phase residue), whatever the distance. So
    whether anything can steer an engine from afar is a finite check.
  - That check is done for:
    - `E3`, complete over its 29 `Ebar` arrival states **[ran]**: 27 kill
      it, and 2 switch it to the `(5)` emitter, which runs on (§2.5).
    - the `(5)` emitter, sampled: crossing `Ebar`s switch it back to `E3`.
      So the lit front's converter is a two-state register that far
      `Ebar`s write, both ways **[ran]**.
    - the gun: the dress lane's census.
    - `E5`: no `Ebar` reaches it.
    - `T3`: sampled; the signal is absorbed downstream.
    - `F4`: see §2.5.
    - `P4` is not an engine: it is a one-time burst of the transient.
  - So Q3 fails as stated (§4.1). The switch is the first steering of a
    source from afar, by the one signal a left-fed reflector can send back
    (§2.2).
  - The register is usable once per reflector and then settles (switch
    lane, `rule110-finite.md` "The switch").
    - A `G1` is the one catalog object that `E3`'s stream turns into a
      writing `Ebar`. Its placement mod 12 along `A` picks the residue.
      One `G1` in a finite row (front, `C2`, `G1`, nothing else) switches
      `E3` to `(5)` **[ran]**.
    - The `C1` that `G1`'s conversion leaves creeps back in as an eater and
      switches `(5)` back to `E3`, so each `G1` is a pulse whose length grows
      with its distance.
    - Every object in either stream reaches the converter, vanishes or
      leaves right **[ran, sampled]**, and arrivals use it up. So a row
      writes the register finitely often, which is the weaker Q3 that keeps
      Q standing (§4.1).
    - A loop that never ends would need an element that sends left-movers
      more than once and recedes no faster than the converter. No such
      element turned up.
- **The obstruction as a conjecture (§4).**
  - *Conjecture Q*: every finite row becomes quiescent, a feed-forward
    chain of periodic engines with only their own streams between them.
  - Q implies that `eventD` is decidable on `R110F` rows, so
    `Universal eventD` fails through `R110F` (§4.2, sketch with its gaps).
  - Q splits into four pieces: free gliders settle, objects in streams
    settle, engines have no port, and engines stay bounded.
  - The first piece is proved for clean-T1 rows **[ran, exact
    certificate]**. The other three hold over the clean model **[ran]** and
    in every sample beyond it. All four are open in general.
- **New in this lane [ran].**
  - Far-field `Ebar`s kill `E3` in 27 of its 29 arrival states (at once in
    crossing classes, otherwise through `E8` creep) and switch it to the
    `(5)` emitter in the other 2; far `Ebar`s switch `(5)` back to `E3`
    (Q1-past-T2 lane, §2.5).
  - There is no breeder among 3,000 junk-made converters.
  - The compound model's type-level loops (59 from seeds up to length 3;
    an earlier count of 45, all through one core collision, missed pure
    cycles). Followed under exact phases at every placement, all but one
    die within a turn. The survivor, a `C3` cavity, is real in Rule 110,
    is born from three free gliders, and lives `6 + v_3(z)` bounces, `z`
    its width over 2,916 cells: it settles at every placement but bounds
    no event count by `n` (`rule110-finite.md`, "Q1 beyond T1").
  - Q1 holds with an exact certificate for T2, T1 plus the compounds
    `A_w12n21` and `A_w4n12` (about `147 n²` events).
  - The rom lane's two by-products are one-shot: each use moves one of
    its chars.
- **The strongest remaining route (§5)** is a slow or stationary gun
  emitting left-movers.
  - It is the one object that would reopen Cook's layout, the only layout
    whose read and write chemistry is known to compute.
  - It is also the least searched object on the docket. Stationary guns are
    ruled out only for `A`/`B`-family streams at `P ≤ 36`, and slow guns
    haven't been searched at all.
  - Finding one is a de Bruijn job sized for jobe, not reasoning.
  - The reasoning-sized pieces are the `E3`/`(5)` switch, which is the
    first port found and is worked by the signal reflectors send back, and
    the impossibility side, Q1 past T2: the `C3` cavity settles and a
    marked potential handles it, leaving 15 `Bbar_w10n19` rules that no
    certificate tried bounds (order 2, adjacency terms, matrix
    interpretations, the messenger eliminated). What blocks is an `F`
    walling `A`s off from a `C2`, which needs an order-3 term or a sweep.
- **How sure.**
  - Firm that no construction exists from the known objects (the front and
    its converters, Cook's gun, the catalog gliders and clean collisions).
    Nearly every step there is **[ran]** over the clean model, or a census.
  - On Q for Rule 110 as a whole, no better than an even bet. The searches
    that bound new objects stop at widths 27–31 and periods 36–41, and
    `T3` (94 cells, found by random junk) shows that engines arising
    naturally can be wider than any window searched.

## 1. The map

What a finite row needs for `R110.Universal R110.eventD`, component by
component.
- *Cook* is Cook's 2004 layout. A stationary `C2` tape is read on its right
  by table material arriving from the right, and written on its left by
  ossifiers (four `A^4`s each) arriving from the left.
- *Swap* is the swap lane's layout. An `Ebar` tape moves at `−4/15`, is read
  on its left by `A`-family leaders, and is written on its right by data
  `A`s meeting blanks.

| # | component | Cook | swap | finite-row supplier, and status |
|---|---|---|---|---|
| 1 | TM sweep exact on rows | — | — | `R110F` **[lean]** |
| 2 | halt detector | — | — | `eventD`: `R110D63` (6,3), `R110D122` (12,2), `R110D36` (3,6) **[lean]**; none at (4,4) with `R110F`'s pass **[ran, detectors]** |
| 3 | encoding computable | — | — | not in `Universal`'s type. The classical inhabitant `encode M q t := if HaltsFrom M q t then r₁ else r₀` is ruled out only by the project's axiom convention (`#print axioms` showing `propext`, `Quot.sound`) **[hand]** |
| 4 | right cap | wall `W` | `W` | settles to `W`, absorbs `A`s, turns `D` into `F` (that is `eventD`), holds parked `C`s **[ran, wall]**; a check per row, not a lemma |
| 5 | left cap | front | front | six eventual states. Null: 0, 2, 5. Lit: 3, 4, each emitting an `A^5` object per 32 front steps, in two arrangements **[ran + certificates, left]** |
| 6 | tape | stationary `C2`s | `Ebar` FIFO at `−4/15` | the initial tape is part of the row, so it comes free. Where it can *sit* is the problem (§3.1) |
| 7 | read | table leader at the tape's right end | `A`-family leader at the left end | Cook **[read]**. Swap: a sustained clean read point exists, single `A` leaders at `g ≡ 18 (mod 84)` reading pairs by separation mod 10 through a `D1` remnant **[ran, spacing]**, but it emits 0 or 2 data per pair, never more **[ran, grow]** |
| 8 | accept / reject | Cook's chemistry | the spacing reader's two outcomes | Cook **[read]**. Swap: the reader's 0-reads are rejects that leave nothing **[ran, spacing]** |
| 9 | table (program) | left-moving, periodic, from the right | `A`-family, periodic, from the left | Cook: the region right of the tape gets nothing from the left (§2.1), so it needs an unfed `E`-family source. None (§3.1, §3.2 rows S1, S7) **[ran + hand]**. Swap: the front's converters are unsteerable finite-state transducers (§2.5), and clean stages reach no new word (§3.2 row S2) **[ran]** |
| 10 | append / ossify | ossifiers from the left | blanks from the right | Cook: the front gives `A^4 + A` at the wrong density with a contaminant; the dividers recede out of speed order; there's no shaper **[open, left]**. Swap: `F` blanks write one rigid symbol **[ran, tag]**, and no autonomous blank source exists ahead of a gun **[ran + hand, blank]** |
| 11 | exhaust | `Ebar` invisibles going left for ever | rejects | Cook, lit regime: invisibles overtake the converter chain and kill it **[ran, map]**. Null regime: harmless, and in a gun's stream they lock as escorts **[ran, program]** |
| 12 | power | the periodic background | the periodic background | a lit front or guns, not both unshielded (§2.3) **[ran]** |
| 13 | wall quiet until the halt | right of the tape dark if the table source is dark rightward | lit by data, rejects, a trailing gun | window lemma: a `D` gets through only if `A`s stay out of its path for `3.5ℓ` steps **[hand, eventd]** |
| 14 | wall fires after the halt | Cook's halt is an `F` going *left*; no channel to `W` | data outrun the blanks **[open]** | dark wall: a parked `C1` plus 5–6 `A`s. Lit wall: `C2·D` into a pluggable stream (1,440 of 1,440), or one `D` into a plugged `k = 4` stream at a count `≡ 5 (mod 7)` (20 of 20) **[ran, eventd, plug]**. Every lit channel needs a pluggable stream, and none is known (§3.2 row S3) |

Rows 1–8 and 13–14 are closed, or are chemistry that can be searched in
seconds. Rows 9–12 are the supply. Every open entry is an engine, or a read
that grows.

## 2. Facts the map turns on

**2.1 Valves [ran, two-glider catalog; hand].**
- `A` and `D` each have exactly one collision with a `C`, and neither comes
  out the other side: an `A` ratchets the `C` down a step and a `D`
  destroys it. So nothing that moves right crosses a stationary `C`.
- `A`s cross no `E`-speed glider except `Ebar`, in 4 of its classes
  (`{10, 24, 66, 80} mod 84`), and among all catalog gliders only `Ebar`
  and `G1` (1 class in 9). The published collision atlas agrees **[read,
  literature]**.
- So a `C` tape cuts the row in two, and whatever lies to its right runs on
  its own.

**2.2 The crossing principle [hand, same catalog].**
- A structure fed by `A`s from the left that emits left-movers has to send
  them out through the `A`s still coming in, where every emission meets
  every later `A`.
- `E3`, `E4` and `F` turn into `Ebar`s at the first `A`. `B`-family objects
  lose one `B` per `A` (`Bbar → B~w10 → B~w2 → B → nothing`). `C` and `D`
  are eaten.
- So a left-fed reflector sends back `Ebar`s and nothing else, apart from a
  `B`-family packet that dies by its fourth `A`.

**2.3 Two power regimes [ran].**
- *Lit front* (states 3 and 4).
  - The power is the `A^5` stream and what the receding converters make of
    it: `E3`, `E5`, `E8`, `F4`, `T3` and the `(5)` emitter, all
    `A`-family and all moving right. (`P4`, once listed here, is a one-time
    burst of the transient: its run of `A`s stops growing.)
  - A gun in the raw stream dies (12 of 12 in each lit state), and so does a
    gun behind a single eater.
  - Every slow object becomes an eater **[ran, left]**.
- *Null front* (states 0, 2 and 5).
  - Nothing comes from the left, and the front is a perfect sink for
    left-movers.
  - Guns are the only perpetual engines.
- The regimes mix only behind a shield that eats the whole stream for ever
  and that the gun never reaches. A single receding eater isn't one.

**2.4 The gun: rigid, shielded, decoupled [ran + hand, dress].**
- *Rigid.* Every object that reaches the core kills the gun or does one of
  two things, and the gun is then exactly where an undisturbed one would be:
  - a `B` from behind deletes the `A` being formed;
  - an `A` from ahead deletes a `B` being formed.
  About 42,000 hits were run, and both non-fatal kinds are invisible cell
  for cell on the far side.
- *Shielded.* From afar, only `A`s arrive ahead (the `B` stream converts
  everything else), and only `B`-family objects or a `G1` arrive behind.
  `Ebar`s behind lock as escorts.
- *Decoupled.* A live gun's `A` stream is a function of the material behind
  it alone. So a "modulated gun" is exactly a payload whose period in the
  gun's frame is 3 or more, fed the pristine stream.
- Two guns facing each other make a counter, not a delay line. The cavity
  holds one integer, the pairing offset, set by transients and then frozen,
  and nothing in it reaches either gun except to kill it **[ran, cavity]**.

**2.5 The far-field lemma [hand; checks ran].**
- *Setting.* An engine `S` emits, after its transient, a periodic stream of
  `A`-family objects. A left-mover `g` is sent into that stream far from
  `S`. Each meeting of `g` with a stream object is a collision, and its
  class is set by `g`'s world-line offset against that object. Three things
  can happen:
  1. `g` is destroyed or turned into right-movers, and never reaches `S`.
  2. `g` locks into an eater, a bounded object fed by the stream. That is
     a new engine downstream. It can reach `S` only by creeping, as a
     periodic object locked to the stream, so it arrives at one of
     finitely many relative phases.
  3. `g` crosses and goes on. Only `Ebar` and `G1` can (§2.1). Its state
     (class, position in the stream's word) then evolves by a map on a set
     of at most `84 × |word|` elements. After a transient of at most that
     many crossings it is on a cycle, and it reaches `S`'s near field in a
     state from that cycle, whatever its starting distance.
- *Consequence.* What can arrive at `S` from afar is a finite, computable
  list of states, and whether anything can steer `S` without killing it is
  one near-field run per state.
- *Correction (Q1-past-T2 lane) [hand; ran].* A state is a collision class
  and a phase residue, not the class alone. Number the stream's objects;
  a free `X` left of object `j = qm + r`, translated by `q` periods, has
  key `(r, psi, mu)`, `psi = 2dt - 3dx mod (2p - 3d)` its class against
  object `r` and `mu = (-d dt + p dx)/(2p - 3d)` where on that `A`'s world
  line they meet. Equal keys mean equal futures up to a period. A
  fixed-point crossing lowers `mu` by a constant `c`, so the arrival state
  is `(r, psi, mu mod c)`: 12 residues per crossing class at `E3`, 84 at
  `(5)`, 102 at `F4`. `scripts/rule110/q3/arrive.py` enumerates them and
  runs each (`rule110-finite.md`, "Q1 past T2").
- *The checks.*
  - `E3`, complete over arrival states **[ran]** (`arrive.py`, 276
    insertions). 29 states: 24 crossing (`psi = 10, 80`, 12 residues
    each; `psi = 24` crosses into 80) and 5 absorbing (`psi = 38, 52, 66`
    build `E8`, which recurs with `mu` lowered by 5 per period). 22
    crossing states kill `E3` and the front's raw stream flows; the 5 `E8`
    states kill it by 260,000 steps. **In the other 2 (`psi = 80`, `mu ≡
    17/21`, `38/21 mod 12`) the `Ebar` switches `E3` to the `(5)`
    emitter**: both reps, stable at 30,000–120,000 steps, the new converter
    about 1,860 cells behind `E3`'s place. The earlier "24 of 24 kill" was
    by class, and its samples missed these residues. `G1`: no crossing
    orbit in any of its 7 classes; it dies or converts at its first `A`
    (144 insertions).
  - The gun: §2.4 **[ran, census]**.
  - `E5`: its `A^2` pairs cross no `Ebar`, so none arrives (24 of 24)
    **[ran]**.
  - `T3`: 36 of 36 `Ebar`s are absorbed into receiver-loop objects 1,200–
    2,600 cells downstream, and those recede at about `0.06`, slower than
    `T3`'s `0.109`, so they never reach it **[ran, sampled; hand]**.
  - The `(5)` emitter: 66 arrival states from one gap; one insertion from
    each of 30 (20 crossing, 10 others), and at 60,000 steps all 30 have
    switched it to `E3` **[ran, sampled]**. (Earlier: 11 of 24 fall back
    to `E3`, 13 absorbed downstream, read at shorter times.)
  - `F4` (behind `E5` in state 4): 111 arrival states (102 crossing).
    All 111 kill it, `E5`'s pairs then flowing through its place, and
    none rebuilds it (each followed to 200,000–300,000 steps) **[ran,
    complete over arrival states]**. In 10 the debris builds a second
    stage behind `E5`: a converter turning its pairs into the `(5)` word,
    with an `E2` dividing that by 8. It moves left at about `0.158`,
    faster than `E5`'s `0.139`, so it runs into `E5` near 155,000 steps
    and kills it; the raw stream flows past and a new `E5` forms by
    180,000, about 4,800 cells right of the old one's place
    (`rule110-finite.md`, "Q, evening").
  - `P4` is not an engine (§2.3) **[ran]**.
- *So* the lit front's converter is a two-state register that far `Ebar`s
  write: `E3 -> (5)` in 2 of 29 states, `(5) -> E3` in every state
  sampled. `F4`'s far field reaches the engine behind it, but only as an
  arrival there, which the front repairs. Engines do
  have ports, and the one signal that works them, `Ebar`, is the one a
  left-fed reflector sends back (§2.2).
- *Using the port (switch lane) [ran; hand].*
  - Neither switch lets the raw stream downstream. A junction is a few
    `A`-family objects.
  - An object that the stream turns into an `Ebar` gives its product a
    residue set by its own placement: moving it by `m A` (mod its period)
    moves the residue by `m`.
  - In `E3`'s stream, `C1`–`C3`, `D1`, `D2`, `E`, `F` and `Bbar` all come
    out in the absorbing classes 52 and 66, since each goes through `A + C1
    -> F`, `A + F -> Ebar` at `C1`'s single class. `G1 + A -> Ebar + C1`
    with the `Ebar` in class 80 is the one writer, at 2 placements in 12.
    The `C1` becomes the divide-by-8 eater. It creeps in at `0.0067` a step
    in `E3`'s stream and `0.027` in `(5)`'s, so a `G1` write is a pulse
    that ends when the eater arrives.
  - From a finite initial row, one `G1` 1,740 cells out gives `(5)` from
    about 12,000 to 65,000 steps, then `E3` again.
  - In `(5)`'s stream too, every catalog object's product reaches `(5)` or
    annihilates (63 runs, 4 followed to 250,000).
  - The eaters both streams make have cavity ratio `lam < 1` (`91/96`,
    `13/16`), so loops through them close. A stationary reflector would
    have `7/4` and `11/6`.

**2.6 Contraction: every stage found gives back at most what it takes
[ran].**
- *Readers.* The spacing reader at `g ≡ 18` takes two chars per pair and
  emits 0, 1 or 2 data. 288 good routes over `n = 0..560` at both opening
  classes give no more than two **[ran, grow]**. The `Q`-automaton lock
  behind that is observed, not derived.
- *`B`-fed tapes.* `A^m + B^n` cancels unit for unit in every class tried,
  so every datum a `B`-read emits is spent on a later `B`. Every 2-char
  tape closes up by at least 14 `L`-units a pass **[ran + hand, rom]**.
- *Dividers.* Receiver loops in tandem divide by `8^k` (4,096 seen) and keep
  an odd class odd. A divide-by-`q` needs `q = 7j + 1` and sends `k` to
  `5j + (j + 1)k` **[ran + hand, supply, plug]**.
- *Escorts.* Transparent: zero bits per period **[hand, supply]**.

**2.7 Classes and kinematics [hand].**
- *Class of a pair of `A`s.* `φ = 2 dt − 3 dx (mod 84)`. Ether forces
  `φ ≡ 10 (mod 14)`, so a uniform train has one of six classes `k`.
- *Plugging.* A parked `C2` plugs `k = 0, 4` and the closed walks of the
  pair table `Γ`. Every uniform stream the front makes has `m + K` even,
  where `m` is the number of `A`s per period and `K` the sum of their gap
  classes, so one `A` per period is never pluggable **[ran + hand, source,
  plug]**.
- *Lock inequality.* Put `η = 4t + 15x`. An `Ebar` crossing a source's
  stream stays still in the source's frame only if its crossing jumps over
  one cycle sum to `η(P) = 15 P_t (v_P + 4/15)`. The jumps are a few tens
  (`−62`, `+78`), so escorts need an engine within about `η_max / (15 P_t)`
  of `E` speed.
  - Cook's gun has `η = 8` and locks (`−62 + 78 = 16` over two periods).
  - `E3` has `η = 582`, and a crossing `Ebar` runs at `−0.237`, as measured
    **[ran, map]**.
- *Speeds.*
  - Converters recede at `0.085` (`E3`), `0.101` (`(5)`), `0.109` (`T3`)
    and `0.139` (`E5`).
  - Crossed `Ebar`s move at `−0.20` to `−0.44` in odd-class trains
    **[ran, conv]**. Free `Ebar`s move at `−0.267`, `F` at `−0.111` and
    the gun at `−0.260`.
  - In the gun's frame an `F` drifts toward it at `+0.149`, and the `E`, `G`
    and `B` families move away at `−0.007`, `−0.074` and `−0.240`
    **[hand, blank]**.

**2.8 Finiteness among free gliders [ran, exact certificate, finite].**
- *T1.* Take a row with a null front, ether holding objects from the 33
  types of T1 (`A B Bbar Bhat C1–C3 D1 D2 E1–E16 Ebar F G1 G2 G4 G6 G7 H`)
  and `W`. If every event stays an isolated catalogued collision with
  products in T1, a two-body potential, checked in exact arithmetic, drops
  by 1 at each event. So such a row has at most about `65 n²` events.
- *T2.* The same for T1 plus the compounds `A_w12n21` and `A_w4n12` (35
  types, 1,000 rules), at most about `147 n²` events **[ran, exact
  certificate]** (`rule110-finite.md`, "Q1 beyond T1").
- *Beyond T1.* 45% of classes give compound products. With compounds or
  `G5` there is no additive potential of order 2 or 3. In the dilute model
  no potential of any order exists, since `Ebar + B` cascades
  exponentially.
- *Type-level loops.* The string rewriting system has loops in the dilute
  and compound models. The shortest dilute loop isn't realised in Rule 110
  at any phase **[dead, finite]**. In the compound model, 45 of the 59
  loops from seeds of length up to 3 fire the same core collision (§6).
  Realised in the CA, that core deposits at most three `C`s and goes quiet
  **[ran, this lane]**, and under exact phases no placement runs any of
  the 45 **[ran, exact]**. One loop survives phases, the `C3` cavity: real,
  finite at every placement, with `6 + v_3(z)` bounces at width about
  `2,916 |z|`, so in the compound model the event count of three gliders
  is unbounded, and no abstraction with finitely many letters per glider
  terminates there **[ran + hand, Q1 lane]**.

## 3. Routes

### 3.1 Geometry: where a tape can sit

A tape read more than finitely often has to sit in some source's output.
Sources:
- the lit front, at the left end, emitting `A`-family rightward;
- its converters, moving left at 0.085–0.139 and emitting `A`-family
  rightward;
- Cook's gun, moving left at 0.260, with `A`s to its right and `B`s to its
  left;
- `W`, passive, at the right end.

No stationary gun emits an `A`- or `B`-family stream at `P ≤ 36`
**[ran, debruijn]**. Each place a tape could sit fails at a named fact:

- **An `Ebar` tape in a front-made stream** runs into its converter.
  Crossed `Ebar`s move left faster than every converter recedes (§2.7), so
  the tape reaches the converter in finite time. At `E3` it kills it
  (§2.5), and the raw `A^5` stream then destroys `Ebar`s at every phase.
  No `Ebar` crosses `E5`'s `A^2` pairs, and in `T3`'s and the `(5)`
  emitter's streams every `Ebar` in the runs above was absorbed or killed
  the converter. **[ran + hand]**
- **An `Ebar` tape in a gun's wake** locks as escorts and becomes part of
  the gun's payload. That payload has period at most 2 and is a stateless
  filter in the clean model **[ran, program, supply]**.
- **An `Ebar` tape ahead of a gun** kills it (150 of 150) **[ran,
  supply]**.
- **A `C` tape** is a valve (§2.1).
  - *Its left side.* A single-`A` stream eats it (`A + C2 → C1`,
    `A + C1 → F`) unless the stream is pluggable, and no front-made
    stream with one `A` per period is (§2.7).
  - *Its right side.* Nothing arrives from the left, so a table source
    there has to be unfed: a gun. Cook's gun walks left into the tape at
    0.260. **[hand]**
  - *Storage in the dark.* Behind a plug, the region between the plug and
    `W` is dark and can hold `C`s, but only the top one is reachable (no
    right-mover crosses a `C`). So it is at most a single stack, and
    nothing known pushes onto it.
- **Data against `B`s.** `A^m + B^n` cancels unit for unit, so nothing left
  of a gun sends data right past it, and a tape fed by `B`s divides its own
  supply **[ran, rom]**.

So:
- *Right-side supply* comes either from an unfed engine that doesn't walk
  into the tape (a slow or stationary gun; none known), or from a left-fed
  powered reflector returning `Ebar`s (none in the clean model; §3.2 row
  A2).
- *Left-only supply* needs a read that grows (none; §2.6).

Every layout examined (Cook, swap, route (a), the ROM) is one of these
cases.

### 3.2 The routes, with what closed each

Supply (S) and architecture (A). "Clean" means the clean model.

| row | route | closed by | note | evidence |
|---|---|---|---|---|
| S1 | Programmable `E`-family source on the right (Cook's table) | gun frame freezes at period 2; 7.2M seeds at `W` find no new source; modulated gun ≡ payload divider; clean closure | program, wall, dress, supply | **[ran]**; open for bound states (S5) and new guns (S7, S8) |
| S2 | Programmable `A`-family source from the left (swap table, Cook's ossifier shaper) | converters are unsteerable finite-state transducers (§2.5). Clean stages on front-made words land in `{(1), (5), (3), (1, 3)}`. Thinner plus glider, `T3` mutants and two-blob junk give only `E3`, `E3 + E8`, `(5)`, `T3`. SAT: no converter within 20–22 cells at `n = 2, 5, 6` | map, conv, source, supply, this lane | **[ran]**; open for wide bound states (`T3` is 94 cells) |
| S3 | Pluggable stream (lit-wall halt, dark region) | parity: front-made `m = 1` streams stay odd. No known product is a closed walk of `Γ`. Merging into a gun's stream from behind is closed (28 of 28) | plug, source, conv | **[ran + hand]**; open: SAT at widths 28–30 (jobe), a plug other than the parked `C2` |
| S4 | Uniform blank source (swap writer, route (a)) | `F` from the right drifts into the gun and kills it; `F` from the left is caught by the next `A`; a slow `F` falls behind the tape. `E`-family blanks fed by `B`s need a divider of ratio ≥ 30 in a frame within `8/1155` of the gun's; the clean catalog ahead of a gun has none | blank | **[dead, clean]** |
| S5 | Gun-frame payload of period ≥ 3 ("programmable gun") | SAT: none of period 3–4 in 31 cells, 5–8 in 27. 1,200 composites; docked `Ebar`s (11,130 runs) give period ≤ 2 | supply, program, literature | **[ran]**; open beyond those widths |
| S6 | Two-gun cavity as storage | a frozen counter with no port | cavity | **[ran]** |
| S7 | Stationary gun | none emitting `A`- or `B`-family streams at `P ≤ 36` (141 rings, certified); none published | debruijn, literature | **[ran, read]**; open: `E`/`C`/`D`-family streams at any `P`, `P ≥ 37` |
| S8 | Slow glider or slow gun | no localized structure at periods below 29, nor at `(29,−4)`, `(32,−2)`, `(33,−6)`, `(37,−8)`, `(41,−10)`. `(36,−4)` holds `F` (rest unsearched). Slow *guns* aren't covered by these searches, since a gun has streams, not ether, beside it | debruijn, literature | **[ran]**; open: `(36,−4)` in full, `(39,−2)`, `(40,−6)`, `(43,−4)`, `(44,−8)`, … (0.5–26 h each); slow guns unsearched |
| S9 | Breeder: a bounded engine depositing objects for ever | none among 3,000 junk-made converters. Every flag was a dead converter, a one-time downstream stage, or a creeping loop (§6) | this lane | **[ran, sampled]** |
| A1 | **Route (a)**: hard-wired tag system in the swap, uniform leaders and blanks | `F` writes one rigid symbol in the `X` world, so the tag system is unary. The spacing reader does read spacing, but every read emits ≤ 2 data per pair, so the queue can't grow. Ways out closed: ≥ 3 data (288 routes), two chars per datum, the tight 35-pair, `g ≡ 4` | tag, spacing, grow | **[dead]** for uniform supply; open: non-uniform leader words (period 2, e.g. `(60, 74)`, no source known), the `B` multiplier (growth without control), non-clean jams |
| A2 | **Route (b)**: table regenerated by the computation (powered reflector) | No single catalog glider (1,074,336 runs) or far-apart pair (652,992 runs) on periodic `A` words of up to 4 (pairs: 2) increments sheds left-movers for ever, clean. The five restored right-to-left reflectors among compounds don't fit. The two that bounce `A`-family objects need compact data (`A_w10n11 + F`, `A_w12n13 + Ebar`), while data that cross a tape are single `A`s (tag). They also return `B`-family objects, which die by the fourth data `A` (§2.2). The other three bounce `D`s off left-moving catalysts | map, finite, tag | **[ran + hand]**; open: bound states, pairs on 3–4 increments (10–20 min) |
| A3 | **Route (c)**: the front and its gadgets as more than power | finite-state transducers with no input (§2.5). Their outputs are dividers and one-shot timers. Uses that aren't power: a perfect exhaust sink (null front) | left, map, this lane | **[ran + certificates]** |
| A4 | **Route (d)**: the 32 escort choices as information | 32 of 38 starts end in the same escort cycle (basins, not states). A settled payload is transparent: zero bits per period. Its content leaves only when the gun dies, once | supply, program | **[hand]** |
| A5 | ROM: a `B`-read `Ebar` tape | a clean pass reads at most 2 chars (a three-packet chain); nothing restores; data cancel `B`s unit for unit; the only `B` source is the gun, which an `Ebar` ahead kills | rom | **[ran]** |
| A6 | ROM by-products: the `(245, 49)` `B → A` reflector and the `(273, 21)` catalyst | Each use changes its pair's spacing (the reflector's right char moves 32 cells), so each is one-shot. Fed by a gun's `B`s, their `A` output cancels against the next `B`s, and the gun pushes every `Ebar` pair ahead of it into its core. Fed by a reader's `B`-family exhaust, they could return `A`s to the leaders once. Their types don't pair with the compound reflectors either (`Bw10 → Aw12 A A` against `A_w10n11 + F → Bbar_w10n19 F`) | rom, finite, this lane | **[ran + hand]** |
| A7 | Free-glider ping-pong (Durand-Lose's bouncing reflector) | T1 is finite. Same-speed cavities from the compound reflectors don't close. The one matching growing pair (`G1`, `F`) breaks at the return. Type-level loops aren't realised: the dilute one at no phase, the compound core for at most about 1.5 turns, and under exact phases 57 of 59 compound loops at no placement past one turn (the other two are the `C3` cavity's two rotations). The `C3` cavity is realised and bounces `6 + v_3(z)` times, finite | finite, this lane, Q1 lane | **[ran]**; open beyond T2 (Q1) |
| A8 | Deliberate three-body events | the near field is one spacing wide in the `X` world, and its one non-isolated pair is the datum tripler, which needs a 35 no blank writes. Tight `Ebar` pairs transit catalytically but change spacing. 3-char clusters only sampled | spacing, rom | **[ran, sampled]**; open |
| A9 | Recursive tag (one system's output feeding another) | data go left and tables come from the right, so a system feeds only systems to its left, and the regress never closes | map | **[dead, hand]** |
| A10 | Halt by opening the valve (Cook's layout) | needs the lit regime, where row 11's exhaust kills the converters, and a table source that no route supplies | map | **[open, speculation]** |
| A11 | `E3` as a toggle (steer the front's converter into `(5)` or `T3` from afar) | over all 29 arrival states, 27 kill `E3` and 2 switch it to `(5)`; far `Ebar`s switch `(5)` back to `E3` (30 of 30 sampled). Aimed from inside a finite row by a `G1` (the one catalog object `E3`'s stream turns into a writing `Ebar`), which gives a pulse that its own `C1` eater ends. But each reflector writes once, every object in either stream arrives or vanishes, and a switch sends nothing back, so a row writes the register finitely often. A program that doesn't run out needs `G1`s or `Ebar`s from the right for ever, which is S1/S7 | this lane, Q1-past-T2, switch | **[ran]** finite use; **[open]** only through a persistent reflector receding no faster than the converter |

## 4. The obstruction

### 4.1 Conjecture Q

**Definitions.**
- An *engine* is a pattern of bounded width that, after a transient, is
  periodic in its own frame and emits streams of gliders on one or both
  sides.
  - `W` is an engine that emits nothing.
  - The left front counts as one: its six states are periodic up to its
    own growth, by the left lane's certificates.
  - Converters, eaters, escorted guns and locked tandems are engines.
- A row is *quiescent* from time `t` on if, left to right, it is the front,
  engines `e₁, …, e_k` and `W`, with nothing between neighbours but the
  streams they emit, and each adjacent pair either receding or locked
  together into one engine.

**Conjecture Q.** Every finite row on `0`s becomes quiescent after finitely
many steps of Rule 110.

**The four pieces, with what holds each and what would refute it.**

1. **Q1, free gliders settle.** Finitely many gliders on ether, away from
   any stream, have finitely many events.
   - *Holds:* proved for clean-T1 rows (§2.8) **[ran, exact certificate]**.
     Also for clean-T2 rows. In the compound model every three-glider seed
     settles at every placement (in the any-order isolated-event model),
     through the `C3` cavity in 56 of them, except `H Ebar Bhat`: of the
     26 the tree search left at its cap, a memoised search finishes 25,
     and the last one's unfinished branches shrink with depth (40,527 at
     depth 80, 14,989 at 110) without running out in a run's budget; they
     are cascades of `H`'s debris, not loops **[ran, exact; open]**. For
     T2 + `Bbar_w10n19` (the
     smallest model with the cavity) Q1 reduces exactly to finitely many
     events of 15 rules that make or destroy `Bbar_w10n19` outside the
     cavity: with the cavity's objects marked, an order-2 potential ranks
     everything else, and each cavity turns `v_3(w_0 - 11) + O(1)` times
     **[ran, exact]**. No certificate tried bounds the 15 **[ran]**:
     order 2, order 2 with adjacent-pair terms (lexicographic levels stop
     at 445 rules), matrix interpretations of dimension up to 3, and
     order 2 on the system with `Bbar_w10n19` eliminated. That last one is
     exact because `Bbar_w10n19` is a pure messenger (one birth, at most
     one death, nothing crosses it), so each birth fuses with its death
     into a three-body event **[hand]**. The obstruction in every form is
     an `F` standing between a `C2` and the `A` that would turn it back
     into a `C1`, which pair terms can't see; an order-3 term or a sweep
     along the leftward `Bbar_w10n19` cascade might **[hand; open]**.
   - *Refuted by:* a clean ping-pong (A7) or a three-body engine (A8). A
     ping-pong with turn ratio `p/q` runs at most `v_q` of its first gap
     turns, so only integer ratios can run for ever; the catalogue's are
     the `G1` cavity (ratio 3, dies after one turn) and same-speed pairs
     **[hand; ran]**.
2. **Q2, streams sterilise.** Finitely many objects inside a perpetual
   stream end, after finitely many events, as engines (eaters, escorts) or
   nothing.
   - *Holds, clean model:* the gun's stream has 38 of 38 starts escorting
     or vanishing; every uniform single-`A` train mod 252; every single
     object on periodic words of up to 4 increments, and pairs on 2
     **[ran, exhaustive over the model]**.
   - *Holds, beyond it:* thinner plus glider and junk, 7,000+ runs **[ran,
     sampled]**.
   - *Refuted by:* a computing tape in some stream. Cook's layout with
     programmable sources would be one.
3. **Q3, no port.** Nothing that leaves an engine's near field comes back to
   it except to kill it.
   - *Fails as stated* **[ran]**: a far `Ebar` switches `E3` to the `(5)`
     emitter in 2 of its 29 arrival states, and switches `(5)` back to
     `E3` in every state sampled. At `F4` every arrival kills it, and in
     10 of 111 the debris runs upstream into `E5` (§2.5). The gun, `E5`
     and `T3` have no port found.
   - *Corrected: Q3, ports are worked finitely often.* (a) Each engine has
     finitely many far-field arrival states (§2.5) **[hand; ran]**. (b) An
     arrival kills the engine, leaves it alone, or replaces it with one
     from a finite list (`E3`, `(5)`, the raw stream for the lit front's
     converter). What it leaves either moves right for good or sits in the
     upstream engine's stream and reaches that engine, an arrival there
     **[ran, the switch traces; `F4`, all 111 states]**. At `E3` and `(5)`
     only right-moving `A`-family debris comes out; at `F4`, in 10 states,
     a new converter forms behind `E5`, outruns it leftward and kills it,
     and the front regrows `E5`. So the cascade runs toward the front and
     ends there. (c) Every object in the engine's stream reaches the
     engine, vanishes, leaves right, or settles as an engine that never
     sends a left-mover **[ran, sampled, for `E3` and `(5)`; `F4`,
     complete over arrival states]**. With Q1 and Q2, (a)–(c) give
     finitely many port events per row, and the feed-forward step resumes
     after the last one **[hand]**.
   - *How the corrected form could fail.* (c) would fail through a
     persistent left-sender `R` in some engine's stream: something fed by
     the stream that sends crossing `Ebar`s back for ever and moves left
     no faster than its engine `C` (`vR >= vC`; faster and it arrives).
     After a row's transient only an engine or gun to its right could feed
     it otherwise (S1/S7), so `C`, `R` and what lies between are one system
     driven by the front's periodic stream. If what still interacts stays
     bounded in width, it is eventually periodic, and `C` and `R` are one
     engine with internal feedback (a powered reflector, A2). That breaks
     Q3 engine by engine but not Q. If it grows, `R` moves away from `C`
     (`lam > 1`) while signals still pass, which is the counterexample to
     Q; it also has to survive its own writes, which switch or kill `C`
     and so change the stream that feeds it. No catalogued object is
     either: in a uniform stream a glider's state is its type and class,
     finitely many, every orbit falls into the receiver loop or vanishes,
     and the loop's periodic orbits are the two eaters, which send nothing
     back and approach **[hand, on ran facts; `rule110-finite.md`, "Q,
     evening"]**. Loops through `E3`'s and
     `(5)`'s eaters close (ratio `91/96`, `13/16`). An element at rest would
     open them (`7/4`, `11/6`). Then which residue each write lands in
     depends on lifetimes mod 3 and 10, and only 2 of 12 write, so whether
     the loop ever ends becomes a Mahler/Collatz-type orbit question rather
     than a finite check **[hand; speculation]**. Fixed-distance loops are
     finite-state and so eventually periodic **[hand]**. `F4`'s port
     satisfies (c) over all 111 of its arrival states **[ran]**.
4. **Q4, engines stay bounded.** No engine's near field grows for ever.
   - *Holds:* gun payloads are period ≤ 2 in the clean model and SAT-bounded
     beyond it (S5); no breeder among junk-made converters (S9); the
     compound loop core deposits at most three `C`s.
   - *Refuted by:* a puffer or breeder. A divider chain that builds its
     next stage would have output of growing period.

**Q1–Q4 give Q [hand, sketch].**
- By Q3 in its corrected form, each port is worked finitely often, and
  after the last port event the engines feed forward. (Q3 as first stated,
  no port at all, fails: the front's converter has a two-state port.)
- An engine that is bounded (Q4) and fed an eventually periodic stream has
  finitely many states, so it is eventually periodic. By induction from the
  front, every stream is eventually periodic.
- By Q2, objects in streams settle. By Q1, objects outside streams settle.
- Guns don't survive the lit regime (§2.3), and with a null front the
  leftmost gun's `B`s run into the front's sink.
- The gaps:
  - "Engine" has to include every bound state that turns up, so Q4 is a
    statement about Rule 110, not about a catalogue.
  - The induction needs each engine's set of near-field states to be
    finite, which is boundedness again.

### 4.2 What Q gives: `eventD` decidable on `R110F` rows

**[hand, sketch.]**
- Run the row. Either `eventD` fires at a finite time, or by Q the row
  becomes quiescent.
- A quiescent configuration has a finite certificate:
  - each engine checked over one period of its frame, against one period
    of its input;
  - each gap's stream checked against its source;
  - each adjacent pair's relative velocity, or its joint period;
  - and from these, whether the rightmost stream ever delivers a `D` to
    `W`.
- Quiescence is therefore recognisable, by searching over decompositions
  and periods. This is the shape of bbchallenge's cycler and
  translated-cycler deciders, one engine at a time.
- Both halves are semi-decisions, so together they decide `eventD`. Then
  no computable `encode` can make `R110F` universal for `eventD`, and
  neither can any other encoding into rows (§1, row 3).

The gaps, named:
- Nothing here bounds *when* quiescence starts, so this gives decidability
  but no complexity bound.
- The certificate checker has to recognise engines nobody has catalogued.
  It can (by periodicity), but the search over decompositions is
  unbounded, so this is a decision procedure only given Q.
- A locked tandem can unlock later only through an approaching pair, which
  the certificate excludes. So "locked" has to be certified as a joint
  period, not as a velocity.

### 4.3 What is proved toward Q, exactly

1. Nothing right-moving crosses a `C`, and `A`s cross only `Ebar` and `G1`
   **[ran, catalog]**. So the region right of a valve runs on its own
   **[hand]**.
2. Clean-T1 rows with a null front and no gun have at most about `65 n²`
   events (clean-T2 rows about `147 n²`), so `eventD` is decidable on them **[ran, exact certificate,
   finite]**. Any reduction to `Universal eventD` has to produce rows that
   leave clean-T1: a three-body event, a compound product, or a type such
   as `G3`, `G5`, `E17`.
3. In the clean model, right of a live gun the stream is pristine or
   escorted, and payloads have period ≤ 2 **[ran + hand, supply]**.
4. In the clean model, no single catalog glider fed by a periodic `A` word
   of up to 4 increments, and no far pair on words of up to 2, sheds
   left-movers for ever **[ran, exhaustive over the model]**.
5. Every `Ebar` arriving at `E3` from its far field kills it or switches
   it to the `(5)` emitter (27 and 2 of its 29 arrival states) **[ran,
   complete over arrival states; hand, the lemma]**.
   Every arrival at `F4` kills it, and what it leaves either leaves
   right or reaches `E5` as an arrival there, which the front repairs
   (111 of 111 arrival states) **[ran]**.
   A `G1` in a finite row writes the switch, and its own `C1` eater
   writes it back. In `E3`'s and `(5)`'s streams every catalog object's
   product arrives or vanishes, so each reflector writes once **[ran,
   sampled; switch lane]**.
6. A live gun's `A` stream depends only on the material behind it, and
   every hit on its core either kills it or deletes one glider and leaves
   it in place **[ran, census of about 42,000, dress]**.
7. Guns in a lit front's raw stream die **[ran, 24 placements]**.

### 4.4 Why there is no full impossibility

- The clean glider calculus is a signal machine with collision rules, and
  such machines reach universality from finite configurations through
  bouncing reflectors **[read, Durand-Lose, via program]**.
- Rule 110 has unbounded glider families (`E^n`, `G^n`), bound states
  outside the clean model (Cook's gun, `T3`), and more gliders are
  expected (McIntosh) **[read]**.
- Nothing above bounds bound states in general. Delvenne's claim of
  non-universality comes with no proof.

## 5. Open routes, ranked

1. **A slow or stationary gun emitting left-movers (S7, S8).**
   - It would sit on the dark side of a `C` tape and reopen Cook's layout,
     the one layout whose read and write chemistry computes.
   - It is the least searched object here. Stationary guns are excluded
     only for `A`/`B`-family streams at `P ≤ 36` (each ring under two
     minutes on the Mac). `E`-family streams need rings invariant under the
     `Ebar`'s `(30, −8)` and `(P, 0)`, a window as deep as the slow-glider
     searches, so jobe-sized. Slow guns need the de Bruijn engine pointed at
     a stream on each side rather than ether.
   - Even found, Cook's left side still needs a shaper for ossifiers (S2),
     so this reopens a route rather than completing one.
   - a9 has the de Bruijn lane's long runs on hold. Whether to run these is
     their call.
2. **Q1 past T2, by reasoning (A7).**
   - Done in the Q1 lane: T2's certificate; the core loops excluded at
     every placement; the `C3` cavity found and shown finite at every
     placement; every three-glider seed swept (`rule110-finite.md`).
   - Done in the Q1-past-T2 lane: the cavity's objects marked by
     provenance, which an order-2 potential can then rank around; Q1 for
     T2 + `Bbar_w10n19` reduced exactly to 15 `Bbar_w10n19` rules; the
     closed form of a turn (`w - w* -> lam (w - w*)`) and the catalogue's
     ratios, so no other ping-pong is waiting.
   - Done in the Q-evening lane: 25 of the 26 capped three-seeds
     finished by a memoised search; four more certificate forms for the 15
     (adjacency terms, matrix interpretations, a `G1`-cavity mark, the
     messenger eliminated), all blocked by the same `F` wall.
   - Left: a bound on the 15, which needs a measure that sees an `F`
     between an `A` and a `C2` (an order-3 term, about `10^7` rows at
     these 42 types, or a sweep along the leftward `Bbar_w10n19`
     cascade); then the compound model's other types. `H Ebar Bhat`
     (a longer memoised run, or a time-ordered search) and the 95-rule
     core of base plus `B_w2n8` are the other loose ends **[open]**.
   - It is the cheapest impossibility-shaped piece and needs no long run.
     The termination tools (TTT2, AProVE, Matchbox) aren't installed.
3. **The `E3`/`(5)` switch (Q3): used, and it settles.**
   - Far `Ebar`s write the lit front's converter both ways (§2.5).
   - The switch lane found the writer: a `G1`, aimed by placement, which
     works from a finite row as a pulse.
   - It also showed both streams use up whatever enters them, so a row
     writes the register finitely often (corrected Q3, §4.1).
   - What's left is the one element that would keep a loop going, a
     persistent left-sender moving left no faster than its converter. At
     a fixed distance it would merge with its converter into one engine
     (Q survives); only one that moves away while staying fed would refute
     Q (§4.1). No catalogued object is one, so it is a search target (a
     stream-fed search for a periodic object emitting `Ebar`s in a
     crossing class) rather than a reasoning one.
   - `F4`'s port satisfies Q3(c) (all 111 arrival states).
   - Smaller loose end: whether non-catalog debris (junk-made bound
     states) in `E3`'s or `(5)`'s stream can stay put.
4. **Wide gun payloads and wide converters (S2, S5).** SAT at widths 28–31
   on jobe (the conv lane lists the instances). A period-3 payload is
   "exactly the barrier" (supply). Even found, it lives in the gun's wake,
   so by §3.1 it still needs a right-side source to compute.
5. **Growth in reads (A1's leftovers).**
   - Period-2 leader words with ghost-free streaks, which have no source.
   - The `B` multiplier, which grows without control.
   - Pairs on 3–4 increments for powered reflectors (10–20 minutes on the
     Mac).

## 6. Evidence from the map and synthesis lanes

The lanes' own runs are in their notes. These are the runs made for this
map.

- **The front's converters aren't gates [ran]** (`map/e3inject.py`,
  `map/e3track.py`; under 10 s each).
  - *Setup.* State-3 front, a `C2` that becomes `E3`, 6,000 steps to
    settle. An `Ebar`, `E1`, `F` or `G` is then spliced into `E3`'s `k = 1`
    stream 520–1,320 cells to the right, in all six classes against the
    train (`map/phased.py`), and run 12,000 steps more.
  - *Results.*
    - `Ebar`s in crossing classes drift at `−0.237`, reach `E3` and kill
      it (24 of 24).
    - `Ebar`s in absorbing classes, and `E1` in every class, fall into the
      `C2` receiver loop (`E2 → E1 → D1 → C2 → C1 → F → Ebar`), which in
      this stream is `E8`.
    - `F` kills `E3` in 20 of 24. `G` mostly vanishes en route, since
      `G + 3A` has width `≡ 0`.
    - In state 4, no `Ebar` reaches `E5` (24 of 24).
- **Far-field insertions (`synth/farfield.py`) [ran].** A converter is grown
  from junk and run to `T0`. `phased(Ebar, k)` is then spliced into an ether
  window `G` cells downstream, clear of `A`s by more than 40 cells, and run
  `T1` more steps against a control.
  - `E3` reproduces e3inject.
  - `T3` (`seed:515:20`, `T0` = 45,000): 36 of 36 alive, 27 identical to
    the control on the window. Each `Ebar` is absorbed 1,200–2,600 cells
    downstream into a receiver-loop state (`D1`, `E1`, `C1`).
  - The `(5)` emitter (`zoo:2:6:30:0:80:100002`): 11 of 24 fall back to
    `E3`-like cores (`A`s 160 apart), and 13 of 24 absorb the `Ebar`
    400–1,355 cells downstream.
- **`E8` creep (`synth/creep.py`) [ran].**
  - *History.* With `G = 300`, `K = 0`, `E8` forms at about 318 cells,
    merges with `E3` by 36,000–44,000 steps, and `E3` is dead by 150,000.
  - *Sweeps.* 132 of 132 dead at 140,000 steps (`K = 0..5`, `G =
    200..700`), and 306 of 306 at 160,000 (`G = 200..900`). The window
    search snaps to the first clear ether window in each 160-cell gap, so
    that is about 30 distinct configurations, not 438. None ends as `(5)`,
    `T3` or `E8` alone. Outputs: `out_creep_E3*.txt`.
- **Breeders (`synth/breed.py`, `synth/breedtrace.py`) [ran].**
  - *Run.* Two-blob junk (`2:6:30:0:80`), seeds 100000–101499, states 3 and
    4. Flagged: any non-`A`, non-stream object 150–2,500 cells right of the
    converter at 40,000 or 60,000 steps. 41 of 1,500 were flagged in each
    state.
  - *State 3.* 32 flags are one loop object closing on the converter (the
    `E3 + E8` tandem). 7 are dead converters, where the stream flows. 2
    have two objects, which traced to 120,000 steps are absorbed by 80,000.
  - *State 4.* The flags are the same kinds, plus single loop objects
    receding at about `0.07`: a one-time second stage in `E5`'s stream.
  - No count grows in any flag. Outputs: `out_breed{3,4}_2blob.txt`.
- **The compound loop core (`synth/pump.py`, `synth/pumptrace.py`) [ran].**
  - *The loops.* `finite/loops.py` on the compound SRS (base plus the ten
    compounds, 714 rules) finds 45 loops from 8 seeds of length up to 3
    (59 once pure cycles are reported; the other 14 are in
    `rule110-finite.md`). All 45 fire `Ebar + Bbar_w8n25 (3, 9) → B_w2n8 G1 C2` with an `F` to the
    right. The cycle then runs:
    1. `C2 + F → Bbar_w8n25 F C1`
    2. `G1 + Bbar_w8n25 (4, 8) → F D2 A A`
    3. `A + F → Ebar`
    4. `D2 + Ebar → Bbar_w8n25 F C2`
    5. …
    It comes back as `B_w2n8 C2 Ebar Bbar_w8n25 F C1`, leaving one `C2`
    and one `C1` per turn.
  - *Scan.* The first class is fixed and the `F` is placed at each of its
    36 phases, so after the first collision every class is forced.
    - 1,386 placements 0–120 cells away, run to 40,000 steps: none returns
      its seed. At most 3 stationary `C`s are left (14 placements), and the
      three of those traced to 120,000 steps are quiet: three `C`s, with an
      `F` or `Ebar` leaving left.
    - 2,484 placements 123–600 cells away, run to 30,000 steps: at most 2
      `C`s.
  - The CA does run the first three steps of the cycle (traced). Phases
    break it in the second turn.
  - Outputs: `out_pump.txt`, `out_pump40k.txt` (gaps 0–120),
    `out_pump_far.txt` (gaps 123–600).
- **Cook's gun dies in the lit stream [ran]** (`map/gunfront.py`). The gun
  was dropped 400–1,470 cells ahead of the front.
  - In states 3 and 4, no `(77, −20)`-periodic window is left by 8,000
    steps (12 of 12 each). In state 5 it runs (12 of 12).
  - A `C2` in front doesn't shelter it: the gun outruns the eater the `C2`
    becomes.
  - The gun's `B`s can't hold the stream off. They come one per 77 steps,
    and five are needed per `A^5` object, which arrive about every 58
    steps.
- **No single glider or far pair is a powered reflector, clean [ran]**
  (`map/emitters.py`, `map/emitters2.py`; built on the supply lane's
  `cascade.py`).
  - *Single gliders.* Every single-object start (12 types, every class; 38
    starts) on every ether-consistent periodic `A` word of 1–4 increments
    mod 252: 1,074,336 runs, none growing.
  - *Pairs.* Every ordered pair at every offset mod 14, on words of 1–2
    increments: 652,992 consistent runs, none growing.
  - The long survivors are all 4-object tandems of exactly 4,096 `A`s
    (four 8-to-1 receiver loops).
