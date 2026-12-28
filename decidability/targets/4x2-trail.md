# The trail family in Lean: design and progress

Started 2026-12-27. Goal: `lean/Utmost/Trail.lean`, the trail family of
[`4x2-docket.md`](4x2-docket.md) ("The trail: a family this led to") with a
soundness proof, as a route for the `(4, 2)` core. Probes in
[`../docket4x2/`](../docket4x2/).

Marks: **[ran]**, **[hand]**, **[lean]** (kernel-checked), **[open]**.

## 1. What the prototype checks, and the one gap in it [hand]

Trail side on the right (the left by mirroring). The walk reads the cells
left of the head one at a time; a cell it leaves joins the trail. The front
is the leftmost cell visited so far, so every run is such a walk; what a
certificate adds is a finite typing of the trail.

Two bases: the trail with blanks beyond (`blank`) and with unknown cells
beyond (`wall`). Types of the two never mix: a run on a cell asks only for
answers of types over its own base.

- **The blank half is a table of `Typed.lean` as it stands**, with `ent` the
  pairs the walk asks for. `Typed.Consistent` asks check 1 only for pairs
  marked `ent`, and `comp` returning `some` means every visit inside asked
  for a marked pair, which is the closure the prototype iterates to. So
  `Typed.lemma1` (partial correctness: a visit that ends, ends as the table
  says) holds for it with no change.
- **The gap.** A blank-base table can agree with itself and be wrong: a
  visit that runs right for ever over the blanks can be given an answer
  `returns` that check 1 cannot refute, since the answer is a fixed point of
  its own check. The prototype simulates the visits of the blank word up to
  a cap; a proof needs Typed's check 2 (`Grounded`: `anchor`, `depth`,
  `cond`, `level`) and `lemma2`.
- **The wall half needs no grounding.** A visit to a wall trail cannot go
  beyond it (that is an escape), so visits keep the length of the word and
  total correctness follows by induction on the length, with `comp`'s cycle
  test giving `never`.

What the decider needs from each half:

| verdict of the walk | needs |
|---|---|
| does not halt (a visit `never`, or the walk over blanks comes round) | partial correctness (lemma 1) |
| halts | every visit the table says ends does end (lemma 2, or the wall induction) |
| escape (wall half) | the configuration when the head reaches the first unknown cell |

The escape is why the decider is the simulation run alongside the walk: at
an escape the head stands on the old head's right neighbour, the cells
beyond it unchanged, so the decider simulates to that point and starts over
with one cell fewer on the right. With none left (`t.right` all blank) the
blank half answers. The simulation to the escape needs a bound on its
steps; with the wall induction carrying a step count, a visit to a wall word
of length `ℓ` takes at most `V ℓ` steps, `V 0 = 0`, `V (ℓ+1) = F (V ℓ + 1)`
with `F` the fuel of `comp`.

## 2. Does the blank half pass Typed's check 2? [ran]

Script: [`../docket4x2/trailground.py`](../docket4x2/trailground.py).
Computes `nest` and `level` for the blank half as Typed's search does
(`growsM`, `nestM`) and runs `anchor`, `depth`, `cond`, `level`.

| set | with a trail table | pass check 2 | fail |
|---|---|---|---|
| 2,000 of the core at random | 1,921 | 1,838 (95.7%) | 83, all `cond` |
| the 5,836 uncertified core machines | 4,586 | 3,487 | 1,099, all `cond` |

One more check seemed needed, and is not (see the end of this section).
`Grounded` covers runs on a cell inside a visit
(`step t0 x = t`, `ent t q`); the walk's own runs on the front cell are not
among them, and their termination comes from `Typed.follow` only if `cond`
holds for them too (a visit without a nest never follows a visit that may
lengthen the word). With that check added (`front-cond` in the script):

| set | pass | fail `cond` | fail `front-cond` only | no trail table |
|---|---|---|---|---|
| the 5,836 uncertified core machines | 3,411 | 1,102 | 73 | 1,250 |

It is not needed: a run on the front cell happens outside any induction, so
each visit it makes is to a typed word and ends by `Typed.lemma2`, at any
length. `Trail.lean` asks nothing of the front runs, and the 73 come back:
3,487 pass, 1,099 fail `cond`, 1,250 have no table ([ran], 39 s).

So with Typed's lemmas for the blank half and a new wall half, a Lean trail
route decides about 3,500 of the 5,836 machines that have no certificate
now. The `cond` failures are a visit that lengthens the word
followed by a visit whose termination needs induction on the length; they
need a finer argument than Typed's (section 4).

## 4. The `cond` failures [open]

1,102 of the 5,836 fail `cond`, 537 of them `front-cond` as well. The shape,
on `---0LB_1RC1LB_1LA1RD_1RB0RC` with the trail on the right: the run on a
cell (`x = 1`, `t0 = 3`, entered in `D`) makes the visit `(3, C)`, which may
leave a longer word, and then `(4, C)`, which has no nest because
`(4, C)` and `(4, D)` call each other. Typed's argument for a visit without
a nest is induction on the length of the word, and the length is no longer
bounded once a visit may have grown it, even though here the growth is one
cell at the far end. A grounding that tracks by how much a visit can grow
the word, or that uses the length of the whole word visited rather than of
the trail behind the cell, may recover these.

Tried [ran], [`../docket4x2/trailgrow.py`](../docket4x2/trailgrow.py): each
visit gets a bound on how many cells it adds (least fixed point, capped at
6), and a visit without a nest may follow visits that added one cell
between them if it is lower in an order on visits (induction on the length,
then on the order). On the 5,836, 404 s:

| | machines |
|---|---|
| pass as before | 3,401 (plus 86 counted below, passing on the other side) |
| `cond` before, pass now | 377 |
| still fail: a visit without a nest after growth of 2 or more | 766 |
| still fail: the order has a cycle | 42 |
| no table | 1,250 |

So 3,778 in all, 291 more than Typed's check. The bouncer
`0LB---_1RC0LC_0RD0RA_1LA1RB` (trail on the left) is among the 766: the
run on a blank cell in `A` with rest of type 39 visits `(39, B)`, which adds
up to two cells, and then `(27, A)`, the visit it is part of, on the longer
word. No induction on length covers a visit that calls itself on a longer
word, and a table with such a visit answered `halts` can pass check 1 and be
wrong, so these need another measure or are not to be trusted. Not in
Lean; formalizing the growth check is about 300 lines on top of
`Typed.level_len` and `ends_of_len` for the 291.

## 3. In Lean [lean]

Done the same day: [`lean/Utmost/Trail.lean`](../../lean/Utmost/Trail.lean),
zero `sorry`, `Trail.decided : check M c = true → MachineDecidedBy M
(decide M c)`. Axioms `propext`, `Quot.sound`, and `Classical.choice` from
`comp_sound`'s case split (Typed's and the wall's), in proofs only. The plan
below is what was built, with these differences:

- The walk is one function over both halves (`walk`, with a `Half`
  structure for what each half knows), counting front cells; given the
  list's length plus the number of pairs, a walk that runs out of front
  cells has come round (`ret_forever`, pigeonhole on the pair codes
  `t * m + q`), and `never_of_ret` turns a walk that returns for ever into a
  run that never halts.
- The escape bound is added up along the walk (`a + bnd P` per front cell),
  so the decider gets the bound of the escape it found without a monotone
  bound lemma. `hit` finds the first time the head is on cell `1`; the new
  tape is built from that configuration (`mkTape`, cells `0` down to the
  old tape's left end plus the bound, which is past every cell the head
  reached).
- The certificate is checked per machine, not searched for in Lean:
  [`../docket4x2/trailcert.py`](../docket4x2/trailcert.py) writes a
  `Trail.Cert` from what `trail.py` finds, with `nest` and `level` as
  `trailground.py` computes them, and the anchor bound from a run. That is
  how the core's Rust certificates enter too; a Lean port of the search
  would make the family a `Route` instead.

Kernel checks [ran]: of the first 200 lines of
`decidability/data/4x2-core-uncertified.tsv`, `trailcert.py` emits 122
certificates (the machines where `trail.py` finds a table and
`trailground.py` passes it, so the Python prediction), and `decide +kernel`
passes all 122, about one second each (2 CPU-minutes for the file). The
other 78 are the `no table` and `cond` rows of section 2.

### The plan as it was written [hand]

- **Wall half** (new): answers `halts`, `never`, `escapes`, `returns r t`;
  `typeOfW` from type 0, the empty word with unknown cells beyond. Check:
  `ans 0 q = escapes`, and `wcomp x q t0 = ans (step t0 x) q` where marked.
  Lemma, by induction on the length `ℓ`, on configurations directly: a
  visit entering at `P` with a typed word on `[P, P+ℓ)` keeps the head in
  that stretch until it halts, steps back to `P-1` leaving a word of the
  type said, reaches `P+ℓ`, or runs for ever, as the table says, within
  `V ℓ` steps.
- **Blank half**: a `Typed.Table` passing `consB` and `groundB`; the run on
  the front cell from `Typed.tr_of_l`, `lemma1`, `follow`, `ends_of_nest`,
  `ends_of_len`, `level_len`, bridged by `Margin.run_halt`/`run_back`/
  `run_more`.
- **Walk closure**: the pairs reachable from `(q, root)` for every `q`, per
  half; each has an answer from `comp` for both cell values, `front-cond`
  holds where the answer is not `never`, and a `returns` lands in the list.
- **Decider**: with the cells right of the head all blank, the blank walk
  over `head :: left` and then blanks, a repeated pair over the blanks being
  a cycle (pigeonhole, `exists_repeat_nat`). Otherwise the wall walk; at an
  escape, simulate to the head's right neighbour (fuel from `V`) and start
  again with one cell fewer to the right.

## 5. Kernel batch and growth

Started 2026-12-27 (night lane). Two targets: every machine of the 5,836
whose trail passes, checked in the kernel (`lake build TrailBatch`, emitted
like `WalkBatch`), and the growth check of section 4 in Lean.

- `trailcert.py --list FILE` writes the pass list
  (`data/4x2-trail-pass.tsv`: machine, side, `typed` or `grow`, and `new`
  where the walk family does not take the machine); `--emit PASS LEANROOT`
  writes `lean/Generated/Trail/Part<i>.lean`. Typed's check 2 on either side
  first, then the growth check on either side.
- Growth in Lean, the design [hand]: growth values only need `0`, `1` and
  "two or more" (a visit with growth 2 or more makes every later visit
  without a nest fail, and so does anything that calls it before a return),
  so `trailgrow.py`'s cap of 6 and a cap of 2 pass the same tables. The
  measure is lexicographic: the length bound `ℓ`, then a rank of the visit.
  A visit without a nest made after visits that grew the rest by `S`: `S = 0`
  is at length `ℓ` (the outer induction), `S = 1` at `ℓ + 1`, the length of
  the visit itself, with a smaller rank (the inner one). The growth lemma
  (`Len w ℓ → Len w' (ℓ + g)`) generalizes `Typed.level_len`, by induction
  on steps; for a blank word (`x` blank, rest of type 0, `ℓ = 0`) the run
  needs `S + 1 ≤ g`, or `S = 0` with a blank left on the cell. (Superseded
  below: strata, then a potential in place of the rank, for which growth
  values up to the cap of 6 matter.)
- Growth in Lean [lean]: [`lean/Utmost/Grow.lean`](../../lean/Utmost/Grow.lean),
  zero `sorry`, about 500 lines; nothing in `Typed.lean` changed (editing it
  would rebuild everything above it, the emitted `(2, 3)` table included).
  `Grows` keeps Typed's `anchor` and `depth` and replaces `cond` and `level`
  with `cond` over a count `S` (`cwalk`, `condOK`) and `grow` (`gwalk`,
  `endOK`); `grow_len` is the growth lemma, `ends_of_len` the double
  induction, `lemma2g` the conclusion `EndsAll` (every visit to a typed word
  ends unless the table says `never`). `Trail.lean` now asks of a check 2
  only `EndsAll`: `blank_ends`, `blank_front` and `blankHalf` take it, and
  `Trail.Cert` has `grows` (default `false`), `grow` and `rank` (default
  `[]`), so old certificates are unchanged. `lemma2g` uses
  `Classical.choice` through `Typed.lemma1`, as `Typed.lemma2` does;
  `grows_of_growB` only `propext` and `Quot.sound`.
- First kernel checks of `grow` certificates [ran]: the first 8 `grow` rows
  of the pass list pass `decide +kernel`, about 4 s each (Typed's take
  about 1 s).
- The pass list [ran] (`trailcert.py --list`, 7.7 min on the Mac, most of it
  the growth check on machines that fail it): 3,778 of the 5,836 pass. Typed's
  check 2 on either side: 3,487, the same as section 2's count (no machine
  failing on the first side with a table passes on the other); 2,851 of them
  are not in `4x2-walk-pass.tsv`. The growth check takes 291 more, as
  `trailgrow.py` said; 248 of those are not in the walk list, so if the kernel
  agrees the residue of 2,016 (`4x2-core-remaining.tsv`) drops to 1,768.
- Kernel cost, and a fix [ran]: emitted as 76 parts of 50, the first part
  took 84 s and 9 GB; one machine of it (`---0LB_0LA0LC_1RC1RD_1LB0RD`, 92
  blank types, `btop` of 372 cells) 13.6 s and 5.6 GB alone. Split by check,
  `bclosB` was all of it, and inside it `allT` with a trivial predicate (12.9
  s): it walked `List.range top.length` times `m` states and indexed `top`
  afresh for each pair (`inS`, a `getD`), almost all of them past its end. The
  cycle test of `Typed.comp` and the fuel were not it (fuel 30 or 721 timed
  the same). `allT` is now one pass over the list (`allTGo`, the pair of index
  `i` being `(i % m, i / m)`), with the same `allT_spec`: that machine 1.6 s
  and 0.8 GB, the first part 9.9 s and 2.4 GB. The batch is then about 15
  CPU-minutes.
- All 291 `grow` certificates pass `decide +kernel` [ran] (6 parts, 47 s on
  the Mac with the one-pass `allT`). No Python/kernel mismatch so far.
- Strata [hand, ran]: of the residue's 1,016 machines with a trail table, 248
  pass the growth check and 768 do not (725 a visit without a nest after a
  growth of 2 or more, 18 a rank cycle). In `---0LB_0LC1LB_1RD0LC_1RC1RA`
  (trail on the left, two blank types: the trail is a block of `1`s, even or
  odd), a visit in `C` walks down the block and back adding at most a cell; a
  visit in `B` walks down the block too, and on the way back makes at each
  cell a visit in `C` after a visit in `B` that may have added any number of
  cells. The growth check refuses that call; but the visits in `C` never call
  a visit in `B`, so they end on words of every length on their own. The
  general point: induction on the length is needed only inside a group of
  visits that call one another. Cut the call graph of the visits without a
  nest into strongly connected components, numbered callee first (the
  `stratum`): a call to a lower stratum is free (induction on the stratum,
  outermost), and only a call inside the stratum needs `S = 0`, or `S = 1`
  with a smaller rank (ranks acyclic inside each stratum). With one stratum
  this is the growth check, so it takes everything that check takes. A
  prototype took 263 of the 768; one more induction in `ends_of_len` and a
  `stratum` column (default `0`) put it in Lean [lean], the first 38 such
  certificates pass the kernel in 3.6 s, and that machine is `m4` of
  `TrailSamples.lean`. `trailgrow.py`'s `ground2` is now this check.
- The pass list with strata [ran] (the 291 `grow` rows and 2,058 failures
  reclassified, 5.9 min): 4,045 of the 5,836 pass, 3,487 by Typed's check 2
  and 558 by the stratified growth check (267 more than without strata); 511
  of the 558 and 2,851 of the 3,487 are not in the walk list. Trail or walk:
  4,331; the residue would be 1,505. Emitted as 81 parts of 50 (38 s).
- What strata do not take [hand]: in `---0LB_0LC0LB_1RD1LC_1RC1RA` the visits
  in `B` and `C` are one component, because type `0` holds `11 11 …` as well
  as blanks and the run of `(0, B)` on a blank cell before such a rest calls
  `(0, C)`; the cycle `(0, C)` to `(0, B)` (after a growth of two or more) to
  `(0, C)` (one cell shorter) has no measure in the length. Whether such a
  word ever occurs is what the table cannot say.
- A potential in place of the rank [hand, lean, ran]: inside a stratum, the
  measure `c * ℓ + p(visit)` (scale `c`, potential `p`) in place of `ℓ` then
  rank. A call made after a growth `S` (now up to a cap of 6, the cap of
  `trailgrow.py`'s least fixed point) is lower when `c * S + p(call) < c +
  p(visit)`, i.e. `p(visit) - p(call) ≥ c * (S - 1) + 1`: difference
  constraints, solvable with `c` the size of the largest stratum exactly when
  every cycle of calls inside a stratum shortens the word (sum of `S - 1`
  negative). With `c` above every potential this is the rank with `S` in
  `{0, 1}`, so nothing is lost. Probe on 150 of the 505 residue machines the
  strata leave: 18 more pass; of the rest 79 have a call inside the stratum
  after an unbounded growth (a recursion that adds cells at every level, so
  the growth is linear in the length and no measure in the length can work)
  and 51 a cycle that does not shorten the word. Lean: `condOK` with the cap
  and scale, `ends_of_len` by strong induction on the measure (the `ℓ`
  and rank inductions fold into it), certificates with `cap := 6` and
  `scale`; the 59 certificates of two samples pass the kernel (7.7 s).
- The pass list with the potential [ran] (5.8 min for the 2,349 non-`typed`
  machines): 4,119 of the 5,836 pass, 3,487 `typed` and 632 `grow` (341 more
  than the growth check alone: 267 by strata, 74 by the potential); 578 of the
  632 are not in the walk list. Trail or walk: 4,398; the residue would be
  1,438. `decidability/data/4x2-trail-pass.tsv`; emitted as 83 parts.
- `lake build TrailBatch` [lean, ran]: all 4,119 certificates of
  `4x2-trail-pass.tsv` pass `decide +kernel` (83 parts, 4,119 `_decided`
  theorems, no errors), on jobe four parts at a time at nice 10 beside two
  other runs: 9.3 min wall, the deps of `Utmost.Trail` included (12 s). On
  the Mac a part of 50 takes about 13 CPU-s, so the batch is about 18
  CPU-minutes. No machine where Python said pass fails in the kernel.

What is left of the trail family on the 5,836 [ran]: 1,717 machines, of
which about 1,250 have no trail table within 120 types on either side (a
probe of 30: all "more than 120 types", often after only 4 to 8
experiments, so the trail language looks non-regular), and the rest a table
whose visits need more than a measure in the length: a call inside a
stratum after unbounded growth (a recursion adding cells at every level), or
a cycle of calls that does not shorten the word.
