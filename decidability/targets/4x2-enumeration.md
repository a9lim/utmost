# `(4, 2)`: the enumeration a class theorem needs

`Decidability.M4N2.decidedBy_of_cores` decides `(4, 2)` once the machines of
two cores are decided: the irreducible machines with a halting transition
that no route accepts, for three states and for four. This note is about the
step from "a certificate for every such machine" to that hypothesis: a walk,
in Lean, over the machines that have to be covered, with a proof that it
leaves none out. It is built and proved for any class, and run on `(3, 2)`,
which it proves a second time.

Marks, on every claim:

- **[L]** proved in Lean in this repository (zero `sorry`, axioms below);
- **[R]** checked by a run, with the range;
- **[H]** argued by hand here;
- **[G]** a guess.

Written 2026-12-25; sections 1, 5 and 7 brought up to date on 2026-12-27,
when the work of branch `enumeration-4x2-wip` was finished and merged
(section 8). Files: `lean/Utmost/Enumerate.lean` (the walk and its
theorems), `lean/Decidability/M4N2/CheckRoutes.lean` (the routes the walk
tests against), `lean/Decidability/M4N2/Witness.lean` (what a table of the
core is filed with), `lean/Decidability/M3N2/ByCore.lean` (the theorem for
`(3, 2)`), `lean/Decidability/M4N2/ByCore.lean` and `Class.lean` (the
theorems for `(4, 2)`), `lean/Enum.lean` (the tool that plans and emits),
`decidability/docket4x2/enumcerts.py` (trail and walk certificates as
terms), Lake targets `M3N2Core`, `M4N2Core`, `M4N2Class` and `enum` in
`lean/lakefile.toml`. None is imported by the
default build: `Utmost.lean` and `Decidability.lean` are as they were, and
`Utmost.Enumerate` and `Decidability.M4N2.CheckRoutes` build with no warning
on their own (`lake build Utmost.Enumerate Decidability.M4N2.CheckRoutes`).

## 1. What is proved

    theorem Utmost.Enum.decided_of_covered
        (syms : List (Symmetry m n)) (dsyms : List Cell.DSym)
        (L : List (Route m n)) (hL : Route.AllSound L) (K : Kind m n κ) (hK : K.Sound)
        (hd : TM m n → Fin m → Tape n → Bool) (chunks : List (Chunk κ))
        (hok : Cell.dsymsOK syms dsyms = true) (hcov : Covered dsyms L K 0 chunks)
        (hend : upTo 0 chunks = (m + 1) ^ (m * n) * Cell.radix m n ^ (m * n))
        (hopen : ∀ M : TM m n, Irreducible M → hasHaltTransB M = true → Normal M →
          Open 0 chunks M → MachineDecidedBy M (hd M))
        (M : TM m n) (hirr : Irreducible M) (hh : hasHaltTransB M = true) :
        MachineDecidedBy M (coreDecide syms L (restOf K (witOf chunks) hd) M)

**[L]**, for every `m` and `n` (both nonzero). Chunks that pass their kernel
checks and reach the last key give a decider that is right on every
irreducible machine with a halting transition, given a decider `hd` for the
tables they leave open (`Open`: a table in a chunk that is a gap, or listed
as a hole). `K` is what a table no route takes is filed with, with its
theorem `hK`; for two symbols it is `Decidability.M4N2.kind proved`
(section 5). `decided_of_closed` is the same with `closedB chunks = true`
(no gap, no hole) in place of `hopen`. Until 2026-12-25 the statement had
certificates of `Cell` and a list `proved` where `K` is. That is more than
`Route.decidedBy_of_core` asks for, since its core also assumes that no
route accepts the machine. Nothing in the file is specific to a class or to
two symbols. `CheckRoutes.lean` and the tool are for two symbols, because
the list of routes is.

    theorem Decidability.M3N2.ByCore.decidedBy :
        DecidedBy (Decidability.M4N2.decide3 c3)

**[L]**, with no hypothesis; `c3` is `Enum.coreDecide` over the emitted
chunks of `(3, 2)`. `lake build M3N2Core`, 195 jobs, no warning. Axioms, as
`#print axioms` gives them:

| | Axioms |
|---|---|
| `Decidability.M3N2.ByCore.c3` | `propext`, `Quot.sound` |
| `Decidability.M3N2.ByCore.decide` (`decide3 c3`) | `propext`, `Quot.sound` |
| `Decidability.M3N2.ByCore.c3_correct`, `decidedBy` | `propext`, `Classical.choice`, `Quot.sound` |
| `Utmost.Enum.coreDecide` | `propext` |
| `Decidability.M4N2.Witness.check`, `Witness.decide` | `propext`, `Quot.sound` |
| `Decidability.M4N2.kind_sound` | `propext`, `Classical.choice`, `Quot.sound` |
| `Utmost.Enum.Chunk.check`, `sweep`, `canonFuel` | `propext` |
| `Utmost.Enum.decided_of_covered` | `propext`, `Classical.choice`, `Quot.sound` |
| `Decidability.M4N2.checkRoutes` | `propext`, `Quot.sound` |

`decide3 c3` takes the theorem of `(2, 2)` as an argument and lists nothing
more, because `Decidability.M2N2.decidedBy` itself depends on `propext` and
`Quot.sound` only.

The decider runs **[R]**: `ByCore.lean` has `#guard`s on the champion of the
class and on six start configurations of `---0RC_0LB1LC_1RA1LB`, a machine
of the core that is not a normal form, and the answers are those of
`utmost run`.

## 2. The design

The existing tables (`Utmost/Cell.lean`) have a row for every one of the
`(2mn + 1)^(mn)` tables of a class and leave most of them by a symmetry to a
smaller code. That is 4.8 million rows for `(3, 2)` and 7 billion for
`(4, 2)`. The walk here reaches one table for each orbit that has to be
covered, and settles everything else on fewer digits.

**The skeleton.** The skeleton of a table keeps, for each cell, only where
it goes: `0` for a halt, `q + 1` for a step to state `q`. Having a halting
transition, having a closed set of states, and the numbering of the states
are properties of the skeleton, so they are decided once for all the
`(2n)^(cells that step)` tables that share it.

**Normal form.** A skeleton is normal if reading its cells in row-major
order from state `0` mentions the states in the order of their numbers, and
has mentioned every state before its row is read (`Enum.scan`, `Normal`).
**[L]** every irreducible machine is a relabelling of a normal one: while
the reading finds a state numbered too high, exchanging it with the number
it should have keeps what was read and makes the read part longer
(`scanLen_lt_of_swap`), and the reading can only get stuck when the states
mentioned so far are closed (`closed_of_stuck`, `not_stuck_of_irreducible`).
`canonFuel` is the decider that follows the exchanges; `canonFuel_correct`.

**Least forms.** A machine still has up to `2m (n - 1)!` normal forms: a
choice of the state called `0`, a reflection, a renaming of the symbols.
Tables are ordered by a key, the skeleton first and the code after it, and a
normal table is left to another when a symmetry of a list takes it to a
normal table with a smaller key (`lowersK`). The proof is an induction on
the key (`descend_correct`) and never needs the least form to be unique.
Because the decider answers at the least form, a route's test does not have
to be invariant under the symmetries.

**The walk.** `skelSweep` walks the tree of skeleton digits and leaves a
subtree as soon as it is not normal; `skelLeaf` drops a complete skeleton
with no halt, with a closed set, or with a symmetry to a smaller normal
skeleton, and keeps the symmetries that fix it; `fillSweep` walks the tables
over a kept skeleton with those symmetries pruning on digits as in
`Cell.sweep`. `sweep_sound` **[L]**: for every normal irreducible machine
with a halting transition and a key in the range, a symmetry lowers it or
the walk hands it to the leaf.

**Rows.** The walk threads a state through its leaves. In a chunk the state
is a list of hints, one number for each table reached, in the order of the
walk: the place of a route in the list of routes, or a number past the list
for a table with a certificate, which is filed under its code in the chunk.
The kernel evaluates the one test the hint names (`leafB`). The tool runs
the same walk compiled with a leaf that collects, so the hints line up with
the kernel's order by construction; a wrong hint fails the check and proves
nothing false. **[R]** on the last chunk of `(3, 2)`: with a hint removed,
a hint added, or the first hint changed to a route that rejects its table,
`decide +kernel` fails; unchanged, it passes.

**The routes of the walk.** The list a row is tested against need not be
the list of the class theorem: any sound list gives a decider for the core.
`checkRoutes` is `routes` followed by `dead-halt` at depths 2, 3, 4, 5, 6,
8, 10, 13, 16 and `sustained` at depths 1 and 2, which accept nothing new
and cost the kernel less where they pass (section 3).

**What the walk reaches** **[R]** (compiled, whole classes, `enum count`):

| Class | Tables | Skeletons | Reached | Skeletons kept |
|---|---:|---:|---:|---:|
| `(2, 2)` | 6,561 | 81 | 212 | 9 |
| `(3, 2)` | 4,826,809 | 4,096 | 34,904 | 90 |
| `(4, 2)` | 6,975,757,441 | 390,625 | 9,991,252 | 1,665 |

34,904 and 9,991,252 are the counts of strongly connected orbits with a
halting transition in section 22 of `4x2-structure.md`, so the walk reaches
one table an orbit. Only "at least one" is proved, and only that is needed.

## 3. Measured on `(3, 2)`

Machine: 18 cores, 128 GB, Lean 4.32.2, other jobs running beside. Kernel
time is user time of `lean` on a module with one `decide +kernel`, less
0.13 s for a module that proves `true = true`.

**The whole proof** **[R]**: `LEAN_NUM_THREADS=8 lake build M3N2Core` from a
tree where only the emitted modules are missing: 182 s wall, 1,333 CPU-s
(1,353 and 1,497 on two earlier runs), largest process 5.2 GB. 144 chunks, 3
to 25 s each, median 11 s. Emitted Lean: 262 KB in 146 files. The existing
proof of the class is 5.6 MB and 1.95 CPU-hours.

**The walk alone** **[R]**: one `decide +kernel` of the walk over the whole
class with a leaf that counts: 24.4 s, 6.9 GB. That is 0.70 ms a table
reached, and it is all that the 4.79 million tables not reached cost:
tables with no halt, reducible tables, tables that are not normal, and
tables a symmetry lowers are never rows.

**A row, by what passes it** **[R]**. Kernel milliseconds a table, on tables
a plan gives to that route (the number probed in brackets). The rows of
`typed` and `window-2` are those of the plan that was built; the others were
timed under a plan with slightly different costs, which gave `typed` 2,614
rows and `window-2` none.

| Hint | Rows in the plan | ms a row |
|---|---:|---:|
| `pushdown` | 15,800 | 0.95 (400) |
| `frontier` | 7,204 | 1.2 (400) |
| `fenced` | 1,906 | 2.0 (400) |
| `one-ink` | 1,196 | 0.9 (400) |
| `one-sided` | 508 | 12.7 (150) |
| `one-turn` | 180 | 3.8 (150) |
| `dead-halt` at 2, 3, 4, 5, 6, 8 | 1,328 | 2.7, 3.8, 5.5, 5.9, 7.0, 9.7 |
| `dead-halt` at 10, 13 | 14 | 7, 57 (7 and 3 rows) |
| `sustained-1`, `sustained-2` | 1,509, 1,779 | 18, 38 (150 each) |
| `window-cell`, `window-1` | 76, 544 | 20, 48 (150 each) |
| `window-2` | 1,099 | 267 (30) |
| `typed` | 1,515 | 547 (30) |
| `carry` | 150 | 409 (60) |
| `sweep` | 20 | 556 (20) |
| certificate | 76 | 227 (all 76) |

Routes no row uses, on tables they accept: `sustained-3` 30 ms (20),
`dead-halt-20` 0.6 to 1.7 s (4 and 20), `dead-halt-16` 0.32 s (20),
`window-3` 1.3 s (4). These rows sum to 1,400 s with the walk; the build
took 1,333 to 1,497.

`typed` and `window-2` are 1,120 of those seconds. **Most of `typed` is its
search** **[R]**: the test runs an unverified search for a typing of each
side and then checks it. With the two typings written into the module and
the kernel left to check them (`Typed.testC`, which is in Lean with its
theorem `Typed.decided_of_certs`), 30 of the 1,515 rows take 9.7 ms each
where they took 547. The chunks do not do this yet (section 5).

## 4. The estimate for `(4, 2)`

`enum plan 4 8 1000` plans every thousandth table of the class (9,991
tables, 4 s); probes time the kernel on rows of that sample.

| Hint | Rows, thousands (sample × 1000) | ms a row **[R]** (probed) | CPU-hours |
|---|---:|---:|---:|
| the walk | 9,991 | 0.6 (three ranges of 10,000) | 1.7 |
| `pushdown`, `frontier` | 3,211, 2,208 | 1.0, 1.0 (120 each) | 1.5 |
| `fenced`, `one-ink`, `absorb`, `one-turn` | 416, 142, 30, 20 | 2.4, 0.9, 1, 3 | 0.3 |
| `dead-halt` at 2 to 16 | 742 | 2.9 to 320 | 1.4 |
| `sustained-1`, `sustained-2` | 865, 761 | 23, 59 (30, 40) | 18.0 |
| `window-cell`, `window-1` | 9, 136 | 38, 62 (9, 40) | 2.4 |
| `typed` | 1,306 | 349 (30) | 126.6 |
| `carry` | 61 | 395 (12) | 6.7 |
| `sweep` | 13 | 2,900 (12) | 10.5 |
| certificate | 71; exact count at most 91,814 | 510, or 1,740 with the tail (below) | 13 to 44 |
| **All** | | | **about 180 to 210** |

- The counts are from a sample of one in a thousand **[R]**, so a kind with
  a thousand sample rows is good to about 3% and `carry` and `sweep` to a
  quarter. Section 22 has the exact counts in route order (`carry` 98,416,
  `sweep` 13,160, 91,814 left); the plan gives a table to the cheapest
  route that accepts it, so its split is different.
- **Certificates** **[R]**. For the 71 sample tables with no route,
  `utmost rank 4 2 --from … --time-limit 30` finds 69 certificates
  (78.7 CPU-s in all) and is cut off on two. The kernel checks 68 of them in
  35 s together, 8.6 GB, and the largest (279 KB of text against a median of
  843 bytes) in about 85 s and 15 GB. At the sample's rate that is one
  machine in 69, some 1,300, that are too heavy to check whole; the
  existing split checks of `Utmost/Cell.lean` are for these, and they are
  not wired to this walk (section 5).
- **With the typings of `typed` in the rows** **[R]**: 14.7 ms a row in
  place of 349 (30 rows of the sample), so 5.3 CPU-hours in place of 126.6,
  and the class comes to **about 60 to 90 CPU-hours**. `typed` with its
  typings written out also passes on all 24 probed rows of each of
  `sustained-1`, `sustained-2`, `window-1` and `window-2` at about 10 ms,
  which would take the 20 hours of those rows to 5 **[R]** on 96 rows,
  **[G]** for the rest.
- **Memory.** A chunk of weight 150,000 peaked at 5.2 GB on `(3, 2)`, so
  eighteen at a time is some 90 GB. On this machine the class is then 10 to
  12 hours of wall time as designed, or 4 to 5 with typings in the rows.

**Emitted Lean** **[H]** from the measured sizes: 10 million hints at three
to four bytes, 35 MB; certificates, 91,814 at 1.6 KB (the sample's mean
without its largest) to 5.9 KB (with it), 0.15 to 0.54 GB; one module a
chunk, 30,000 to 90,000 of them at the present weight. So 0.2 to 0.6 GB as
designed. Typings written as plain terms are 530 bytes a row, 0.7 GB more
for the 1.3 million `typed` rows; a packed form like `Level.ofPacked` would
be several times smaller **[G]**.

**Outside the kernel** **[H]** from the sample: the plan for the whole
class is 4 to 5 CPU-hours of compiled tests (15.7 CPU-s for 9,991 tables);
the certificate search is about 28 CPU-hours at a 30 s limit (1.1 s a
machine) and leaves about 3% to the methods of `4x2-docket.md`.

## 5. What had to change at that scale, and what is done

Section 4 listed five changes the walk needed before `(4, 2)`. As of
2026-12-27 all five are done **[L]** for the Lean and **[R]** for the
runs of section 8; what is left before a full run is at the end.

1. **Rows that carry what a route's search finds.** Done. Chunks are
   generic in a kind of witness, `Enum.Kind` (a check the kernel makes and
   the decider it gives) with its theorem `Kind.Sound`, and `leafB`,
   `Chunk.check_sound`, `restOf` and `witOf` take a hint equal to the length
   of the list of routes to mean "the witness filed under this code". For
   two symbols the kind is `Decidability.M4N2.kind proved` over
   `Decidability.M4N2.Witness`:
   - `typed D K cL cR`: the two typings of `typed` (or of `typed-wide`, or
     any bounds), checked by `Typed.testC`;
   - `carry`, `sweep`: the tables the searches of those routes find,
     checked by `Carry.testC` and `Sweeper.certB` with the routes' bounds;
   - `rank`: a certificate of `Utmost/Cell.lean`;
   - `trail`, `walk`: certificates of the two families
     (`Trail.check`, `Walk.check`), which take most of the core no
     certificate of `Cell` takes;
   - `filed`: a theorem of its own, by code, in `proved`;
   - `via st stInv flip w`: `w` for another machine of the orbit, checked
     at the image.
   `kind_sound` is the theorem; the deciders are on `propext` and
   `Quot.sound`. The tool finds `T`, `W`, `C`, `S` itself (the searches,
   compiled) and reads `rank`, `trail`, `walk` and theorems from files.
   With the witnesses written out the whole of `(3, 2)` takes 233 CPU-s in
   place of 1,333 to 1,497.
2. **Groups of chunks.** Done. The tool writes `MODULE.Part<k>`, one a
   chunk, `MODULE.Group<g>` for every `group` chunks (200 by default) with
   `group<g>_covered` and `group<g>_upTo`, and `MODULE`, which joins the
   groups by `Covered.join` and `upTo_join`. A chunk can also be a gap
   (keys not checked), so a slice of the class is a theorem with the gaps
   as a hypothesis (`Open`).
3. **Heavy certificates.** Done. `enum emit … heavy-out=FILE` writes the
   certificates it leaves as holes for weight; `utmost rank M 2 --certs FILE
   --split-out PROVED --lean MODULE --lean-root lean` cuts each into the
   split checks of `src/cell.rs` (the ones `M2N3` uses) and lists their
   theorems; a second `emit … proved=PROVED` files those tables by theorem.
   Run on three certificates of 10.6 to 26 KB **[R]**, not yet on one of
   the size that makes it necessary (a sample table has one of 455 KB,
   which a trail certificate takes instead).
4. **Certificates for these representatives.** Done, by `via`: the tool
   looks for a certificate or theorem of every kind under each of the 48
   machines of a table's orbit (24 relabellings, each reflected or not) and
   writes the symmetry into the row; the kernel computes the image's code
   and checks the witness there. Tried on `walk` (203 of the 969 machines
   of the walk's pass list are not least normal forms) and on `trail` with
   the reflection.
5. **The weights.** Done for four states: `enum calibrate` measures each
   kind on a sample, one Lean process at a time, the certificates of the
   core apart by kind, and its output is the cost file `costs=` reads. The
   defaults are those of the sample of 2026-12-27. On the slice the build
   took 1.15 to 1.3 times what the weights said; on `(3, 2)`, whose costs
   are older, 1.5 times.

The estimate is now **33 to 37 CPU-hours** of kernel and elaboration for
the four-state core (section 8), down from 60 to 90, before heavy
certificates checked in pieces. `T` is 13 of them.

**What a full run still needs**, none of it engineering in Lean:

- Every table of the core filed: a certificate of `Cell` (the 5 s search
  covered 79,973 of the 85,809 core orbits, but its certificate files are
  not in the repository or on `jobe`, so they are to be searched again,
  about 28 CPU-hours at a 30 s limit by section 4's sample), a trail or
  walk certificate (`enumcerts.py`, 60 ms and 10 ms a machine), or a
  theorem. Any table with none is a hole and `Generated.M4N2Core.Closed`
  is not written. That is the 2,016 machines of
  `decidability/data/4x2-core-remaining.tsv` and the 8 docket machines.
- The plan of the whole class: `enum plan 4` over 9,991,252 tables, about
  4 CPU-hours of compiled tests by the sample (13 CPU-s for 9,991 tables),
  a file of some 700 MB.
- The build: some 14,000 chunk modules and 70 groups, about 1.2 GB of
  emitted Lean (the sample's 1.2 MB a thousandth), on `jobe` with
  `LEAN_NUM_THREADS` set so that the chunks in flight fit in memory (3 GB
  at the most for a chunk of weight 150,000 on `(3, 2)`).
- `lake build M4N2Class` once the emitter has written
  `Generated.M4N2Core.Closed`. It rests on `M3N2Core` (233 CPU-s).

## 6. What failed, or was changed on the way

- **One certificate.** `utmost rank` finds a certificate for 75 of the 76
  tables of `(3, 2)` with no route in 18 s and none for
  `---0LB_1LA1RC_0RC1RB`, nor with more splits, shapes and conflicts in 61
  s. `decidability/data/3x2-certs-docket.txt` has one for it, for this very
  table, and the proof uses it.
- **`dead-halt-20` in the kernel.** It costs 0.6 to 1.7 s a row whatever
  the depth at which the machine passes; hence the shallower depths in
  `checkRoutes`.
- **The heartbeat limit.** The kernel check of a chunk with `typed` rows
  stops at the default `maxHeartbeats` (seen at 25 s of `typed`), so the
  emitted checks set it to 0.
- **The first cost table** was from 20 tables a route, taken from all the
  tables a route accepts and not from those it would be given, and had
  `typed` at 100 ms. The first chunk built took 39 s for a predicted 20.
- **The tool's first collector** pushed onto an array inside the walk; a
  closure held the array, every push copied it, and `(4, 2)` did not finish
  in seven minutes. With a list it takes one second.

## 7. Commands

From the repository root, with `target/release/utmost` built
(`cargo build --release`) and `E=lean/.lake/build/bin/enum` after
`cd lean && lake build enum`.

**`(3, 2)`**, about five minutes in all on an 18-core Mac:

    $E plan 3 > target/3x2-core-plan.tsv
    awk -F'\t' '$5=="-"{print $4}' target/3x2-core-plan.tsv > target/3x2-core-list.txt
    target/release/utmost rank 3 2 --from target/3x2-core-list.txt \
        --certs-out target/3x2-core-certs.txt --out target/3x2-core-missing.tsv
    rm -rf lean/Generated/M3N2Core lean/Generated/M3N2Core.lean
    $E emit 3 target/3x2-core-plan.tsv lean Generated.M3N2Core \
        certs=target/3x2-core-certs.txt holes=target/3x2-holes.tsv
    cd lean && lake build M3N2Core

The plan takes 2 s, the search 3 s, the build 233 CPU-s. `emit` writes
`Generated.M3N2Core.Closed` only if there is no hole; the holes, with the
reason, go to `holes=`.

**`(4, 2)`, the whole run.** As run on jobe on 2026-12-28, by the scripts of
`decidability/docket4x2/classrun/` (paths under `~/Work/utmost`, files in
`target/run42/`): `stageA.sh` (builds, the `(3, 2)` table, the plan),
`stageB.sh` (trail terms for the whole core in 16 processes, walk terms,
`rank` at 5 s for what trail leaves, the first emission for the list of
heavy certificates, their split modules, the emission into `lean/` with
`cuts-out=`), `stageC.sh` (the build), `stageD.sh` (the second emission,
at the same cuts, with what was found later). In short:

    $E plan 4 threads=16 > $R/plan4.tsv                       # 4.5 CPU-h
    python3 classrun/lists.py core $R/plan4.tsv $R/core4.tsv  # key, spec of the core
    enumcerts.py trail <parts of the core> > $R/trail4.tsv    # 16 processes, 15 min
    enumcerts.py walk 4x2-walk-pass.tsv,4x2-walkref-pass.tsv,4x2-walkK-pass.tsv > $R/walk4.tsv
    utmost rank 4 2 --from <core without trail> --time-limit 30 --certs-out $R/certs4.txt
    $E emit 4 $R/plan4.tsv $R/pre Generated.M4N2Core certs=… trail=… walk=… \
        proved=decidability/data/4x2-proved.tsv,decidability/data/4x2-walkw-proved.tsv \
        heavy-out=$R/heavy.txt threads=48                     # 1 minute
    utmost rank 4 2 --certs $R/heavy.txt --split-out $R/heavy-proved.tsv \
        --lean Generated.M4N2Heavy --lean-root lean
    $E emit 4 $R/plan4.tsv lean Generated.M4N2Core certs=… trail=… walk=… \
        proved=…,$R/heavy-proved.tsv holes=$R/holes.tsv cuts-out=$R/cuts.tsv threads=48
    python3 decidability/docket4x2/walkwcert.py --emit decidability/data/4x2-walkw-pass.tsv lean
    cd lean && LEAN_NUM_THREADS=18 lake build M4N2Core M4N2Holes   # M4N2Class with no hole

Every file option takes a comma-separated list. Theorems of hand proofs go
into a `--proved` file by machine, decider, theorem and module, for any
machine of the orbit, and the row carries the theorem. `threads=48` for
`emit` keeps each task's share of the rows small.

**After new witnesses.** A new trail or walk term, a `rank` certificate or a
theorem for a hole: emit again at the cuts of the run
(`decidability/data/4x2-cuts.tsv.gz`, unzipped; the plan is what `plan 4`
gives back), with the new files added to the options, then build. As
`classrun/stageD.sh` does it:

    python3 decidability/docket4x2/extcert.py --emit decidability/data/4x2-extent-pass.tsv lean
    python3 decidability/docket4x2/walkwcert.py --emit decidability/data/4x2-walkw-pass.tsv lean
    python3 decidability/docket4x2/runcert.py --emit decidability/data/4x2-run-pass.tsv lean
    python3 decidability/docket4x2/lexcert.py --emit decidability/data/4x2-lex-pass.tsv lean
    python3 decidability/docket4x2/lpcert.py --emit decidability/data/4x2-lp-pass.tsv lean
    (cd lean && LEAN_NUM_THREADS=12 lake build WalkWBatch ExtentRunBatch ExtentLexBatch ExtentLPBatch ExtentBatch)   # Part44 alone: 33 GB
    $E emit 4 $R/plan4.tsv $R/pre Generated.M4N2Core <options> cuts=$R/cuts.tsv \
        heavy-out=$R/heavy2.txt threads=48
    utmost rank 4 2 --certs $R/heavy2.txt --split-out $R/heavy-proved2.tsv \
        --lean Generated.M4N2Heavy --lean-root lean
    $E emit 4 $R/plan4.tsv lean Generated.M4N2Core <options>,$R/heavy-proved2.tsv \
        cuts=$R/cuts.tsv holes=$R/holes2.tsv threads=48
    cd lean && LEAN_NUM_THREADS=18 lake build M4N2Core M4N2Holes   # M4N2Class with no hole

with `<options>` the certificate, trail, walk and proved files of the run
(`certs=…/certs4.txt,…/certs-docket.txt,…/certs30.txt,…/certs30b.txt
trail=…/trail4.tsv walk=…/walk4.tsv,…/walkK.tsv,…/walkV.tsv
proved=decidability/data/4x2-proved.tsv,decidability/data/4x2-walkw-proved.tsv,decidability/data/4x2-extent-proved.tsv,decidability/data/4x2-run-proved.tsv,decidability/data/4x2-lex-proved.tsv,decidability/data/4x2-lp-proved.tsv`;
the rank certificates of the run are `decidability/data/4x2-certs.txt.gz`).
The emitter writes only the chunks whose rows changed (and the root and
`Holes`), so Lake rebuilds those chunks, their groups and the theorems, at
some 40 s a chunk on jobe. Each row takes its cheapest witness, so a new
file that also covers tables already passing moves those to it and
rewrites their chunks too; cutting a new file down to the holes' orbits
(by `enum key`) keeps the rewrite to the holes. A witness that needs a new
kind in `Decidability.M4N2.Witness` changes every chunk; a family whose
machines each have a theorem (as `WalkWBatch` and `ExtentBatch` do) comes
in by `proved=` without that. A witness the kernel turns down: list its
machine in a file for `drop=`, and its table is a hole again.

**The batches' theorems** come in the same way, as rows of `proved=`:
`classrun/stageF.sh` (the third fold-in, §8) builds one proved file of the
rows of `decidability/data/4x2-*-proved.tsv` on tables of `4x2-holes.tsv`
(`classrun/foldin.py`), builds their modules, then emits twice at the cuts
as stage D does. With no change under the chunks since the run, it touches
only the chunks that hold a hole, and the about 25 that import
`Decidability.M4N2.Special` or `M4N2Free` when the `Utmost` umbrella moves.

**A sample and the costs.** `step=1000` plans every thousandth table (4 s);
`calibrate` writes probes for each kind of row and prints a cost file:

    $E plan 4 step=1000 > target/4x2-core-sample.tsv
    cd lean && .lake/build/bin/enum calibrate 4 ../target/4x2-core-sample.tsv /tmp/cal \
        certs=… trail=… walk=… count=96 > ../target/4x2-costs.tsv

and `costs=target/4x2-costs.tsv` gives them to `plan` and `emit`. `emit`
over a sample plan writes nonsense chunks (the sample leaves tables out)
but its last line, the weight of the rows, is the estimate.

**A slice.** `plan` and `emit` take `lo=` and `hi=`, or
`ranges=LO:HI,LO:HI`; the keys outside are gaps, and `Enum.decided_of_covered`
over the slice holds with the open tables as hypothesis. `enum key 4 SPEC`
prints the key of the least normal form of a machine's orbit, and
`enum orbit 4 SPEC` its 48 machines.

## 8. Notes, 2026-12-27: making the walk ready for `(4, 2)`

Kept as the work went, newest last.

- **What was on `enumeration-4x2-wip`.** Three commits of 2026-12-25 that
  never reached main: chunks generic in a `Kind` of witness (`Enum.Kind`,
  `Kind.Sound`, `Chunk κ` with `gap` and `holes`, `restOf`, `witOf`, `Open`,
  `closedB`, `decided_of_covered` with a hypothesis on what is left open and
  `decided_of_closed` without, `Covered.join`, `upTo_join`);
  `Decidability.M4N2.Witness` with the kinds `rank`, `typed D K`, `carry`,
  `sweep`, `filed` and `via` (a witness for another machine of the orbit,
  checked at the image); `Decidability.M4N2.ByCore` (the class theorem over
  the chunks, under `OpenDecided`) and the Lake target `M4N2Core`; and the
  tool rewritten for all of it (orbit lookup, holes, groups, a cost file,
  `calibrate`), marked "not built". Main had not touched `Enumerate.lean`,
  `Enum.lean` or `ByCore.lean` since, so the branch merged with no conflict;
  `Utmost.Enumerate`, `Decidability.M4N2.Witness` and the tool `enum` all
  build as they stand.
- **Trail and walk as kinds of witness.** `Witness.trail (c : Trail.Cert m 2)`
  and `Witness.walk (c : Walk.Cert m 2)`, checked by `Trail.check` and
  `Walk.check`. `Walk.decide` takes the proof of its check, so the decider
  of a `walk` witness is `if h : Walk.check M c = true then Walk.decide M c h
  else false`; the kernel never evaluates it. `Witness.decide` and
  `Witness.check` stay on `propext` and `Quot.sound` (`#print axioms`).
- **Certificates as terms.** `decidability/docket4x2/enumcerts.py` writes a
  machine, a tab and a one-line term of `Walk.Cert m 2` (from the side and K
  of a walk pass list, by `walkcert.py`) or `Trail.Cert m 2` (the first side
  `trail.py` and `trailground.py` pass, by `trailcert.py`). About 10 ms a
  machine for walk and 60 ms for trail. The tool reads them with `walk=` and
  `trail=`, and files a table with whatever is on file for any machine of
  its orbit (`via` when it is another one), taking the cheapest by cost:
  `rank` by `rank/kb`, `walk` by `walk/kb`, `trail` by `trail/kb`.
- **Two bugs in the unbuilt tool**, found on the first emit: the doc comment
  of `proved_ok` stood before its `set_option … in` (a parse error), and
  `emit` worked out every row of the plan even when slicing, and counted
  them in its summary. Both fixed.
- **A slice of `(3, 2)`** [R]: `enum plan 3` (2 s wall; 6,869 rows now go to
  `T`, the typings of `typed` written out, since they are the cheapest for
  the kernel; 67 to `-`, all of which `utmost rank` certifies in 3 s), then
  `enum emit` over two ranges of keys (501 tables: routes, 106 `typed`,
  4 `carry`, 3 `sweep`, 5 `rank`) with `weight=20000 group=3`: 7 chunks (3
  gaps), 3 groups. `lake build Generated.M3N2Slice`: chunks 0.4 to 1.6 s
  each, 4.9 CPU-s for all 13 modules, against 2 s the weights predicted.
  `Enum.decided_of_covered` over `Generated.M3N2Slice.chunks` with the
  open tables as hypothesis typechecks (scratch module), on `propext`,
  `Classical.choice`, `Quot.sound`.
- **A slice of `(4, 2)`** [R]: `enum plan 4` over four ranges of keys
  around walk machines (22,528 tables in 16 s wall, 57 CPU-s), narrowed in
  `emit` to ±300,000 keys around each: 1,344 tables, 48 of the core. For
  those, `utmost rank 4 2 --time-limit 20` finds 40 certificates (33 s wall),
  `enumcerts.py trail` 41 trail certificates (2.4 s), and the walk pass list
  holds 6. `enum emit … weight=60000 group=2`: 15 chunks (5 gaps), 8 groups,
  2 holes (no certificate of any kind), rows filed as 386 `typed`, 9
  `carry`, 1 `sweep`, 28 `rank`, 10 `trail`, 6 `walk`, 2 `filed` (Free7
  and M32 of `4x2-proved.tsv` fall in the slice). `lake build
  Generated.M4N2Slice`: 34 CPU-s, 8.5 s wall, chunks 0.7 to 7.1 s, largest
  process 2.6 GB; the weights predicted 21 s.
- **`via` for trail and walk** [R]: certificates made for another machine of
  the orbit (a state relabelling with the reflection, side `R` for the walk
  where the pass list says `L`) of two walk tables and two trail tables;
  `emit` files them as `.via [2, 1, 0, 3] [2, 1, 0, 3] true (.walk …)` and
  `(.trail …)`, and the four chunks pass in the kernel (0.5 to 1.6 s).
- **The whole of `(3, 2)` again, on the new rows** [R]: `enum emit 3` with
  the 67 certificates, 21 chunks, one group, no hole, so
  `Generated.M3N2Core.Closed` is written; `lake build M3N2Core` on this Mac:
  233 CPU-s, 28 s wall, chunks 4 to 13 s, largest process 3.1 GB, and
  `Decidability.M3N2.ByCore` builds with its `#guard`s, the decider on
  `propext` and `Quot.sound`. The build of section 3 took 1,333 to 1,497
  CPU-s; the factor of 5.7 is the typings and tables written into the rows
  (6,869 `T`, 158 `C`, 15 `S`, 1 `W`). The weights predicted 151 s, so they
  are 35% low here, as they were before.
- **`Decidability.M4N2.ByCore` over a `(4, 2)` slice** [R]: the slice emitted
  as `Generated.M4N2Core` (10 chunks at the default weight, 2 holes) and
  `lake build M4N2Core`: the theorems of the class under `OpenDecided`
  build on the new `M3N2Core` (15 s wall). `c4` on `propext` and
  `Quot.sound`. A new module `Decidability.M4N2.Class` (Lake target
  `M4N2Class`) states `decidedBy` with nothing assumed, from
  `Generated.M4N2Core.closed`; it typechecks against a stand-in for that
  module, and does not build until the emitter writes the real one.
- **Heavy certificates** [R]: `utmost rank M 2 --certs FILE --split-out
  PROVED --lean MODULE --lean-root ROOT [--split-weight W]` (new) searches
  nothing and gives every certificate of `FILE` the split modules of
  `src/cell.rs` (`<MODULE>.Split<code>`, checks cut at `W`, 150,000 if not
  given) and a line in `PROVED` in the format of `--proved`. `enum emit`
  writes the certificates it leaves as heavy holes to `heavy-out=FILE`, and
  a second `emit` with `proved=PROVED` files those tables by theorem
  (`filed`, `via` if the certificate is for another machine of the orbit).
  Tried with `heavy=10000` on the slice: 4 heavy, 3 of them (10.6 to 26 KB)
  split at `--split-weight 20000` into 21 modules, and the three tables
  pass as `.filed` (23 CPU-s for all 87 modules). The fourth, 312 KB, was
  left out for the Mac's sake; the split checks are those `M2N3` builds
  with (pieces of 1.1 to 2.7 GB).
- **Elaboration counts too.** The first calibration of `walk` rows stopped
  at `maxHeartbeats` in the elaborator, on the `def` of 72 certificates
  (862 KB). Emitted chunk `def`s and probes now set `maxHeartbeats 0` as
  well as their theorems. Elaborating those 72 terms alone takes 17 s of
  the 34 s their probe takes; for 64 `trail` terms it is 4 s of 56, for 66
  `rank` terms 0.8 s of 38.
- **Calibration of `(4, 2)`** [R], on the sample of every thousandth table
  (`enum plan 4 step=1000`, 9,991 tables, 4 s wall) and its 69 tables of the
  core (`utmost rank` certifies 67 at 20 s, `enumcerts.py trail` 64; no
  walk machine falls in the sample, so `walk` was calibrated on 72 of the
  969 of its pass list, 203 of which are not least normal forms and go in
  by `via`). Per row, kernel and elaboration together: `T` 19 ms, `C`
  32 ms, `S` 1.17 s, `pushdown` 1.4 ms, `frontier` 1.6 ms, `dead-halt` at
  2 to 8, 3.5 to 16 ms; `rank` 580 ms (6,588 units a KB), `trail` 875 ms
  (5,840 a KB), `walk` 479 ms (799 a KB). The certificate probe of the
  first run held a 455 KB certificate and reached 29 GB before it was
  stopped; `calibrate` now leaves out what `heavy` leaves out. These costs
  are the defaults for four states now.
- **Calibration again, one probe at a time** [R]. Probes side by side on
  this Mac (6 performance and 12 efficiency cores, other lanes building)
  slowed each other: `T` came to 19 ms a row with sixteen at once and 14 ms
  alone. `calibrate` now runs `jobs` probes at a time, one by default. With
  `count=96`: `pushdown` 1.1 ms, `frontier` 1.3, `fenced` 2.5, `one-ink`
  0.9, `dead-halt` at 2 to 8, 2.9 to 13.7, `T` 14.3 (96 rows), `C` 33 (66),
  `S` 1.1 to 1.6 s (the same 10 rows in three runs: the noise of this
  machine). Those are the defaults for four states now (`S` at 1.3 s).
- **The estimate for `(4, 2)` with these costs** [R on the sample, G for
  the class]: the sample's rows weigh 2,071,757 units, 104 CPU-s, so the
  class is about 29 CPU-hours by the weights; with the slice's measured
  ratio (1.15 to 1.3 of the weights) **33 to 37 CPU-hours**, of which `T`
  is some 13 (3.1 million rows at 14 to 15 ms), `S` 3.6, the routes 5, and
  the tables of the core 7 to 8 (47 of the sample's 69 by `rank`, 20 by
  `trail`, 1 hole). Not counted: heavy certificates checked in pieces, and
  about 0.2 s a module for some 14,000 chunk modules at weight 150,000
  (0.8 h).

### 2026-12-28: the whole of `(4, 2)` on jobe

- **Theorems carried in the witness** [L]. A table filed with a theorem of
  its own used to name its code in `kind proved`, a list every chunk's check
  reads, so one new theorem changed every chunk. `Witness.thm code d h`
  carries the decider and the proof; its check compares codes, and
  `Witness.ofThm thm code (by decide +kernel)` makes one from a theorem about
  a machine. The emitter writes `filed` rows this way, the chunk imports the
  theorem's module, and the list `proved` is empty. The 43 machines of
  `4x2-proved.tsv` (the 8 of `Hard/`, 22 of `Special`, 4 of
  `SpecialLabelled`, 3 of `M4N2Free`, 1 of `M4N2FreeMore`, 5 of `Docket/`)
  are filed that way; on the slice, Free7, M32 and `M4N2Free.m27` pass as
  such rows.
- **The class given deciders for its holes** [L]. `ByCore.OpenDecided` asks
  that `hd`, which answers `false`, be right on every table left open. A
  table of the core has a halting transition and halts from some
  configuration, so with a hole the hypothesis is false and the theorem
  says nothing. `ByCore.c4With h` takes the decider of the open tables as a
  parameter, and `decidedBy_of_openBy` is the class theorem for any `h` that
  decides them. The emitter writes `Generated.M4N2Core.Holes` when there is
  no gap: `holes`, the codes, with `gapFree` and `holes_eq`
  (`Enum.holesOf chunks = holes`), both by `decide +kernel`, and
  `Decidability.M4N2.Holes.decidedBy_of_holes` (target `M4N2Holes`) states
  the class given only that `h` decides the machines whose codes are in
  `holes`. Typechecked on the slice against a stand-in for `gapFree`;
  `holes_eq` passes there in the kernel.
- **Stable cuts** [R]. `emit … cuts-out=FILE` writes where each chunk ends;
  `emit … cuts=FILE` cuts there instead of by weight, so a later emission
  with more witnesses changes only the chunks whose rows change, and the
  emitter leaves a module unwritten when its text is the same. On the
  slice, dropping one trail row (`drop=FILE`, machines whose tables become
  holes) rewrote one chunk, and `lake build M4N2Core` rebuilt that chunk,
  its group, the root and `ByCore` (2 s).
- **Choice is gone** [L]. After main's choice lane and trail lane:
  `kind_sound`, `checkRoutes_sound`, `Enum.decided_of_covered` and, on the
  slice, `ByCore.c4`, `c4With`, `decidedBy_of_openBy`, `decidedBy_of_open3`
  and `decidedBy_of_closed` all rest on `propext` and `Quot.sound`; so do
  `M3N2.ByCore.c3_correct` and `decidedBy` (the new `M3N2Core` on the Mac:
  248 CPU-s, 35 s wall).
- **Trail rows are cheaper** [R]: with `allT` reading its list once, 67
  trail terms of the sample's core (from the new `enumcerts.py trail`, which
  finds 67 of the 69) take 164 ms a row, 1,120 units a KB, against 580 ms
  for `rank`. So the run takes trail first for the whole core and searches
  `rank` certificates only for what trail leaves, at a 5 s limit, leaving
  out the 5,836 the 5 s search had failed on.
- **The plan of the whole class** [R], on jobe at 16 threads, nice 19 beside
  luna's film encoding for part of the time: 9,991,252 tables, 1,741 s wall,
  16,298 CPU-s (4.5 CPU-hours), 4.6 GB. By kind: `T` 3,908,979, `pushdown`
  2,674,228, `frontier` 1,699,886, `fenced` 578,952, `dead-halt#0` 301,144,
  `dead-halt#1` 142,160, `C` 104,657, `dead-halt#2` 97,927, `one-ink`
  86,702, the core (`-`) **85,809**, the count `structure 4 2 --core` gave,
  `one-turn` 74,348, `dead-halt#5` 70,290, `dead-halt#3` 62,030,
  `dead-halt#4` 58,434, `absorb` 33,100, `S` 11,398, `W` 1,151, and 57 rows
  of the windows. The file is `target/run42/plan4.tsv` on jobe, 628 MB, not
  in the repository; it is deterministic, so a second `plan 4` gives it back.
- **Witnesses for the core** [R], on jobe, nice 19. `enumcerts.py trail` in
  16 processes over the 85,809 core tables: **81,337** have a trail term
  (14.5 minutes wall; the slowest part decides it), 215 MB of terms. The walk
  terms of both pass lists, 1,435, in 29 s. `utmost rank` at 5 s, 16
  threads, on the 2,754 core tables that have no trail term and are not
  among the 5,836 the old 5 s search failed on: 2,630 certificates, 102 s
  wall, 1,121 CPU-s. Of the 2,630, 15 are heavier than 60 KB with nothing
  else on file (62 to 625 KB); `utmost rank --split-out` made 15 modules of
  split checks of them, filed by theorem.
- **Three stack overflows in the tool** at ten million rows: `Array.filter`
  of the plan, then `for` over the rows in the cutting loop, both compiled
  as generic folds (`lean_apply` frames per row) and not loops. `readPlan`
  now reads a line at a time, and the filter, the cutting and the list of
  heavy certificates are tail calls (`keepRows`, `cutRange`, `cutAt`,
  `heavyLines`), which the compiler makes loops. gdb on jobe gave both
  backtraces. Eight slices of the plan had each emitted fine.
- **The emission** [R]: 9,991,252 tables in **14,375 chunks** and 144 groups,
  weight 2,117,132,638 (105,856 CPU-s, 29.4 CPU-hours, by the Mac's costs),
  1.59 GB of Lean, 51 s wall and 717 CPU-s at 48 tasks, 6.9 GB. **1,186
  holes**, all with no witness on file. Of the 1,550 orbits of
  `4x2-remaining-after-walkref.tsv` 1,062 are holes and 488 passed (trail's
  growth check, the walk, hand proofs); the other 124 holes are tables the
  5 s search had certified before and missed this time at nice 19 beside
  other jobs, which a 30 s search is retrying.
- **The build** started 04:12 jobe time: `lake build M4N2Core M4N2Holes`,
  14 Lean processes. jobe is an i9-12900K (8 performance cores with two
  threads each, 8 efficiency cores), and a chunk takes 13 to 18 s there
  beside the other lanes against the Mac's 7.4 s by weight; 1.25 GB a
  process, 2.5 GB at the most so far.
- **Rank at 30 s** [R]: on the 124 lapsed holes and a random 48 of the
  others, 6 threads, 347 s wall: 118 certificates, 103 of the 124 and **15
  of the 48**. So the old set of 5,836 "uncertified at 5 s" was never tried
  longer, and about a third of what is left of it has a certificate at 30 s.
  The other 1,014 holes are being searched the same way. The walk at K = 13
  or 15 (25 machines, `4x2-walkK-pass.tsv`, plain walk terms by
  `enumcerts.py walk`, one of 2.2 MB) and the ranked walk (60 machines,
  theorems of `Generated.WalkW.Part<p>`, filed by
  `decidability/data/4x2-walkw-proved.tsv`) take 82 holes more. All of it
  goes in by a second emission at the cuts of the first, which rewrites
  only the chunks that hold those tables (`target/run42/stageD.sh`).
- The build was restarted at 04:18 with 18 Lean processes once memory was
  seen to be no limit (14 processes held 17 GB); Lake kept the 228 chunks
  already built.
- **The second emission** [R], 04:54 to 05:10, with the build stopped at
  1,373 chunks. First the families' own modules: `walkwcert.py --emit` and
  `extcert.py --emit`, then `lake build WalkWBatch ExtentBatch` at 12
  processes, **all pass**, 577 s wall, 4,577 CPU-s, peak 32 GB (the one
  extent part of `1LA0RB_1RC0LC_1LD0RA_1LB---` alone; it pushed jobe into
  swap beside the WalkW parts at 15 GB, and was paused with `SIGSTOP` until
  they were done; `pkill -STOP -f PATTERN` sent through `ssh` stops the
  remote shell too, whose own command line holds the pattern, so a pid or a
  process group is the safer handle). Then the emission at the cuts of the
  first, with the new files cut down to the holes' orbits (58 of the 60
  WalkW machines, 400 of the 604 extent machines, 24 of the 25 walk terms
  at larger K, and the 118 certificates at 30 s): **623 holes**, all
  without a witness on file, none new; 34 certificates heavier than 60 KB
  split; **489 chunk files written** of 14,375; 193 s wall and 1,492 CPU-s
  (jobe in swap). The build restarted at 05:10.
- **Rank at 30 s on the rest** [R]: the other 1,014 holes of the first
  emission, 6 threads, 3,679 s wall, 21,918 CPU-s: 232 certificates (23%),
  94 of them for tables still open after the second emission.
- **The third emission** [R], 05:31 to 05:37, the build stopped after 717
  more chunks: **529 holes**, all without a witness on file; 59 heavy
  certificates split (the largest 823 KB); **88 chunk files written**; 215 s
  wall. `4x2-cuts.tsv.gz` holds the cuts.
- **Memory of a chunk**: most take 1 to 2.5 GB, but `Part1997` (83 typed
  rows, 8 trail, 11 carry, 2 sweep, 210 KB) took 17 GB and 183 s, and jobe
  was down to 8 GB free beside the extent lane's probes. The longest rows
  of the emission are walk and via terms of up to 376 KB (`Part14049`,
  `Part6200`); `Part1800`, with one of 308 KB, took 103 s. A guard beside
  the build (`classrun/memguard.sh`) pauses the largest Lean process under
  5 GB free and resumes it over 25 GB.
- **Rank at 180 s** [R] on the 21 tables the old 5 s search had certified
  and the run's 5 s and 30 s searches had not: 3 certificates, 289 s wall
  at 4 threads.
- **The fourth emission** [R], 06:01 to 06:14, the build stopped after 1,185
  more chunks: the extent lane's second round changed `Utmost/Extent.lean`
  (new certificate fields) and the parts, 719 rows in 67 parts, so
  `4x2-extent-proved.tsv` was written again from the new modules (theorem
  names by row are the same, parts are not) and cut down to the orbits the
  first selection had (400) and the holes of the third emission (84 more).
  `ExtentBatch` on jobe, **all pass**: 66 parts at 12 processes, 227 s wall,
  2,656 CPU-s, peak 12.8 GB; then `Part44` alone, 165 s, 32.9 GB. The
  emission: **445 holes**, all without a witness on file; **331 chunk
  files written**; 186 s wall. The merge also touched `Utmost.lean`, which
  `Decidability.M4N2.Special` imports whole, so the 19 chunks that file a
  `Special` theorem are rebuilt with it.
- **The holes** are `decidability/data/4x2-holes.tsv` (the same codes as
  `Generated.M4N2Core.holes`); `4x2-certs.txt.gz` holds the run's 2,983
  rank certificates (2.0 MB). Of the 445, 21 had a certificate from the old
  5 s search that none of tonight's searches found again on a loaded jobe;
  6 of those are still open (3 have a certificate at 180 s, 12 an extent
  theorem). The other 439 are all in `4x2-core-open.tsv`.
- The build restarted at 06:16 with 12 Lean processes while luna's film
  job runs (12 cores at nice 10, 16 GB), to go back to 18 after it.
- **The fifth emission** [R], 07:44 to 07:51, the build stopped after 2,517
  more chunks: the walk with a tail cap of 1000 (`4x2-walkV-pass.tsv`, five
  holes; `enumcerts.py walk` now passes a pass list's cap and steps
  through). **440 holes**; 6 files written (the five chunks and `Holes`).
  The build restarted at 07:51, 12 processes beside the film.
- **Memory ran out on jobe at 08:27 and 08:31.** The film job had 13 pages
  up and a tmpfs held 12 GB, and the chunks of keys near `Part6500` take 2
  to 6 GB each. The guard as it was paused the largest Lean process each
  time free memory fell under 5 GB, and kept on until all twelve were
  paused: 44 GB held, none able to finish and free any. luna's agent saw it
  and left a note on the board. The build was ended at 08:51, 964 more
  chunks in. The guard now ends the largest chunk process (`SIGTERM`)
  under 4 GB free: Lake records that chunk as failed and goes on, and a
  later `lake build` at a smaller width builds it. Its list is
  `target/run42/memguard-ended.txt`.
- **Built** [R], 14:01 on jobe: `lake build M4N2Core M4N2Holes`, "Build
  completed successfully (15160 jobs)". The chunk build ran 04:12 to 13:54
  in nine starts (five for emissions, the rest for width and the memory
  incident), at 12 to 18 processes and nice 19 beside the film and the
  other lanes; then stage E (`classrun/stageE.sh`) built at 8 processes the
  six chunks the guard had ended, their four groups, the root (48 s), `ByCore`
  and `Holes` (10 s each, 13 GB each), 390 s in all. `Part6982` (148 typed
  rows, 13 carry, 8 trail, 3 walk, one of them the 62 KB term of the walk at
  cap 1000) took **35 GB and 306 s**; the next largest were 15 GB and less.
  14,500 chunk builds in all (125 rebuilt after an emission), 426,706
  process-seconds, about 101 CPU-hours by the last run's ratio of user time
  to process time (0.85), against 29.4 by the Mac's costs. The oleans of
  `Generated/M4N2Core` take 75 GB, `lean/.lake` 106 GB in all.
- **The theorem**: `Decidability.M4N2.ByCore.decidedBy_of_holes`, with 440
  holes (`decidability/data/4x2-holes.tsv`). `#print axioms`
  (`classrun/axioms.lean`): `decidedBy_of_holes`, `c4With`,
  `Generated.M4N2Core.covered`, `upTo_chunks`, `gapFree`, `holes_eq` on
  `[propext, Classical.choice, Quot.sound]`; `Decidability.M4N2.decide`,
  `M3N2.ByCore.decide`, `decidedBy`, `c3_correct`, `kind_sound`,
  `checkRoutes_sound`, `decided_of_covered` on `[propext, Quot.sound]`,
  `mem_holesOf_of_open` on `[propext]`. The choice comes from one theorem a
  row files, `Decidability.M4N2.Docket.Zigzag1.decided`: every other hand
  proof of `4x2-proved.tsv` (42), the 59 split certificates, and samples of
  the extent and ranked-walk theorems rest on `propext` and `Quot.sound`.
  It sits in a proof field of `Witness.thm`, so the decider stays
  computable; a choice-free proof of zigzag 1, or its row dropped (441
  holes), makes the whole theorem choice-free.
- **For the next emission**: 393 chunks import an extent part (all 67
  parts); a change to `Utmost/Extent.lean` rebuilds all of them, the extent
  parts and the root's dependents. The oleans of the run are on jobe only,
  so the next emission is a jobe job: about 15 minutes for the extent parts
  (one alone at 33 GB), 400 to 500 chunks at some 40 a minute, then the
  root, `ByCore` and `Holes` (about 2 minutes).
- The whole run, stage A at 03:02 to stage E at 14:01, 11 hours on jobe;
  about 124 CPU-hours (the plan 4.5, trail terms 4, rank 7, emissions 5.4,
  family batches 2, the build 101).
- **The fold-in** [R], from 14:08 on a quiet jobe, after main's sweeps lane
  (`Cert.sim` in `Utmost/Extent.lean`, extent rows 720 to 772), the run
  classes (`4x2-run-pass.tsv`, `runcert.py`, theorems in
  `4x2-run-proved.tsv`) and zigzag 1 without choice. `4x2-extent-proved.tsv`
  was written again from the 95 parts of 772 rows (rows keep their names);
  the selection is the orbits of the earlier one and the holes, 537 rows,
  53 of them new holes; the 36 run-class rows are all holes, 6 of them also
  extent rows. `rank` at 120 s on an idle jobe found nothing for the six
  tables the old 5 s search had certified: it stops after 16 s with no
  rank, so those certificates were of an older search than tonight's.
  `WalkWBatch ExtentRunBatch` and the extent parts at 12 processes, all
  pass, 366 s wall, 4,556 CPU-s, 12.8 GB; `Part44` alone, 168 s, 32.9 GB.
  The emission: **357 holes**, all without a witness on file; 81 chunk
  files written; the 393 chunks that import an extent part rebuild with
  them, and the one that files zigzag 1.
- **Built** [R], 14:51: the chunk build 14:25 to 14:50 rebuilt 466 chunks
  (1,516 s wall, 17,694 CPU-s at 18 processes, peak 15.8 GB, no chunk
  ended by the guard), then the root, `ByCore`, `Holes` and `M4N2Holes`;
  "Build completed successfully (15199 jobs)". **`decidedBy_of_holes` with
  357 holes**, and `#print axioms` (`classrun/axioms.lean`):
  `decidedBy_of_holes`, `c4With`, `Decidability.M4N2.decide`,
  `M3N2.ByCore.decide`, `decidedBy`, `c3_correct`, `kind_sound`,
  `checkRoutes_sound`, `decided_of_covered`, `Generated.M4N2Core.gapFree`,
  `holes_eq`, `covered` and `upTo_chunks` all on `[propext, Quot.sound]`;
  `mem_holesOf_of_open` on `[propext]`. With zigzag 1 by `Bool.or_false`
  the whole theorem is choice-free.
- **The second fold-in** [R], 15:34 to 15:47 on a quiet jobe: ExtentLex
  (25 machines, `Utmost/ExtentLex.lean`, `4x2-lex-proved.tsv`) and the
  extent family with weights by a linear program (59, `4x2-lp-proved.tsv`),
  all 84 rows on holes, 75 holes in all. The family batches (WalkW,
  ExtentRun, ExtentLex, ExtentLP and the extent parts, 166 jobs) pass, 124 s
  wall, 1,169 CPU-s, 14 GB; `Part44` was up to date. The emission: **282
  holes**, all without a witness on file; 74 chunk files written, 73 chunks
  rebuilt in 194 s wall and 1,871 CPU-s; "Build completed successfully
  (15225 jobs)". `#print axioms` gives the same as at 357:
  `decidedBy_of_holes`, `c4With`, `Decidability.M4N2.decide`, the `(3, 2)`
  pieces, `kind_sound`, `checkRoutes_sound`, `decided_of_covered`,
  `gapFree`, `holes_eq`, `covered` and `upTo_chunks` on `[propext,
  Quot.sound]`, `mem_holesOf_of_open` on `[propext]`.
- **The third fold-in** [R], 2027-01-01, 21:34 to 22:44 jobe time, beside
  another team's GPU job, as a systemd unit capped at 35 GB and 12 cores at
  nice 15 (`classrun/stageF.sh`, log `target/run42/stageF.log`): the 259
  holes that 36 batch files closed (286 rows, one per machine kept), their
  221 modules and the emitted families they use (18 copied from the Mac,
  Refine emitted from its certificates, byte-identical to the checked-in
  rows). jobe was at e59f11b, 1,460 commits back; under the chunks only the
  `Utmost` umbrella had changed.
  - The first try ended in nine minutes: 12 family modules at once passed
    the cap, and systemd stops the unit on an OOM kill by default. Some hand
    modules are large (`Counters/NestedAT2O1Cc.lean` 14 GB, another 9 GB),
    so the families now build 6 wide, then 3, then 1, with
    `OOMPolicy=continue` so a kill fails one module. At 6 three modules were
    ended (`Bouncers.B5`, `ExtentMac.Part2`, `ExtentTail.Part7`), at 3 all
    passed: 1,202 jobs, 1,925 s wall at 6 and 259 s at 3.
  - The emission before the heavy split: 82 holes, the 23 and the 59 heavy
    certificates not yet split (as stage D's 341 were 282 and 59); the heavy
    list was stage D's, so `Generated.M4N2Heavy` stayed. The emission:
    **23 holes**, the 23 of `4x2-holes-left.tsv`, all without a witness;
    225 chunk files written (292 s and 326 s wall at 12 threads).
  - The build at 12 ended one chunk at the cap (`Part12581`), 545 s wall;
    at 6 the rest, "Build completed successfully (16406 jobs)", 165 s.
    `#print axioms` (`classrun/axioms.lean`): `decidedBy_of_holes`, `c4With`,
    `Decidability.M4N2.decide`, the `(3, 2)` pieces, `kind_sound`,
    `checkRoutes_sound`, `decided_of_covered`, `gapFree`, `holes_eq`,
    `covered` and `upTo_chunks` on `[propext, Quot.sound]`,
    `mem_holesOf_of_open` on `[propext]`, as at 282. All nine OOM kills of
    the night were in the unit's own memory group.
