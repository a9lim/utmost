# (4, 2) clean-up: dead routes, near-duplicates, helpers to `Utmost/` (2026-12-31)

Lane of the clean-up batch covering `4x2-unify.md` §3.5 (dead routes) and §3.6
(near-duplicates, machine-free helpers). One entry per item as it finishes: what changed,
lines before and after, what was built.

## 1. Dead routes (§3.5) — done

- Deleted `lean/Utmost/WallReturn.lean` (697) and `Heavy/Depth.lean` (43); dropped the
  `Utmost.WallReturn` import from `lean/Utmost.lean`.
- `Heavy/H7.lean` 151 → 35: kept `hwf`, `code_eq`, and `walkB` (B on a blank with nothing to
  its left is closed), which replaces the `StepPotential.Entered`-shaped `walkers` that
  `H7/Decided.lean` called twice as `walkers sB _ (by decide)`. Removed `cond`, `Returns`,
  `frontierSettles_of_returns`, `decided_of_returns`, `certR`, `validR`, `Wall`, `Wall000`,
  `No000` and their lemmas.
- `Heavy/H21.lean` 149 → 43 and `Heavy/H29.lean` 153 → 44: kept `machine`, `sA..sD`,
  `code_eq`; removed the whole `Depth` route. Import `Utmost.Exempt` + `Utmost.Cell` in place of
  `Heavy.Wall` + `Heavy.Depth` (downstream `Tape.lean`s need Exempt's `Rank.reaches_of_reaches`,
  `machineDecidedBy_of_reaches`, which they had through HeavyReturn).
- `Heavy/H63.lean` 119 → 63: kept `machine`, `machineClosed(_check)`, `sA..sD`, `hwf`,
  `closed_A` (used by `H63/Tape.lean`), `code_eq`; removed `cond`, `walkers`, `Returns` and the
  three `*_of_returns` theorems.
- `HeavyBatch.lean`: dropped 11 `#print axioms` lines for removed names, added `H7.walkB`.
- `Utmost.HeavyReturn` stays: #18, #40, #44 use it through `Heavy/Wall.lean`.
- Docs: `docs/STATUS.md` (three passages rewritten to the current state), `lean/README.md`
  (HeavyReturn's worked cases are now #18/#40/#44), removal notes in
  `targets/4x2-steppot.md` (§§7, 9, 10.3, 10.4), `4x2-heavy-nest.md`, `4x2-heavy-depth.md`.
- Net: −1,139 lines of Lean (1,182 deleted, 43 inserted).
- Built: `lake build HeavyBatch` — `Build completed successfully (64 jobs)`; all 45
  `#print axioms` lines are subsets of `[propext, Quot.sound]`.

## 2. `Ret`/`Hlt` of #44, #40, #18 (§3.6) — done

- The ~65 verbatim lines (`Sym`, `hd0`, `sym_cases`, `hd0_nil`, `Ret`, `Hlt`, `ret_L`, `ret_RL`,
  `ret_RRL`, `hlt_now`, `hlt_R`, `hlt_RR`) now sit once in `Heavy/Wall.lean`, over any
  `M : TM m 2`. Each file keeps `abbrev Ret := Wall.Ret machine` and `abbrev Hlt := Wall.Hlt
  machine` (the file's own name shadows the opened `Wall.Ret`, so every use reads as before).
- Lines: H44 540 → 476, H40 663 → 601, H18 1,129 → 1,070, Wall 160 → 236. Net −109.
- Built: `lake build HeavyBatch` — `Build completed successfully (64 jobs)`, 45 axiom lines, all
  within `[propext, Quot.sound]`.

## 3. #28's detour simulation (§3.6) — done, with no new helper

- The generic theorem already existed: `Utmost.halts_iff_of_simulation` (`Utmost/Simulation.lean`,
  many-steps-to-one simulation, written for the universality side). `N28.halts_iff` now applies
  it with `R a b := b = a ∧ Inv a`, in place of the hand-rolled `run_succ'`, `halts_34_of_28`
  (strong induction) and `halts_28_of_34`. `Inv`, `inv_step`, `sim` and the decider are
  unchanged.
- Lines: `Narrow/N28.lean` 194 → 162 (−32).
- Built: `lake build Narrow2Batch` — `Build completed successfully (126 jobs)`; `N28.decide28`
  and `N28.decided` on `[propext, Quot.sound]`, no axiom line outside that set.

## 4. T22/T23 (§3.6) — done

- New `Zigzags/T22T23.lean` (553 lines): `machine (e : Bool)` (`D0 → 0R(if e then C else B)`,
  T23 for `e = true`), `N e` (the right escape added under `bif e`, so `N false`/`N true` reduce
  by `rfl` to the old per-file `N`s and every `change`/`show` in the files still goes through),
  `G`, `hs`, `g_N`, the seven steps but `D0`, the views `Al`…`AV` and their lemmas but `dr0`,
  `br0'`, the left-sweep tokens (`eat`, `blk`, `hlt`, `turn`, `tokL`, `psi`, `lsweep`), `t1`,
  `t0`, `pend`, `phalt`, all of `free`/`psi`/`iso`/`forms`/`lparse`/`val`/`len1`/`allZero`
  algebra, `decomp`, `fin4_cases`; and the last layer as theorems over the machine's own
  lemmas: `main`/`a_any`/`cl_any` from `Phase e`, `all_reach`/`reaches_all` from `Right e`,
  `N_run`/`nonhalt` from `Closed e`.
- `T22.lean` 1,332 → 859 and `T23.lean` 1,163 → 689. Each keeps its module path, namespace,
  `decider`, `decided`, `code_eq`, `D0`, right sweep, cycles, phase, `right_any`, `N_step`, and
  sets `abbrev machine := T22T23.machine false` (resp. `true`), `abbrev N`, `G` and the seven
  views (names in the file's own namespace shadow the opened shared ones, so the per-file text
  is unchanged but for two `phalt (e := …)` in a `have` with no expected type).
- Net: 2,495 → 2,101 (−394). The split was done by a one-off script that moved the blocks identical
  in both files and parameterized them over `e`.
- Built: `lake build ZigzagsBatch` — `Build completed successfully (26 jobs)`; `T22.decided`,
  `T23.decided` on `[propext, Quot.sound]`. TSV rows unchanged (`Zigzags.T22`, `Zigzags.T23`).
- Docs: `ZigzagsBatch.lean` docstring, `targets/4x2-zigzags.md` Status.

## 5. Free5/Free6 (§3.6) — done

- The two tables differ at `A1`/`B1` only (`A` on 1 writes `b`, `B` writes `!b`), and the
  emitted `machineClosed` and `machineExempt` are identical; the ranks differ. New
  `Hard/Free56.lean` (379 lines): `machine b`, `machineClosed`, `machineClosed_check b`
  (`cases b <;> decide +kernel`), `machineExempt`, the side-automaton specs, `Z`, `W`,
  `pairs x y` (Free5's `zo` is `pairs 0 1`, Free6's `oz` is `pairs 1 0`, with `pairs_one`
  to move between them), `start`, `pass`, `halt_even`, `back_odd`, `restore(s)`, `finish`,
  `finish'`, `round` (one `cases b`: for Free5 the erased cells start at the blank, for Free6
  one cell in, so Free6 restores from `W 1 (m+1) []` and finishes with `finish'`),
  `two_pow_dvd_of_three_mul`, `halts_Z`, `exempt_settles`, `closed_empty`, and `halts_all`
  taking the rank check as a hypothesis.
- `Free5.lean` 396 → 57, `Free6.lean` 413 → 55: `abbrev machine := Free56.machine false/true`,
  the emitted `machineRank`/`machineRank_check` verbatim, `decider`, `decided`, `halts_all`.
  Module paths and names unchanged (`4x2-proved.tsv` rows stand). The machines' codes are
  unchanged (59048951, 251481335; checked with `#eval` against the old tables and
  `decide +kernel` against the new), which is what `Witness.ofThm … (by decide +kernel)` in the
  fold-in needs. The docstring's "output of cargo run … unchanged" now says which parts are
  the emitter's and that `machineClosed`/`machineExempt` are the same for both tables.
- Net: 809 → 491 (−318).
- Built: `lake build Decidability.M4N2.Hard.Free56` (12 jobs), `…Free5 …Free6` (14 jobs), all
  `Build completed successfully`; `decided` and `halts_all` of both on `[propext, Quot.sound]`.
- Docs: `targets/4x2-structure.md` §24.7 module bullet.

## 6. Skipped, with reasons

- **#26/#65** (`Narrow/{N26,N65}/Decided.lean`). What the two share is the §3.3
  left-continuation skeleton, but over two different scans (outcome types `Out` and `Block`)
  and two settle predicates (a closed set, a stop predicate). A pairwise merge saves about 30
  lines and would need its own abstraction over both; the generic driver of §3.3, across the
  33 files that carry the skeleton, is the place for it, not a second pairwise one.
- **The `count` skeleton** (`Hard/M18`, `Docket/CounterA`, `Docket/CounterB`). The common
  part is a ~12-line induction scaffold (`P a (k+1) ⇐ P 0 a ∧ P (a+1) k`); the glue around it
  (which counter, which configurations) is per machine. Sharing it saves about 10 lines and
  adds a module; left as is.
- **T18's `Reach E` / `Good E`** (`Crawlers/T18.lean`, beside `Utmost/SpanBound.lean`). About
  90 machine-free lines, but T18 is the only user of them and of `SpanBound`; moving them to
  `Utmost/` is net ~0 and simplifies nothing until a second machine needs a span-bounded reach.
  Worth doing when one does (the natural home is a new `Utmost/SpanReach.lean` on top of
  `SpanBound`).
- **T11/T12's `Check` / `Count`** (`Gliders/T11T12/`). Already in machine-free files, but
  specialized to T11/T12's letters and transducer shape, with no second user.

## Builds at the end

- `lake build` (default: `Utmost`, `Decidability`, `Universality`): `Build completed
  successfully (208 jobs)`, after all of the above (covers `Utmost.lean` without
  `WallReturn`, and `Hard/Free5`, `Free6`, `Free56`).
- `lake build HeavyBatch` (64 jobs), `Narrow2Batch` (126), `ZigzagsBatch` (26): each
  `Build completed successfully`, axioms within `[propext, Quot.sound]`.
- Not run: `CrawlersBatch`, `GlidersBatch` (nothing in them touched).
