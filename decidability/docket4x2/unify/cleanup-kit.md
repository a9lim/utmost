# (4, 2) clean-up: the shared kit (2026-12-31)

Lane of the clean-up batch covering `4x2-unify.md` §3.1 (exempt-frontier glue), §3.2 (one-step
kit) and §3.4 (orbit lemma). New shared lemmas go in new `lean/Utmost/` modules; the per-file
copies in `lean/Decidability/M4N2/` are replaced by them. Names in
`decidability/data/4x2-*-proved.tsv` (module paths, `decider`, `decided`) stay as they are.

Other lanes' files are left alone for now (see the brief): `Utmost/WallReturn.lean`,
`HeavyBatch.lean`, `Heavy/{H7,H21,H29,H63,Depth,H44,H40,H18,Wall}.lean`, `Zigzags/{T22,T23}`,
`Narrow/{N26,N65}/`, `Narrow/N34*`, `Hard/{Free5,Free6,M18}`, `Docket/{CounterA,CounterB}`,
`Crawlers/T18`, `Gliders/T11T12/`, and the main session's `Utmost/Calls.lean`, `Few6/F17/`,
`Narrow/N31/`.

## Log

- Started: read `4x2-unify.md` §3, `unify/counters.md`, `unify/few.md`; surveyed the copies
  (23 files with `blank_of_classR`, 8 with `blank_of_classL`, 21 with `hs`, 11 orbit lemmas).

## The kit's statements

Three new modules, none of them edited into an existing one (the emitted builds import
`Utmost/Exempt.lean`, `Cell.lean`, `Macro.lean`):

- **`Utmost/Steps.lean`** (imports `Exempt`): `step_L`, `step_R`, `step_halt` compute
  `step M (.running q ⟨l, s, r⟩)` from the table entry `M.trans q s` (the blank past a
  half-tape's end is `l.headD (blank n)`); for a concrete machine the entry is `rfl`.
  `Rank.Reaches.back` (one step back), `.stepL`/`.stepR` (one step back through the transition
  the entry gives), `.runs` (any run back), `.same` (tapes with the same cells, for the
  decider's stopping set of a checked closed set). `Halts.back`, `.stepL`, `.stepR` for
  halting. Call sites `open Rank.Reaches (stepL stepR)` and write `stepR rfl h` where they had
  `hs (step_C0 l r) h`; the state, head and tapes come from the expected type.
- **`Utmost/ExemptGlue.lean`** (imports `Steps`): Boolean checks over the side automata,
  each proved at a call site by one `decide +kernel`:
  `Mitm.blankR/blankL` (class 0 holds only blank half-tapes), `Mitm.startsL/startsR A n P u`
  (every half-tape whose class satisfies `P` begins with `u`), `Mitm.frontierR/frontierL`
  (every exempt class has the head on a blank, the far side blank), `Mitm.onlyState`,
  `Mitm.frontierAtR/frontierAtL` (frontier, one state, a fixed word next to the head).
  Theorems: `sameCells_nil_of_classR/L`, `starts_of_classL/R`, `classL/R_append` with
  `readL/readR`; `Mitm.exempt_frontierR/L` and `Mitm.exempt_frontierR_at/L_at` for any
  property `P q t` that does not see written-out blanks; `Rank.exempt_frontierR/L` and
  `Rank.exempt_frontierR_at/L_at` for `Rank.Reaches M (Rank.settled A)`, which turn
  `reaches_of_check_exempt`'s `hE` into a statement about `(q, ⟨l, 0, []⟩)` (the left class
  still available as a hypothesis) or `(q₀, ⟨u ++ w, 0, []⟩)`.
- **`Utmost/Orbit.lean`** (imports `Halting`, `Sweep`): `not_halted_of_orbit f s hf next`
  (`(run M k (f a)).isHalted = false` for all `k`, given `f a` running and
  `∃ k > 0, run M k (f a) = f (s a)`), `not_halts_of_orbit` (the same as `¬ Halts M (f a)`),
  `not_halts_of_orbit'` (the return as a `Reaches` between distinct configurations).

## Files

- `Bouncers/B4`: step lemmas, `hs`, `g_marked`, `g_same` gone (`stepL/stepR rfl`,
  `⟨0, h⟩`, `Rank.Reaches.same`); exempt glue (`blank_of_classR`, `machineExempt_spec`, the
  25-line `exempt_reaches`) is `Rank.exempt_frontierR … fun q l _ => match q with …`.
  661 → 587. `lake env lean` passes, axioms `propext`, `Quot.sound`, same time (27 s).
- `Bouncers/B1`–`B6`: the same conversion (B1, B2 on `Rank.exempt_frontierL`). Converted by a
  script (step lemmas by their direction → `stepL/stepR rfl`; `hs`, `g_marked`, `g_same`
  removed; exempt section rewritten from its dispatch arms; unused `classR_ltNN` bounds
  dropped). Where an anonymous `⟨rfl, …⟩` was elaborated before the goal fixed the tapes, the
  explicit `(t := …)`/`(t' := …)` stay. 5,071 → 4,608 lines (−463). Each file passes
  `lake env lean`, axioms `propext`, `Quot.sound`.
- 2026-12-31, mid-lane: the dedupe lane finished; its files (Heavy, Zigzags T22T23, Hard
  Free56, CounterA/B, T18, T11T12, N26/N65, N34) are open to the kit now.
- Kit revision: the base theorems `Mitm.exempt_frontierR/L` now hand over the blank side as
  `List.replicate k (blank n)` for every `k` and need no congruence (BinCounter, Nested, AT1,
  AT2 prove their frontier for `k` zeros; AT2's stopping set is `stopAt N`, not the
  decider's). `Mitm.eq_replicate_of_classR/L` added; `Rank.Reaches.runs` takes `k` explicitly
  (call sites pass `rfl` as the run).
- `Counters/BinCounter`, `Nested`, `NestedAT1`, `NestedAT2`: exempt section on
  `Mitm.exempt_frontierR … fun q l k _ => frontier q l k`; BinCounter's eight unused step
  lemmas deleted. −152. `NestedBatch`, `BinCounterBatch` built (42 jobs), axioms unchanged.
- `Few/F4` (`C:.*0101[0]`), `Few/F9` (`B:.*0[0]`), `Seas/S3` (`B:.*10111[0]`), `Seas/S4`
  (`B:.*01[0]`), `Halters/H6s` (`D:.*01[0]`), `Extend/Kind2` and `Docket/CounterC` (`C:.*[0]`):
  `Rank.exempt_frontierR_at q₀ u …`, each a one-line call; their `left_of_class` shape lemmas
  (10–40 lines, one `decide` per depth) are now `startsL` inside the check. `Halters/H6` and
  `Docket/CounterC` (halting) use `Mitm.exempt_frontierR_at (P := HaltsFrom machine)` with
  `haltsFrom_congr`. S3, H6, H6s also lose their step lemmas and `hs`.
- `Halters/H3` (`C:[0].*`, halting), `Few2/F15` (`C:[0]100.*`, its 90-line
  `dR_*`/`blank_head`/`shape_of_classR` chain), `Growing/G39` (`B:[0]010.*`, its
  `right_of_class`), `Seas/S1` (`ABCD:[0].*`): `exempt_frontierL(_at)`.
- `settles_same` (10 files) and `settles_run` (F4, G39) copies removed in favour of
  `Rank.Reaches.same machineClosed_check` and `Rank.Reaches.runs`.
  Every file above passes `lake env lean` with its old axioms.

- `Halters/H3` (`C:[0].*`, halting), `Few2/F15` (`C:[0]100.*`), `Growing/G39` (`B:[0]010.*`),
  `Seas/S1` (`ABCD:[0].*`): `exempt_frontierL(_at)`. `Narrow/N2` (`C:.*[0]`, `D:.*1[0]`),
  `Narrow/N37` (`C:1*01*[0]`, its own `classL_spec` for the left), `Few2/F16` (`C:.*0[0]`,
  `B:[0].*`), `Seas/S2` (`B:[0]…`, `A:.*101[0]`): `Rank.exempt_frontierR` or the pieces
  (`Mitm.starts_of_classL`, `sameCells_nil_of_classL/R`, new `Mitm.noneL/noneR` for "no class
  of this state is exempt"). Only the regular non-prefix shapes (`0^(2k) 1…` in S2,
  `1*01*` in N37) keep a local lemma.
- Left alone, with reasons: `Blocks/T3` (`A` on a 1, anything: no frontier, the glue is
  already the spec and two `classX_lt`), `Blocks/T16`, `T25`, `T26`, `Gliders/T19` (`C:.*01[0]1`),
  `Gliders/T20` (`B:.*[.]1`), `Hard/M5`, `M11`, `M18`, `M32`, `M36`, `Free7`, `Free56`,
  `Docket/CounterA`, `CounterB`: their exempt classes have a `1*` side, a non-blank far
  side or no head constraint, outside the frontier form. A generic "class predicate on one
  side, the other free" glue would cover T16/T25/T26 and the Hard ones, but each file's
  per-class case split is its own, and the saving would be ~10 lines each.

## Step kit, second pass

- `Zigzags/T13`, `Blocks/T3`, `T16`, `T25`, `T26`, `Gliders/T19`, `T20`: step lemmas, `hs`,
  `g_marked`, `g_same` removed; `stepL/stepR rfl` (44 lines each in the Blocks/Gliders
  files).
- `Halters/H1`, `H2`, `H4` and `Zigzags/T22T23` (+ `T22`, `T23`): their step lemmas are
  written with a local `hd0 l` (= `l.headD 0`), and the proofs `rw [h1]` with `h1 : hd0 r = 1`
  after a step, which no longer matches `r.headD (blank 2)` from the kit. So only `hs` went:
  `hs (step_XY _ _)` became `Halts.back (step_XY _ _)` / `Rank.Reaches.back (step_XY _ _)`,
  and the step lemmas stay. `Extend/Kind2` keeps its step lemmas for the same kind of reason
  (`rw` run computations).

## Orbit lemma

- `Utmost/Orbit.lean` gained `not_halted_of_period f s p pos hf step : ∀ k a, …`, the
  fixed-period form, whose argument order is that of the `drift_runs` copies.
- Deleted and call sites renamed: `endless` in `Gliders/T2/Stop`, `Gliders/M3/Tape`,
  `Counters/T10/Stop`, `BDScan/Tape` (its machine argument dropped) →
  `not_halted_of_orbit`; `drift_runs` in `Crawlers/T27/Tape`, `Crawlers/T8/Tape`,
  `Gliders/T24/Tape` → `not_halted_of_period`.
- Kept as named facts about their machine, proved in one line by `not_halted_of_period`:
  `Few/F12/Tape.drift_runs`, `Crawlers/T5/Tape.aux_runs`, `Gliders/T9/Tape.cycle_runs`,
  `Narrow/N48/Tape.d_runs`, `Gliders/T11T12/Wall.drift_runs`, `Narrow/DScan/Pass.forever`.
- `CDScan/Tape.perpetual` is `not_halts_of_orbit'` with the `t.right.drop 1` projection as
  the difference witness.
- Left alone: the predicate-indexed loops (`Narrow/N53` `safe_runs`, `N54`/`N65` `loop_runs`,
  `N57` `running`, `Zigzags/T14` `wall_runs`, `Crawlers/T1` `Safe.runs`, the first loop in
  `Gliders/T11T12/Wall`). Each carries its own invariant, and moving it into an orbit over a
  subtype makes the call longer than the induction.
- The 13 orbit modules and `CDScan/Tape` built (`lake build <modules>`, 40 + 15 jobs).

## Line count

53 files: 31,555 → 29,498 lines (−2,057); the three kit modules add 560 (`Steps` 106,
`ExemptGlue` 386, `Orbit` 68). Net −1,497. `lean/README.md` lists the kit modules and
`lean/Utmost.lean` imports them.
