# (4, 2): `checkRoutes_sound` without `Classical.choice`

Goal: `Decidability.M4N2.checkRoutes_sound` (and `routes_sound`) resting on
`propext` and `Quot.sound` only, so the (4, 2) decider
`Decidability.M4N2.decide d3 h3 c4` is choice-free once `h3` is
`M3N2.ByCore.decidedBy`.

Tool: `cd lean && scripts/choice-entry.sh Decidability.M4N2.CheckRoutes Decidability.M4N2.checkRoutes_sound`.

Starting point (commit 623c5ba): ~30 theorems, causes `Exists.choose`
(omega atomizing an `∃` hypothesis), `Classical.propDecidable` (`by_cases`/`if`
without an instance), `Classical.byContradiction` (omega on a non-arithmetic
goal, or `by_contra`), and `Classical.axiomOfChoice` in `Carry.exists_names`.

## Log

### What omega does (probed in Lean v4.32.2)

`omega` brings in `Classical.choice` in four ways, the last three only when the
fact is actually used in the search (irrelevant ones are harmless):

- any `∃` hypothesis in the local context, used or not (`Exists.choose_spec`);
- a goal that is not arithmetic (`Classical.byContradiction`), and a goal that
  is a conjunction `A ∧ B` (its negation `¬(A ∧ B)` is split classically);
- a hypothesis `¬(A ∧ B)`, `A → B` or `A ↔ B` that the search splits on.

`Or` hypotheses and goals, `¬ (A ∨ B)`, `∀` hypotheses (ignored) are fine.
Fixes: destructure or clear `∃` facts, `constructor <;> omega` on conjunctions,
`exfalso` / `absurd h (by omega)` for non-arithmetic goals, clear or rewrite
(`Decidable.not_and_iff_not_or_not`) implications and negated conjunctions.

### New tools in `Utmost/Position.lean`

- `instance : Decidable (halting M c)` (via `DecidableEq (Action m n)`); a lot of
  `by_cases` on halting were silently classical through the def.
- `exists_first` now takes `[DecidablePred P]`. For undecidable `P` it is
  equivalent to excluded middle (take `P k := k = 1 ∨ (k = 0 ∧ Q)`).
- `cases_dec (P) (hp) (hn) : G` for `[Decidable G]`: case analysis on any `P`
  while proving a decidable goal (`¬¬(P ∨ ¬P)` is intuitionistic).
- `first_elim (h : ∃ k, P k) (hG : ∀ k, P k → (∀ j < k, ¬P j) → G) : G` for
  `[Decidable G]`: the least witness of any `P`, while proving a decidable goal.

### Per theorem

- `exists_first` (Position): `by_cases` on an unbounded `∃` with arbitrary `P`.
  Now `[DecidablePred P]`; callers with undecidable `P` use `first_elim`.
- `Threshold.counter_le`: `exists_first` on `High` (not decidable: `S` has no
  `DecidableEq`) → `first_elim` (goal `L ≤ cap …`); `hhalt : ∃ T, …` and `hP`
  were in context of every omega → destructured / cleared.
- `TurnLoop.Resets.counter_le`: same shape as above (`step₀ x = step x` not
  decidable) → `first_elim`; `hhalt` destructured; `hP`'s `by omega` on a
  non-arithmetic goal → `absurd h2 (by omega)`.
- `TurnLoop.reach`: `by_cases` on unbounded `∃ j, E < p_j` → `cases_dec` (goal is
  an `Int ≤`); `hex` cleared after `exists_first`; the start-of-system case split
  `∀ y, f y = 0` (unbounded, undecidable) and the classical `¬∀ → ∃` that
  followed → the rest of the proof turned into a `suffices` continuation, case
  split by `cases_dec`, the `∃` produced inside `Decidable.byContradiction` on the
  goal.
- `TurnLoop.dichotomy`: `by_cases` on `∃ r, i ≤ r ∧ r < i + (l+1) ∧ …` has no
  instance in core → restated as `∃ r, r < l + 1 ∧ … (i + r)`
  (`Nat.decidableExistsLT`); destructured before the omega.
- `TurnLoop.last_one`: `by_cases` on arbitrary `P B` → `[DecidablePred P]`.
- `OneSided.lcross_confined`: `by_cases` on `∃ t, a ≤ t ∧ t < b ∧ Down …` →
  `cases_dec` + `first_elim` (goal is a Nat `≤`), `hex` cleared.
- `Pushdown.ex_fuel`: `exists_first` on `ex … ≠ .out` → `Res` derives
  `DecidableEq`; `Classical.byContradiction` → `Decidable`.
- `Pushdown.inner_total`: omega on a conjunction goal, and on the implication
  `j1 = 0 → a1 = 0` → `constructor <;> omega`, implication cleared.
- `Pushdown.ex_shift`: omega split on implications from `ex_pop_inv` (patterns
  `_`) → cleared with `-`.
- `Sweeper.reach_first` (exposed by `exists_first`): `P k := iter M k c = E`
  (PConf equality, not decidable) → first time that halts or is `t`
  (decidable), on `E` from then on.
- `Absorb.inside_lt`, `Absorb.halts_soon`: `Classical.byContradiction` on a Nat
  `<` goal → `Decidable`.
- `Absorb.time_lt`: `Classical.byContradiction` building a bounded `∃` →
  `Decidable` (`Nat.decidableExistsLE`); `hex` cleared; `hin0` conjunction goal
  split; `hout : ¬(A ∧ B)` rewritten to `¬A ∨ ¬B` before omega.

- `Crossing` (`next_cross`, `matched_all`, `cross_reflect`, `cross_length_step`,
  `cross_length_le`): `cross` branches on `β < p_t ↔ β < p_{t+1}`, and every
  `cross_succ_same/diff … (by omega)` had omega prove an `↔` (or its negation),
  which it splits classically. New `same_side (x ≤ β ∨ β < y) (y ≤ β ∨ β < x)`
  and `diff_side (β < x ∨ β < y) (x ≤ β ∨ y ≤ β)` take disjunctions of atoms,
  which omega proves constructively; `iff_of_true` / `iff_of_false` where the
  sides are hypotheses; `cross_reflect` split into the four sign cases;
  `cross_length_step`'s helper takes the crossing and the non-crossings
  separately in place of a nested `↔`. `pump`: `hvisit` destructured first.
  `total_step`, `time_le`: conjunction goals split, `¬(A ∧ B)` rewritten.
  `range_right` (not in the chain): `Decidable.byContradiction`.
- `FirstVisit.hi_succ`: conjunction goal split. `lcross_inv` (exposed):
  `Classical.byContradiction` on `Int <` goals → `Decidable`.
- `Window.inv_step`: the hypotheses `hx : ¬(β < p ∧ ¬ β < p')` and
  `(if β < p ∧ … then 1 else 0) = …` stayed in context and omega split them
  classically → cleared once used; the implications `hexit`, `hinner`, `hck`
  (from `checkNode_L/R`) likewise; `if_pos (by omega)` on a conjunction split.
- `OneSided.lcross_le`: conjunction goal split.
- `Fenced.progress`: `¬(A ∧ B)` from `by_cases` rewritten; conjunction goals.
- `Fenced.time_lt_of_good` (exposed): `Classical.axiomOfChoice` to get a
  next-good-time function `nx` from `∀ s, ∃ s', …` (and a `by_cases` on `Good`,
  which quantifies over all cells and is not decidable), iterated by `chain`.
  Replaced by `Fenced.exists_chain`: the first `N + 1` good times built by
  induction as `∃ g : Nat → Nat, …` (extend `g` by `if i ≤ k then g i else s'`),
  which needs no choice; the goal is decidable, so `Decidable.byContradiction`.
  `Margin.time_lt_of_progress` had the same argument and now uses
  `Fenced.exists_chain`; `Fenced.chain` is gone.
- `Sustained.lo_succ`, `Sustained.lcross_le`: conjunction goals split, `hex`
  cleared after `exists_first`.

- `OneTurn.inv`: the implications `hb2`, `hb3` (floor unchanged / lowered) and
  `hz4` sat in the context of many omega calls, which split them classically
  → proved where used and cleared; final `omega` on a non-arithmetic goal →
  `exfalso`. `walk_lt`, `eat_next`, `depth_eat`: `Classical.byContradiction` on
  decidable goals → `Decidable`. `depth_le`: `by_cases` on "no walk from a turn
  reaches `q`" (unbounded `∀ i`) and the classical `¬∀ → ∃` after it →
  `cases_dec`, with the walk taken inside `Decidable.byContradiction` on the
  (decidable) goal. `lcross_of_depth`: conjunction goal.
- `OneInk.fact_mul`: omega on an `∃` goal → `absurd h2 (by omega)`.
  `go_complete`: `Decidable.byContradiction`. `hop_sim` (exposed): omega on an
  `RSim` goal → `exfalso` first.
- `Typed.comp_sound`: `Classical.byContradiction` on a `Bool` equation →
  `Decidable` (the only edit in `Typed.lean`).


## Carry (part 4)

The module doc said it plainly: "`Out` is not decidable as stated, and the
names and the table of a level in `deep_halt` are chosen." Three causes, none
inherent once the proof is arranged around what is computable:

- `out_total` (every run ends in some way) is the excluded middle on whether
  an unbounded run of the system reaches an end: the margin state `a` makes
  the system infinite-state in general. It was used for states that are all
  states a side can be in, where `outF_spec` already computes the end. Fix:
  `Tot M ansL a` (every run from a state with margin `a` ends), carried as two
  more conjuncts of `Bisim` (`Tot σ.a ∧ Tot σ'.a`); `cong` keeps it for free
  since `topB`/`resume`/`snocs` don't touch `a`; `cong_start` takes
  `Tot σ0.a` for its start state. `tot_of_valid : Valid SL a → Tot M SL.ans a`
  by `outF_spec`; every relation in use (`Diag (Cd …)`, `bisimB`'s pairs,
  `deep_halt`'s) carries `Valid`. `out_total` is deleted.
  `out_halt_of_halts` and the `Alike` section moved after `outF_spec`.
- `exists_names`: `Classical.axiomOfChoice` to pick a chain for each state of
  `Cd d` (and a `by_cases` on `Cd`, which is not decidable). Replaced by the
  computed `nm`: the state's cells (last first) are the blocks of a chain then
  the `h` cells given; `place` is the `findIdx` in `ch d q` of the first chain
  whose `flatten` is the block part. `nm_lt`, `nm_q`, and `ofName_nm`
  (`ofName` decodes a name back to the state: mixed radix plus `decList`, the
  inverse of `encList`). `ix`, `ix_lt`, `ix_inj` were only used here and are
  gone.
- `exists_table`: `Classical.axiomOfChoice` for the per-level table, with
  `by_cases` on "some named state has this index". Replaced by the computed
  `tab`: at `x * m + r`, `outF` of `resume (ofName (x / m)) r`; at `K * m`,
  `outF` of the level; clipped below `K + 3`. `tab_spec` and `tab_exit` are
  what `deep_halt` used of the chosen table (the exit entry is now
  `3 + nm σ`, the `ocode` of the level's end).
- `cong_fin`'s `hjk` (`Classical.byContradiction` on `j ≤ k`) → `Decidable`;
  `dec_spec`'s `| zero => omega` on an `↔` goal → `exfalso; omega`.

After this every one of the 453 `Utmost.Carry` constants and the 26 of
`Decidability.CarrySamples` rest on `propext` and `Quot.sound` at most, and
`checkRoutes_sound` and `routes_sound` print `[propext, Quot.sound]`.
