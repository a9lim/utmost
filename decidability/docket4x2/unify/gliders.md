# Unification survey: `Gliders/`, `Crawlers/`, `Zigzags/`, `Growing/`, `Extend/` (2026-12-31)

Slice of the `(4, 2)` unification read (five readers). Question (a9): how much of these hand
proofs could sit on a few general theorems (`Utmost.Calls` first, other `lean/Utmost/` modules
where the machine is not scan-shaped), and what the clean-up would buy.

Marks: [body] = checked in a proof body; [doc] = inferred from docstrings / statements;
[note] = from the `4x2-*.md` prose.

Slice (from `4x2-{gliders,crawlers,zigzags,growing}-proved.tsv`, `GlidersBatch.lean`,
`ExtendBatch.lean`):
- Gliders, decided: T9, T11 + T12 (`T11T12/`), T2. Conditional (`decided_of_*`, open
  hypothesis): T20, T19, M3 (#66), M6, M7, T24, `Scan/` (#14 second route, T19/T20).
- Crawlers, decided: T18, T1, T5, T27, T8.
- Zigzags, decided: T23, T22, T13, T14.
- Growing, decided: G39, G24.
- Extend: Kind2 (reduction to its right frontier; frontier claim from `Heavy.H7.frontier`).

Line totals: Gliders 6,446; Crawlers 3,865; Zigzags 4,942; Growing 703; Extend 306.

## Per machine

(filled in as read)

### T9 `0LA1LB_0LC---_1LA0RD_1RC0RC` — `Gliders/T9/`, 6 files, 630 lines [body]

Layers:
- Machine, closed set as a predicate (`perpetual`: A escaping left on blanks, or C on `1`
  before the exact word `key = 010101011`), the 41-step translated cycle by `rfl`, and
  `perpetual_sound` (~75 lines, `Tape.lean` top).
- Step/rule lemmas for two scan modes `c` (C on `w`) and `g` (C on `101w` with a 0 left),
  tags `a`, `b`, `r` (~85 lines, `Tape.lean` bottom): 4 base passes, 4 `first*` shifts, 10
  combinators `Pass.tenA … gAfterB`, each `cases l <;> rfl`.
- The rank: an 89-state weighted automaton read from the far end, two weights, a per-mode
  bonus, and per-tag (answer state, credit) lists; credits are offsets from 1024, i.e.
  **signed** (a return may raise the cost by up to 1024 − credit) (`Data.lean` 138,
  `Check.lean` 83 with 17 `decide +kernel` rule checks, `Bounds.lean` 92 restating
  `color_append`/`cost_append` and the bound algebra).
- Induction: strong induction on `cost + bonus`, one match per rule (`Total.lean` 88). The
  exception: a nested `g` call on an answer whose colour is `cut` (87) is exactly `key`
  (`stamp`/`stamped`: colour determines the word), which enters the cycle.
- Left continuation + dispatch: `Left l` structure (A, B, C on any right word), induction on
  the left word, then `machineDecidedBy_of_stop` (`Decided.lean` 67).

Fit: **Calls scan layer, with two extensions.**
- The `g` mode is a `c` scan of `101 ++ y` with context `[0]`: after a `b` return the
  continuation is at `pt C [0] [1,0,1]` with the answer free, which is `callOK` with `k = 0`.
  So one frame suffices (lam = []); `bonus g` becomes `costOf [1,0,1]` of the answer's colour.
  (Checked against `tenB`/`firstG0` by hand; not built.)
- `key` recognition is a 9-deep `read` path on the answer ending in `stop` at an `E` entry
  `pt C [..] (1 :: key) false`, whose settlement is `perpetual_sound`. Read-ahead cells go back
  as the next call's `pre`, so no push-back constructor is needed.
- **Extension needed: signed credits.** `Calls.Table` is `Option Nat` (cost never rises at a
  return); T9's table allows rises (blank → `[1]`, `1w → 1010101x`). Either `Table := … Option
  Int` with `D : Int` in `ok` (bound_aux/total_aux unchanged in shape, since strictness is at
  calls), or a fresh LP solve for Nat credits (may not exist; untried).
- Left continuation is bespoke-but-generic (see cross-cutting "left walk").

Estimate after port: machine + cycle + `perpetual_sound` 75, `Prog` ~25, automaton/table data
~100 (rows reformatted), three `decide +kernel`, left walk + dispatch ~50: **~260** (from 630).

### T11, T12 `0LB---_0LC0RC_0RD1LA_1RB0RB` / `…_1RB0RD` — `Gliders/T11T12/`, 8 files, 1,139 lines [body]

One proof for both tables (`machine (tail : Bool)`), which already halves the cost.

Layers:
- Rule lemmas (`Tape.lean` 99): 14 `Reaches` identities for scans `G` (B with `10` pending)
  and `J` (D-on-1 target with `0` pending), returns `b`/`c` through context cells `X = 0`,
  `P = 010`.
- Scan relation + termination (`Scan.lean` 157): `Short d k n` with three outcomes (`endAt w`
  = reach the blank right end with stack `w` on the left, `retB`, `retC` with a **length
  budget**: `|x| + 2 ≤ n`, `|x| + 1 ≤ n`), `Short.zero`/`Short.block` propagate a return
  through one context cell / block, strong induction on length (`smaller`).
- Outer argument at the frontier (`Pass.lean` 94, `Check.lean` 139, `Count.lean` 47, `Data.lean`
  235, `Wall.lean` 205): the stack of letters `s = 0`, `u = 010` is run through a return
  transducer `pass` (two modes at once); a generated 1,783-state DFA read from the far end
  labels a stack with its number of returns capped at 15 (8,679 witness rows, 39 chunks of
  `decide +kernel`); at 15 there is always another return with the same count (the glider,
  `wall_runs`), below 15 the count falls. `marker` recognises a count-15 stack in the left
  tape for the stopping predicate; `drift` is the second perpetual shape.
- Left continuation + dispatch (`Decided.lean` 163): `Left d l`, `onOne`, well-founded on
  `l.length`, then `atF`, `atD`, `atA`, `settles`, two `decided` wrappers.

Fit:
- Scan layer: **Calls, with an escape leaf.** `G []` returns `b` with answer `[0]` in 3 steps,
  so `endAt` is just a return from the blank end whose propagation through the stacked
  contexts is deferred (it would break the length budget, since the tape grows there). In
  Calls the empty-word branch becomes an `escape` leaf (infer.py already emits them; `Prog` has
  no constructor) whose meaning is "reaches `wall (stack of contexts) l`". Length budget =
  one-state automaton, weight 1, credits per phase (B: 1, C: 0 after the `X`). `J`/`G` look
  like one frame (`j0`: `J (0w)` reaches `G w`, so `G` = `J` with `pre = [0]`), else
  multi-frame. ~256 → ~80.
- Frontier count: **bespoke data, generic shape.** "A transducer on a stack word and a DFA
  label counting returns, capped at K, with K = infinite" is a small general theorem
  (`Check`/`Count` are already machine-free: `Table`, `check`, `row_ok`, `height_eq`), but
  nothing in `lean/Utmost/` states it. `Pass.lean` (realizing the transducer on the tape) and
  `Wall.lean` stay per machine. Calls does not carry this layer: returns here are counted, not
  ranked; the count-15 class is a glider.
- Left continuation: generic "left walk" (below).

Estimate after port: ~80 scan + ~540 frontier (Check/Count → a shared module, −100) + ~110
left/dispatch: **~730** (from 1,139). The frontier DFA dominates.

### T2 `---0LB_1RC0LC_1LA0RD_1LB1RD` — `Gliders/T2/`, 7 files, 801 lines [body]

Layers:
- Rule lemmas (`Tape.lean` 118): `B` scans go left, `D` returns right; `Pending w x` carries
  a parametric run `0 1^(k+2) 0` on the right (`runOnes`, `finish` by induction on `k`).
- Scan grammar (`Rules.lean` 96): `Eval : Mode → Word → Word → Prop`, four modes `m p f z`,
  nine rules, `Eval.sound` into `Ret`/`Pending`, **exact length gains** (`Eval.len`: 0, 3, 4,
  1), `Eval.lead`.
- Scan termination (`Total.lean` 127): strong induction on **length** (`Before n`), not on the
  weight; `totalM`, `nested`, `totalZ` (inner induction over zeros raising `k`).
- Outer restart at the blank right edge (`Weight.lean` 193, `Wall.lean` 95): `Jump` and `K =
  f then m` restarts; `high` (leading 1s) falls per jump; a **nine-state weighted automaton
  with a per-colour bonus** falls strictly per `K` except at colour 7, which is exactly the
  glider (`seven`, `drop_check`, 10 `decide +kernel`).
- Perpetual set (`Stop.lean` 95): left escape, right drift, and the glider's period proved
  by composing two `K`s on a suffix (`kFirst`, `kSecond`, `endless`).
- Left/right continuation + dispatch (`Decided.lean` 83).

Fit:
- Scan layer: **Calls (mirrored), needing signed credits or per-frame offsets.** Returns
  *lengthen* the word (gains 3, 4, 1), so a cell-count cost with `Option Nat` credits fails;
  with `Int` credits the gains become credits −3, −4, −1 and the nesting (`m` on the `p`
  answer, which is 3 longer but `m` first strips `101`) becomes frame offsets. The parametric
  `1^(k+2)` is not a problem: each 1 is one nesting level's context cell, and `up` is the
  return propagating through it. Modes `p`, `f` are `m` with prefixes `101`, `1011`; `z` is `m`
  under a 0 context, so one frame with phases C, D may do, but reusing the certificate
  verbatim wants **multi-frame Calls**.
- Outer restart: **extension "restart rank".** Notable: here the restart iteration *is*
  ranked by an additive finite-state cost (unlike #21/#38), with a stamped colour for the
  glider. A Calls-level theorem "a restart `base w → base y` composed of scan calls, with an
  automaton + bonus that falls at every restart except at stamped colours" would carry
  `Wall.lean` and `Weight.lean`'s `Drop`.
- Perpetual set: bespoke but small (glider period by scan composition is reusable once scans
  are `Ev` facts).

Estimate after port: Stop ~90, `Prog` ~30, weight rows ~35, outer via restart theorem ~40,
continuation ~65: **~290** (from 801).

### Gliders, conditional modules (not decided; open holes) [doc]

`M3/` (#66, 478), `M6/` (305), `M7/` (913), `T24/` (636), `Scan/` (#14, T19, T20 second route,
598), `T19.lean` (444), `T20.lean` (502). Same two-layer shape everywhere: a scan layer closed by
hand (length or counted measure; `M3/Scan`, `T24/Scan`, `Scan/Rules`+`Stops`) and an open outer
iteration at the blank edge stated as a hypothesis (`decided_of_clean`, `decided_of_digits`,
`decided_of_termination`, `decided_of_remaining`, T19/T20's `MacroE` over an exempt rank). This
matches `4x2-calls.md` §6–7: the scan layers are Calls-shaped, the open part is the restart.
When these close, their scan layers port like T9/T2; nothing to port now.

### The weighted-automaton template: T9, T5, T8 (and T2's weight) [body for T9, T5 Check; doc T8]

T9 (Gliders), T5 and T8 (Crawlers) are one hand template, file for file: `Tape` (machine,
perpetual set, `start`/`finish` by `Mode`/`Tag`, rule lemmas), `Data` (rows: two colours, two
weights, a bonus per mode, `(answer colour, credit)` lists per tag, credits offset from a
baseline 1024 / 32 / 3 = signed), `Check` (`Offer`/`Base`/`First`/`Simple`/`Inner`/`Nested`/`Drop`
abbreviations, one `decide +kernel` per rule), `Bounds` (`color_append`, `cost_append`, bound
algebra — the same theorems `Calls.Auto` proves), `Total` (`Ready`, strong induction on `cost +
bonus`, one match arm per rule), `Decided` (left walk + `machineDecidedBy_of_stop`). Calls was
abstracted from exactly this shape (via #17); these three are the most mechanical ports in the
slice. The two gaps are the same for all three: **signed credits** and **multi-frame** (T5's `G`
starts in C while `F`, `T`, `A` start in B, so one `Frame` cannot hold them; T9 and T8 can be
squeezed into one frame by prefix/context encoding but then the table must be re-solved).
T5 and T2 add a **restart rank** (T5: a per-colour `height` that falls at each `T` return at
the left frontier, `Drop`; T2: cost + bonus falls per `K`, `drop_check`).

## Crawlers

### T18 `1LA0LB_0LC---_0RD0RA_1RC0RC` — `Crawlers/T18.lean`, 1 file, 1,509 lines [body, skimmed]

Layers: steps (~35); bounded-span reachability `Reach E` / `Good E` and its algebra (~100);
closed set `N` as a `Mitm` + non-halting lemmas (~60); eight macro steps `m_tok … m_t0'e` with
span side conditions (~90); left pass `apass` as a function + three specs (esc/halt/turn, ~190);
run-length lists (`ones`, `runs`, ~55); right pass `cpass` + `cpass_spec` (~290); left pass on
run lengths `trun`, `lst`, `BL_lead` (~150); potential `f`/`pot` on the last run's parity, `Inv`
(~95); one round (`round`, ~190); canonical + first growth + `halting_good` (~130); decider via
`SpanBound` (~30).

Fit: **bespoke.** Not scan-shaped: the unit is a whole round (right sweep over runs three 1s at
a time, left sweep writing tokens), and the measure bounds *space* of halting runs, not time.
Calls carries nothing. Partial generic help:
- `Reach E`/`Good E` (reachability with every intermediate configuration of length ≤ E, ~100
  lines) is machine-independent and belongs beside `Utmost/SpanBound.lean`; T18 is the only
  user in this slice, but any future SpanBound proof would want it.
- The eight macro steps are `Macro.checkRules`-shaped except for the span side condition; a
  `Macro` variant that also reports the maximum length along the rule would carry them.
- `cpass`/`apass` as functions on run-length lists with tape specs is the pattern
  `MacroGraph` was built for (a pass over any token word as one loop at one node), again
  modulo the span bound.
Estimate: **~1,250** with the two generic pieces moved out and the macro steps checked.

### T1 `---0LB_1LC1RD_1LA1LD_1RB0RB` — `Crawlers/T1/`, 5 files, 446 lines [body]

Layers: machine, `safe`/`marked` perpetual language `(W|V)* 1 Σ*` with `Safe.runs` (~75,
`Tape`); scan grammar `Pass` (5 rules: `one`, `last`, `ten`, `turn`, `twice` = two nested calls)
and `Stop` (7 rules) (`Pass.lean` 48); `Pass.sound`/`Stop.sound` (~30, `Tape`); totality
(`Shorten.lean` 103: a `Summary` of one or two passes, `Q` adds ≤ 2 letters, `H` ≤ 3, so both
calls of `twice` are on shorter words); outer at the right frontier (`Frontier.lean` 92: `Done`
inductive, `W`/`V` interchange, `shorten`, `frontier` by induction); right walk + dispatch
(`Decided` 81).

Fit:
- `Pass`/`Stop` **are** a `Calls.Prog` (ret / stop / call, `twice` = call then call on the
  answer). Totality by length with growth ≤ 2 on the inner call = one-state automaton, weight
  1, **signed credits** (−2 … +1). `Shorten` (103) and `Pass.sound` (~30) become `ranked` +
  `linked`. [checked the length arithmetic by hand]
- Frontier: **bespoke**, short. The perpetual language is regular but `Done` is an inductive
  word reduction, not a rank.
Estimate: Tape ~75, Prog ~20, Frontier ~90, Decided ~70: **~260** (from 446).

### T5 `---0LB_1RC1RD_0RC1RB_1LA0LD` — `Crawlers/T5/`, 6 files, 637 lines [body for Check]

The weighted-automaton template with four modes `f g t a` (B, C, B with `10`, B on 1's zeros),
49 colours, credits baseline 32, 25 rule checks, plus a restart rank (`height` column, `Drop`)
for iterating `T` at the left frontier (`Decided.frontier`, `restart`, `restartZ/O`).
Fit: **Calls + multi-frame + signed credits + restart rank.** Estimate: Tape ~100 (rule lemmas
go), Data ~60, Prog ~35, restart ~25, Decided ~80: **~300**.

### T8 `---1LB_1RC1LD_1RD0RB_0LA0LB` — `Crawlers/T8/`, 5 files, 582 lines [doc, Tape/Total statements]

The template again, mirrored (scans read the left word): modes `F` (B on 1), `J` (B with `01`
pending), `P` (B with `10101` pending), an eight-state automaton storing the next three bits,
credits "output may exceed input by ≤ 3 − credit" (signed). All three modes start in B, so one
frame with contexts is plausible. No restart rank (right cells pay for each return). Fit:
**Calls (mirrored) + signed credits.** Estimate **~260**.

### T27 `1LB---_1RC1LD_0RD0RC_1LA0LB` — `Crawlers/T27/`, 7 files, 691 lines [doc + Scan body]

Layers: machine, three drift identities and the 77-step `periodB` for the perpetual set
(`Tape` 125); prefix calculations as `Path` lemmas (`Blocks` 86); the return language
`Return e x` (6 rules, parametric in an unexamined suffix `e` and `train n x` counters) and
continuation structures `Regular`/`Accept`/`Ready`/`Orbit`/`Short` that say a right context `r`
settles every return of the language (`Scan` 140, `Tail` 89, `Total` 97, `Orbit` 86); right
walk + dispatch (`Decided` 68).

Fit: **Calls scan-only, probably.** The B scan with pending `U = 01`, `V = 111` stacks is
Calls-shaped (pending stacks = nested contexts), and "the returns lie in two languages" is the
zero-weight `check … false` use that #17's parity already makes, *if* the languages are regular
over the answer (they are built from `train n x = H^n …`, which looks regular, not checked).
The proof is organised continuation-first (what `r` must satisfy) rather than outcome-first, so
a port is a rewrite, not a translation. The right-end restart `train (n+2) → train n`
(`Orbit.trainL`) is a descent on `n`, bespoke and small. Estimate **~400**, lower confidence.

## Zigzags

### T23 `1LB---_1LC0RC_0RD0LA_0RC1RB` — `Zigzags/T23.lean`, 1 file, 1,163 lines [body, skimmed]

Layers: stopping set `N` (no `1 1` left of head, or right escape) + `N_step`/`nonhalt` (~90);
CPS step kit `G`/`hs`/`step_A0…D1` + six views `Al…Dr`, 14 view lemmas (~80); tokens and the
two sweeps as token functions `tokL`/`psi`, `tokR`/`chi` with `lsweep`/`rsweep` (~75); list
algebra for them (`free`, `psi_append`, `*_rep`, `forms`, `lparse`, `rparse`, ~240); lex value
`val` and extent `len1` (~80); cycles `cyc_a/b/c` (~80); the phase in three stages with three
measures, `glider` / `clean` / `pre` (~310, the heart); `decomp`, `main`, `right_any`,
`all_reach` (~110); `N` closed (~90).

Fit: **bespoke outer; sweeps are MacroGraph-shaped.** No scan returns: a cycle is left sweep,
turn, right sweep, and the termination is a three-stage lexicographic argument about what the
cycles do to the region left of the slot (lex rise under a bound, zeros left to eat, glider
distance). Calls carries nothing. `lsweep`/`rsweep` over token words are what
`Utmost.MacroGraph` checks (one loop at one node per token), which would replace the two sweep
theorems and some of the `psi`/`chi` algebra (~100 lines) but not `lparse`/`forms` (parsing
arbitrary words into tokens under the `free` invariant).

### T22 `1LB---_1LC0RC_0RD0LA_0RB1RB` — `Zigzags/T22.lean`, 1 file, 1,332 lines [body, skimmed + diff]

T23's sibling (only `D0` differs: `0RB` vs `0RC`). Same `N` minus the escape, same step kit,
views, left tokens, list algebra, `val`, `len1`, `pre` stage; new: right sweep with a fourth
token `tb` (four blanks), `grow`, the *post* stage (a round returns to `tokL ts₂ ++ x₂` without
reading `x₂`, induction on `|x₂|`) and the *wall* (blocks moved back one token at a time, two
modes, `res1–3`) (~500).

`diff T23.lean T22.lean`: 437 of T23's lines changed, so **~725 lines are textually common**.
The D0-independent part (steps but `D0`, views, left sweep, `free`/`psi`/`val`/`len1` algebra,
probably `pre` up to the right sweep it calls) can be one module parameterised like
`T11T12.machine (tail : Bool)`. Fit: **bespoke**, with a **shared-pair refactor** worth ~450–550
lines across the two files.

### T13 `0LB---_0LC0RD_1LD1LB_1RB1LA` — `Zigzags/T13.lean`, 1 file, 1,945 lines [doc + section map]

Layers (by section): lists (~85); `N` = the clean bouncer, closed, halting nowhere (~90); steps
and views (~45); macro steps (~75); `N` invariant under `Tape.Same` using `Utmost.Blanks` (~75,
not a re-derivation: Blanks gives `SameCells`, this proves the local predicate respects it);
block encoding `enc`/`decode` (~65); sweep states `Bst`/`Dst` (~55); the measures `Φ`, `Ψ`, `σ`
(~115); equations (~110); left-sweep units, turns, right sweeps as `sim_*` lemmas (~255);
measure bookkeeping: `Φ`/`Ψ` never rise, `σ` falls at every unit/turn/crossing but the sea edge
(~420); cycle bookkeeping + exit to `N` (~135); sweeps to the next cycle start (~250); every
cycle start reaches `N`, any configuration (~170).

Fit: **bespoke.** A bouncer on block encodings with a lexicographic `(Φ, σ)` (weighted wall
count, then the walls as a binary number from the sea edge). `σ` is a binary value, so no
additive finite-state cost expresses it (the same obstruction `4x2-calls.md` §7 found for
#21's restarts). Generic help is limited to the step kit and, possibly, `Macro` for the
~75-line macro section. Estimate **~1,850**.

### T14 `0LB---_0RC0LC_1LA0RD_0RB1RD` — `Zigzags/T14/`, 5 files, 502 lines [body]

Layers: machine, `wall`/`safe` marker `01111` perpetual set (~60, `Tape`); scan `Scan : Phase
→ Word → Word → Prop` (4 rules, phases `t` in B, `u` in A), `Scan.size` (t keeps length, u adds
2), `Scan.sound`, `Ends` combinators (~90, `Tape`); frontier visits with left word `0 P (1000)^n
w` (`Pass` 94: `Scan.blocks`, `visit`, `immediate`, `delayed`); drifting bouncer period
(`Wall` 75: `wall_step`, `wall_runs`); `Good w := ∀ n, Settles (visit n w)` by a case cascade on
leading zeros (`Frontier` 94); right walk + dispatch (`Decided` 87).

Fit:
- Scan: **Calls, structurally recursive** (every call on a proper suffix, no call on an
  answer); answers grow by 2 in phase `u`, so even this simplest case needs **signed credits**
  (or a Table value "happens, unbounded" for returns whose answers are never re-scanned). Two
  phases start in different states (B, A): **multi-frame**, or a frame whose `s0` is reached by
  a zero-step call. ~90 → ~30.
- Frontier: **bespoke, small**, and the same shape as T1's (strip a block, shorten or stop, a
  marker witnesses the drift; see cross-cutting).
Estimate **~360** (from 502).

## Growing

### G39 `1LB---_0LC0LB_0RD1RA_1RC1RD` — `Growing/G39.lean`, 1 file, 599 lines [body, skimmed]

Layers: emitted three-part certificate (closed set, exempt `B:[0]010.*`, 12-level rank) + its
checks, `utmost rank … --lean` output verbatim (~105); a settling kit `Rch`/`settles_*`,
`closed_C/D` (~50); the visit as one excursion: right pass over tokens `0 1^a 0` to a pivot and
a left sweep (`erase`, `pass`, `visit`: `V W` halts, settles, or reaches `V (0 :: ψ W)`, ~100);
the measure `μ = 2·|strip W| + bon` (bonus from the first ≤ 3 cells after stripping leading
`010`s), `mu_drop` by induction (~235); exempt classes are visits (`machineExempt_spec`,
`blank_of_classL/R`, `right_of_class`, `exempt_settles`, ~80); result (~20).

Fit:
- Certificate: **generic already** (`Utmost.Exempt`).
- Visit: a non-nested token pass; Calls can state it (tail calls per token, the return
  propagating back through each token's context) but it is closer to `MacroGraph` (one loop per
  token). Either would replace `pass`/`erase` (~90) with data + a check.
- Outer: **restart rank**, the same extension T2 and T5 want: `V W → V (0 :: ψ W)` with a
  finite-state measure (weight 2 per cell + a window bonus). A far-end automaton's final state
  does know the first k cells (definite automaton), so `bon` is expressible; `strip` (skip
  leading `010`s) may not be finite-state from the far end — untested.
Estimate **~400** (from 599), or ~300 if the restart rank takes `mu_drop`.

### G24 `1LB---_0RC0LD_1RB0LA_0LC0RC` — `Growing/G24.lean`, 104 lines [body]

An ordinary certificate (union of evtc's closed set and a searched 4-state closed set, a
12-level rank), emitted by `utmost rank … --lean machine` and unchanged. **Generic already**;
nothing hand-written. It could become a row of an emitted certificate table instead of a
module (as `Cell.Row`'s `cert` case), deleting the file; keeping it documents provenance.

## Extend

### Kind2 (`#7`) `---0LB_1LB0LC_1LA0RD_1RD1RC` — `Extend/Kind2.lean`, 306 lines [body]

A reduction, not a full decision: `decided_of_frontier` under `FrontierSettles`, which
`Heavy/H7` proves (another reader's slice; `H7.lean`, `H7/Tape`, `Decided`, `Total` import this
module). Layers: emitted exempt certificate (~90); exempt classes to `FrontierSettles`
(`blank_of_classR`, `machineExempt_spec`, `exempt_settles`, ~65); step kit (~40); the C-walker
`walkB`, `walkD`, `leftJump`, `rightJump`, `haltAt` (~50); `glider_settled`, `glide_110111`
(~55).

Fit: certificate **generic** (Exempt). `walkB`/`walkD` re-derive `Utmost.Sweep.run_sweepL`/
`run_sweepR` (a state looping over one symbol in one direction, mapped by `M.write`) on the
`hd0`/`tail` tape view instead of `Tape.atL`/`atR`; switching views costs a little at the call
sites but removes ~25 lines. `glide_110111` (six jumps from a fixed left pattern, whatever lies
beyond, parametric in `k`) is a `Macro` symbolic check. Estimate **~240**.

## Cross-cutting

### What Calls needs to take the scan-shaped half of this slice

Eight of the 15 proved machines here (T9, T11/T12, T2, T1, T5, T8, T14, T27) have a scan layer
that is a `Calls.Prog` in substance: an inductive of rules (`Pass`, `Eval`, `Scan`, `Short`,
`Return`), one `Reaches` lemma per rule, soundness by induction, and termination by length or a
weighted automaton. Four gaps, in order of how many proofs they block:

1. **Signed credits** (T9, T5, T8, T2, T1, T14; 6 proofs). `Table := … → Option Nat` says a
   return never raises the cost. Here answers routinely grow (T14's `u` adds 2 cells, T2's
   modes add 3, 4, 1, T1's inner pass ≤ 2, T9/T5/T8 store credits as offsets from 1024/32/3).
   Strictness is only needed at calls, so `Option Int` credits with `D : Int` in `ok` keep
   `bound_aux`/`total_aux` sound (checked the argument by hand: `D` stays a lower bound on
   cost(input) − cost(current), and `total_aux`'s induction is still on the Nat cost of the
   input). The same change admits the per-colour `bonus` the hand certificates carry (as a
   final term of the cost). Without it, each port needs a fresh LP solve that may fail.
2. **Multi-frame** (needed by T5 and T14, whose scans start in different states; wanted by T2,
   T9, T8 to reuse their mode-indexed tables verbatim). `Frame` indexed by a mode, `call`
   carrying the callee's mode, `Table` indexed by mode. T9's `g`, T11/T12's `G`, T8's `J`/`P`
   can instead be encoded as calls with a fixed `pre`/`ctx` into one frame (`callOK` with
   `k = 0`), at the price of re-solving the table.
3. **Frontier frames** (T2, T5, G39, and T11/T12's frontier): a frame whose outside is blank
   (`free := false` on the caller side) and whose only outcomes are stop or a tail call to
   itself (the restart). With strictness at that tail call, `check` ranks the restart
   iteration. This is where the slice differs from #21/#38: **T2's, T5's and G39's restarts
   *are* ranked by additive finite-state costs** (T2: 9-colour cost + bonus per `K`; T5: a
   per-colour height per `T` return; G39: `2·|Z| + bonus`), so for them the "outer argument"
   is Calls too. T11/T12's frontier is a 1,783-state DFA height (count of returns, capped at
   15 = glider), also finite-state, but large.
4. **Escape leaves** (T11/T12): an outcome "reached the blank end with the contexts stacked",
   which `infer.py` already emits and `Prog` lacks.

Exact-word exceptions (T9's `key`, T2's colour-7 glider) need no extension: a read path to the
word and a `stop` at an `E` entry whose settlement is the perpetual proof.

### Outside Calls: small shared theorems that recur

- **The walk over the other half-tape** (the `Decided.lean` layer). T9, T11/T12, T2, T1, T5,
  T8, T14, T27 each end with a `Left l`/`Right r` structure (one field per walking state),
  induction on the unprocessed half-tape, a base case at the blank end, and a `settles`
  dispatch on the state; `#17`'s Calls port kept this layer "unchanged in substance". 33 files
  under `lean/Decidability/M4N2/` have it. A generic statement: per (walking state, cell) a
  rule `step k q' pre` (one cell consumed, fixed cells added to the scanned side), `scan`
  (invoke the scan theorem, then by phase to a walking state) or `stop`, plus the blank-end
  cases; conclude `Settles` for every configuration. It is a mirrored Calls program whose calls
  go to the other direction's frame, so it may land as part of multi-frame Calls. In this slice
  it covers ~795 lines (T9 67, T11/T12 163, T2 83, T1 81, T5 104, T8 142, T27 68, T14 87), plausibly
  ~300 after.
- **An orbit lemma.** "`run M n (f a) = f (s a)` with `n > 0` and `f a` running ⇒ never halts"
  is proved from scratch as `endless` (T2, M3), `drift_runs f g n` (T27, T8, T24), and
  specialised as `cycle_runs`/`escape_runs` (T9), `wall_runs`/`drift_runs` (T11/T12),
  `aux_runs`/`escape_runs` (T5), `wall_runs`/`escape_runs` (T14); 16 files in `M4N2/` overall.
  `Utmost/Halting.lean` has `run_add`, `run_halted`, nothing of this shape. One 15-line lemma.
- **A CPS step kit.** `G q t := Rank.Reaches M (stopAt N) (.running q t)`, `hs` (one step
  back), eight `step_XY`, `hd0`, `sym_cases`, six views `Al…Dr` with a lemma per transition:
  T13, T18, T19, T20, T22, T23, Kind2 in this slice (~50–80 lines each), 17 files in `M4N2/`.
  A generic `G M N`, `G.step` and a view lemma stated once from `M.trans` would make each file's
  kit a few lines.
- **Bounded-span reachability** (`Reach E`, `Good E`, ~100 lines in T18): machine-free, belongs
  with `Utmost/SpanBound.lean`.
- **Return counting on a stack** (T11/T12 `Check`/`Count`, ~185 lines, already machine-free):
  a transducer plus a generated DFA label = number of returns capped at K, K meaning infinite.
- **Sweeps**: Kind2's `walkB`/`walkD` re-derive `Utmost.Sweep.run_sweepL/R`.

### Bespoke reasoning that stays

- T13: a bouncer on block encodings with `(Φ, σ)`, `σ` the walls read as a binary number —
  not additive, the same obstruction as #21's restarts.
- T23, T22: three-stage / two-stage phases (lex rise under a bound, zeros to eat, glider
  distance; rounds that do not read past the first turn, walls moved back token by token).
  Their sweeps are `MacroGraph`-shaped; the termination is not. The two files share ~725 lines
  of text; a pair module (like `T11T12.machine (tail : Bool)`) is the main cleanup.
- T18: rounds on run-length lists with a parity potential bounding space (SpanBound).
- T27's termination (induction on the unexamined suffix, two regular return languages, the
  right-end counter `train (n+2) → train n`), T1's and T14's frontier block stripping (same
  shape in both: strip a block, shorten or stop, a marker witnesses the drift; two instances
  is not yet a theorem worth writing).

## Summary table (proved machines)

Nothing built; "after" counts are eyeballed from the layer sizes, assuming the shared pieces
above exist (their own lines not counted).

| machine | dir | now | layers | fit | after |
|---|---|---|---|---|---|
| T9 | `Gliders/T9/` | 630 | rules, 89-colour automaton, strong induction, left walk | Calls full + signed credits (multi-frame optional) | ~260 |
| T11, T12 | `Gliders/T11T12/` | 1,139 | rules, length-budget scan, frontier transducer + 1,783-state DFA count, left walk | Calls scan-only + escape leaf; frontier bespoke data | ~730 |
| T2 | `Gliders/T2/` | 801 | 4-mode grammar, length totality, 9-colour restart rank, glider period, walks | Calls full + signed + multi-frame + frontier frame | ~290 |
| T18 | `Crawlers/T18.lean` | 1,509 | span reachability, passes on run lists, parity potential, rounds | bespoke (SpanBound endpoint) | ~1,250 |
| T1 | `Crawlers/T1/` | 446 | Pass/Stop grammar, length totality, frontier block removal, walk | Calls scan-only + signed; frontier bespoke | ~260 |
| T5 | `Crawlers/T5/` | 637 | 4-mode template, 49 colours, frontier height | Calls full + signed + multi-frame + frontier frame | ~300 |
| T8 | `Crawlers/T8/` | 582 | 3-mode template (mirrored), 8 colours, walk | Calls full + signed | ~260 |
| T27 | `Crawlers/T27/` | 691 | 4-rule scan with pending stacks, two return languages, suffix induction, right-end counter | Calls scan-only (rules + regular invariant); termination bespoke | ~400 |
| T23 | `Zigzags/T23.lean` | 1,163 | step kit, token sweeps, list algebra, 3-stage phase | bespoke (pair module with T22; MacroGraph sweeps) | ~1,000 |
| T22 | `Zigzags/T22.lean` | 1,332 | as T23 + post stage + wall | bespoke (pair module) | ~950 |
| T13 | `Zigzags/T13.lean` | 1,945 | block encoding, `(Φ, σ)` lex measure | bespoke | ~1,850 |
| T14 | `Zigzags/T14/` | 502 | 2-phase structural scan, frontier blocks, marker drift, walk | Calls scan-only + signed + 2 frames; frontier bespoke | ~360 |
| G39 | `Growing/G39.lean` | 599 | emitted exempt cert, visit pass, `μ` per visit | Exempt (generic) + frontier-frame restart for `μ` | ~400 (~300) |
| G24 | `Growing/G24.lean` | 104 | emitted certificate only | generic (Rank) already | 104 (or 0 as a table row) |
| Kind2 (#7) | `Extend/Kind2.lean` | 306 | emitted exempt cert, reduction, C-walker, one glide | Exempt + Sweep + Macro; frontier proved in `Heavy/H7` | ~240 |
| **total** | | **12,386** | | | **~8,650** |

The scan-shaped eight (T9, T11/T12, T2, T1, T5, T8, T14, T27: 5,428 lines) fall to ~2,760
(about half); the bespoke zigzags and T18 (5,949) barely move, except through the T22/T23 pair
module and the step kit.

Provenance: [body] T9 (all), T11/T12 (Scan, Check, Wall, Decided), T2 (Tape, Rules, Total,
Weight, Wall, Stop, Decided), T1 (Pass + statements), T5 (Check), T14 (Tape, Pass), G24 (all),
Kind2 (structure + walker), T18/T22/T23/G39 (docstrings + declaration maps + selected bodies;
T22/T23 overlap by `diff`). [doc/note] T8 (statements + docstrings), T27 (Scan body +
`4x2-crawlers2.md`), T13 (docstring + section map), conditional glider modules.
