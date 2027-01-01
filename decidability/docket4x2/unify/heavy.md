# Unification survey: `Heavy/`, `Hard/`, `Docket/` (2026-12-31)

Slice of the `(4, 2)` unification read (five readers). Question: how much of these hand
proofs could sit on a few general theorems (`Utmost.Calls`, `HeavyReturn`, `WallReturn`,
`StepPotential`, …), and what would the clean-up buy.

Marks: [body] = checked in a proof body; [doc] = inferred from docstrings / statements;
[note] = from the `4x2-*.md` prose.

Slice: `Heavy/` 7 decided (#7, #18, #29, #40, #44, #62, #63) + 2 reductions (#21, #25) +
`Wall.lean`, `Depth.lean`; `Hard/` 8 (M5, M11, M18, M32, M36, Free5–7); `Docket/` 6
(CounterA/B/C, Zigzag1/6/8). 15,554 lines in all.

## Per machine

(filled in as read)

### #7 `---0LB_1LB0LC_1LA0RD_1RD1RC` — `Heavy/H7.lean` + `Heavy/H7/` (848 lines, decided)

Files: `H7.lean` 151, `Tape` 89, `Rules` 71, `Bounds` 145, `Cost` 171, `Total` 150,
`Decided` 71.

Layers [body]:
- *Scan relation* (`Rules`, 71): words over letters X=1, Y=01, Z=001; phases b, cy, cz, v;
  17-rule `Scan` inductive; `Form` invariant (B answers start with Y or are `X^n Y Z t`).
  `v` is a second entry point, `V(w) = D(Z X w)` run with four cells of context (`0111`).
- *Rule realization* (`Tape`, 89): 8 step lemmas (`⟨k, rfl⟩`) + `Scan.sound` by induction.
- *Measure* (`Cost` 171 + `Bounds` 145): 23-state automaton over letters, weights, per-phase
  credit table packed in 5-bit fields; 20 `decide +kernel` checks; `Scan.bound` by hand
  induction over the 17 rules; 5 strict-fall lemmas. Exactly Calls' `check.bound` shape.
- *Totality* (`Total`, 150): strong induction on cost — except the B-restart on `Y z`, which
  can *raise* cost; handled by `Form` + `bundle_scan`/`finishB`, an induction on the leading
  X run. So the measure is really (cost, then a bounded unrolling on a regular sub-language).
- *Left continuation / dispatch* (`Decided`, 71): induction on the left word, `decided_of_frontier`
  from `Extend/Kind2`.
- *Unused side routes* (`H7.lean`, ~120 of 151): `Returns`, `Wall`, `Wall000` reductions via
  HeavyReturn/WallReturn predating §11; only `code_eq` is needed by `decided`. Pure clean-up
  candidate (they are `#print axioms`'d in `HeavyBatch` but nothing depends on them).

Fit: **extension-needed** (close to full). Calls would carry rule realization, `Scan.bound`,
the cost checks and most of `total` as it stands, with two gaps:
1. *Letter alphabet / regular input domain.* The scan is over {X,Y,Z}* (no `000`); Calls reads
   raw cells and `check` passes from *every* automaton state. Either a read tree decoding
   letters plus an `allowed : Fin a → Bool` input domain (calls must land in it, `none` rows
   exclude leaving it), or a word-homomorphism front end `bits : Letter → List (Fin n)`.
   The 23-state automaton is over letters; over bits it would be re-encoded (letter states ×
   position in letter).
2. *A non-strict restart.* The B→`Y z` call breaks `strict`. Calls has one global `strict`.
   Needs per-call strictness with a secondary argument (lexicographic measure, or a regular
   sub-language — here `Form` — on which a separate bounded check proves totality).
3. *Signed credits.* `Cost.lean`'s invariant is `cost(output) + c ≤ cost(input) + 15`, so a
   return may *rise* by up to `15 − c`; Calls' `Table` entries are Nat falls (`D` is a Nat
   lower bound). An `Int` table (or a per-phase offset) is needed before the 23-state table
   can be reused verbatim. [body: `Cost.lean` docstring and `Bound`]
Also uses two entries (D and V) — expressible as a `call [Z,X]` with a four-cell `ctx`, so
probably no mutual-scan extension, but V's self-restart on C answers must then rank as a call
of G on `Z X z`.

After port: ~90 (Prog + reused Cost tables + 3 checks) + ~50 (finishB-style hand lemma over
`Ev`, unless extension 2) + ~60 (left induction) ≈ **200–250**, and `H7.lean` to ~25.

### #25 `---0LB_0LC1LB_1LA0RD_1RD1RC` — `Heavy/H25/` (409 lines, reduction; open `Termination`)

Files: `Tape` 90, `Scan` 122, `Round` 112, `Decided` 85.

Layers [body]:
- *Scan relation* (`Scan`, ~50): two left scans B (on w) and E (A on 1w), 12 rules; outputs
  `stop | d x | c x`; `flip` is the waiting 1 on the right turning `d x ↦ c x`,
  `c x ↦ d (01x)`.
- *Realization* (`Tape`, ~55): `Arrive`, 2 step lemmas, `Scan.sound` by induction.
- *Measure* (`Scan`, ~70): length, with B preserving it and E adding one; `scans` is strong
  induction on length, B first at each length (lexicographic (length, entry)).
- *Outer* (`Round`, 112): visits to the right end, three-visit map `P R P`, reduced to
  `Termination := ∀ w, Acc Round w` — open, bespoke.
- *Right induction / dispatch* (`Decided`, 85): induction on unprocessed right cells.

Fit: **extension-needed** for the scan layer, **bespoke/open** for the outer layer.
- Left scans: Calls on `M.reflect` (or a mirrored `Frame`).
- Two entries, E restarting itself through `ec` (`E w → B w → c x → E x`): a loop in the
  continuation, which a finite `Prog` tree can only express through G. Needs *mutual scans*
  (a `Fin e → Prog` system with one `Frame` per entry).
- E's answers are one cell longer than its input, so Calls' `Table` (falls ≥ d ≥ 0) cannot
  state E's bound on plain length; per-entry frames (E's `d`-return `rho = [1]`) or signed
  credits fix it. With entry offsets (cost_B = 2|w|, cost_E = 2|w|+1) every call falls.
After port: Tape+Scan 212 → ~80; Round + Decided stay ≈ **270**.

### #29 `---0LB_1RC0LD_0RB1RB_1LB0LA` — `Heavy/H29.lean` + `Heavy/H29/` (791 lines, decided)

Files: `H29.lean` 153, `Tape` 69, `Scan` 130, `Clean` 192, `Budget` 120, `Decided` 127.

Layers [body]:
- *Scan* (`Scan` ~60): 10-rule right scan from B on `0w`, outputs `stop | ret q x`
  (q ∈ {a, b, d}); `Size` (returns preserve length) and `scans` by strong induction on
  length. Realization `Tape` (~35, `Scan.sound`).
- *Potential + invariant* (`Scan` ~45 `pairs`/`Cert`; `Clean` 192): adjacent-11 count never
  rises; when it is preserved the derivation is a `Clean` one (4 rules), and `Clean.shape`
  proves two output families `T^h D S^h K^(j+1) L v`, `T^h A S^h L K^(3k+2) L K^j L v` —
  regular (h and the K-run are only used mod 3), with `oddBlocked`/`turn_*` arithmetic.
- *Outer restart at the blank frontier* (`Budget` 120, `Decided` ~50): at most seven
  consecutive count-preserving restarts; measure `8·pairs + allowance`, strong induction
  (`frontierAux`). Sharpness example `¬ Ready 6`.
- *Left induction + dispatch* (`Decided` ~75).
- *Superseded Depth route* (`H29.lean` ~110 of 153): `Depth` → `exc_of_depth` → `hret`. Only
  `machine`, `code_eq` feed `decided`. Clean-up candidate.

Fit: **scan-only as it stands; the outer layer probably fits a small extension** [inferred].
- Scan + realization + length totality: full Calls (weight 1 per cell; B-returns keep
  length with `rho = []`, the nested call on `Lx` is shorter than `Sw`, so strict holds).
- `pairs` non-increase: a 2-state automaton (last cell) with weight on `1·1`; Calls
  `bound` with a table of falls ≥ 0.
- "count preserved ⇒ Clean ⇒ Shape": the table can say "fall ≥ 1 unless the answer state
  is in the Shape DFA", on a product automaton (pairs × shape, h mod 3, K-run mod 3). Whether
  one table suffices for `Clean.forced`/`afterB` (which use the *input's* form) is not checked.
- `Budget`: a potential `8·pairs(x) + f(phase, class of x)` with `f` finite-state — additive
  plus a *final weight* on the automaton state. An outer *driver* (`loop`: restart `L x`
  after b, `K x` after d, halt after a) ranked by cost + final weight would carry it.
After port: scan+Clean+Cert 390 → ~100; Budget 120 → ~30 with a driver, else stays; left
induction ~70; `H29.lean` → ~30. ≈ **230–330**.

### #21 `---0LB_1RC0LD_1RB0RB_0LA1LB` — `Heavy/H21.lean` + `Heavy/H21/` (742 lines, reduction; open `Remaining`)

Files: `H21.lean` 149, `Tape` 128, `Scan` 90, `Digits` 170, `Rounds` 123, `Example` 82.

Layers [body]:
- *Scan* (`Scan` 90): 11-rule right scan from B on `0w`; `Size` (B answer `|w|+1`, D answer
  `|w|` with the leading 0 as `rho`); totality by length. Realization in `Tape` (~35).
- *Digit projection* (`Digits` 170): digits X=0, Y=10, `enc`, `parse` (stops at first 11);
  5-rule `Read` on digits; `Read.lift` (digits → cells, any suffix; mechanical), `Pays`/
  `Scan.cert` (count-preserving scans project; hand induction), and `projectAcc`,
  `acc_of_digits`, `pull`, `termination_iff` (~40 lines, fully generic: Acc on the restart
  relation ↔ Acc on the digit relation, lexicographic in `pairs`).
- *Outer* (`Rounds` 123): `Normal`/`Form` (every B output starts Y or XXX — regular), the
  first-return map `Round`, reduced to `Remaining` — open. The restart is what the calls lane
  showed no additive finite-state cost ranks (4x2-calls.md §7).
- *Frontier, left induction, dispatch* (`Tape` ~90).
- *Evidence* (`Example` 82): five consecutive restarts checked, `never_halts`. Keep or drop.
- *Superseded Depth route* (`H21.lean` ~110): as #29.

Fit: **scan full; projection extension-needed; outer bespoke/open.**
- `Scan` + realization: Calls as it stands (length weights, strict calls).
- `Read.lift`: if `Read` were a letter `Prog` and `enc` a homomorphism, lift is a `link`-style
  decide check. `Scan.cert` is "zero-fall derivations project": needs a projection check (walk
  G with the pairs automaton, require every zero-fall return to match a letter rule).
- The Acc transfer is one generic theorem (see "Projection" below).
- `Normal`/`Form`: a zero-weight Calls check on the digit `Prog` would do it.
After port: Scan+Tape-sound 125 → ~40; Digits 170 → ~50; Rounds ~90 (Round/Remaining stay);
frontier/left ~80; `H21.lean` → ~30; Example optional. ≈ **290** (+82 if Example kept).

### #62 `0LB---_1LC0RD_0LD1LA_0RB1RB` — `Heavy/H62/` (3,310 lines, decided; 2,938 generated)

Files: `Tape` 67, `Scan` 125, `Blocks` 91, `Orbit` 2,938 (generated by
`docket4x2/heavy5/h62.py`, 397 cases), `Decided` 89.

Layers [body]:
- *Scan* (`Scan` ~25): D excursion `F : Word → Phase → Word`, 11 rules; B on `1w` calls F.
  Realization `F.sound` (`Tape` ~30).
- *Termination* — no measure. The `ia` rule's second call is on `01x`, longer than the input,
  and the notes (4x2-heavy-counter.md §2.1) record an LP over local weightings failing
  (the train `(0111)^n 011` is traversed flat). Instead: `Stable S` (both excursions keep S),
  `Stable.more` (S stable ⇒ `i :: S` stable), `Stable.cover/total` (~70 lines, generic in
  shape); `Blocks` (parametric laws on `ones k`, `gap k`, `train n`, induction on k, n);
  `Orbit` (a closed union of 11 words + 335 parametric families, each case a proof term).
- *Left induction + dispatch* (`Decided` 89): `Left` per state, `Left.zero/one` one-step
  recipes, closed-set base case.

Fit: **scan-only; termination bespoke.** Calls carries `F` + `F.sound` (~90 → ~30). The
totality argument is a stable-language closure over parametric families. Orbit is a regular
language, so two routes might collapse the 2.9k generated lines, both unverified:
(a) Calls with a *regular input domain* and a ranking on that domain — unlikely given the
LP failure; (b) a *parametric-family closure checker*: `Ev` on words built from Macro's
`Seg` runs (`u^e`, affine exponents, induction on a variable), one `decide` over the family
list. (b) is the natural generalization of what `h62.py` emits; data would be ~400 lines.
`Stable.more/cover/total` is generic enough to be a `Calls` lemma ("a language stable under
the scan and containing [] gives totality on every word"), but it is used only here.
After port: ~3,200 as is; ~650 with a family checker.

### #63 `1LA1LB_0LC---_1LA0RD_0RC1RC` — `Heavy/H63.lean` + `Heavy/H63/` (1,251 lines, decided)

Files: `H63.lean` 119, `Tape` 52, `Scan` 147, `Pass` 120, `Digits` 191, `Atoms` 169,
`Context` 147, `Prefix` 112, `Termination` 80, `Decided` 114.

Layers [body]:
- *Left scan* (`Scan` ~60 + `Tape` 52): 10 rules from A, outputs `stop | c x | d x`, `flip`
  for the waiting cell, size-preserving, totality by length.
- *Relational invariant* (`Scan` ~55): `Scan.result`: K-inputs return D with `Pass w x`,
  where `Pass` is a 4-rule relation between input and answer (parametric `zeros (2n+r)`,
  `ks n`). Relates input to output, not the answer's class alone.
- *Potential + projection* (`Pass` 120, `Digits` 191, `Prefix` 112): gaps ≡ 1 mod 3
  (`count`, `Pass.cert`) cut `Pass` to `Flat`; only emitted prefixes matter
  (`Flat.prefix/append`, `accPrefix`, `extendAcc`); three letters h=000, i=10, j=0010 and a
  two-mode transduction `Move main/tail` (7 rules), `Move.sound`, `Flat.lift`, `encH/K/J`,
  `termination_iff_digits` — the digit projection again, both directions.
- *Restart termination* (`Context` 147, `Atoms` 169, `Termination` 80): a *stack of pending
  passes* — `Stack` of `a` (prepend h) / `f` (run a main pass), `Test p v`,
  `Tick/Jump/Carry` transports, two alternating stack families `X k`, `Y k`, cost 3 per `a`,
  1 per `f`, three mutually recursive cost lemmas. Bespoke, and notable: it ranks the
  *restart iteration* of a transduction, the layer Calls' finite-state additive costs failed
  on for #21 and #38.
- *Frontier, right induction, dispatch* (`Decided` 114).
- *Superseded Returns route* (`H63.lean` ~85 of 119).

Fit: **scan full (mirrored); projection extension-needed; restart bespoke.**
- `Scan` + `Tape`: Calls on `M.reflect`, length weights.
- `Scan.result` needs an input–output relation; Calls' `Table` sees (input state, answer
  state) only, so `Pass` stays hand-proved (or an extension to synchronous transducer
  invariants; not worth it for one use).
- `Move` is itself a two-entry scan over letters (mutual scans).
- The projection + Acc transfer + prefix lemmas would shrink with a generic projection theorem.
After port: ~200 → ~60 (scan); ~420 → ~280 (projection/prefix); ~400 stays (stack);
~100 (frontier/dispatch); `H63.lean` → ~30. ≈ **870**.

### Shared boilerplate in #44, #40, #18 [body, diffed]

`H44.lean` 94–160, `H40.lean` 98–166, `H18.lean` 94–161 are the same ~65 lines up to comments:
`Sym`, `hd0`, `sym_cases`, `Ret X u s u'`, `Hlt X u`, `ret_L`, `ret_RL`, `ret_RRL`, `hlt_now`,
`hlt_R`, `hlt_RR`, with `machine` free. Each file also repeats `cond`, `hwf`, `closed_*`,
`walkers` (~25 lines), `exc` (~30, from `out_*` into `Wall.hret_of_exc`) and the
`Returns`/`returns`/`reaches`/`decided_table`/`code_eq`/reflect tail (~35). So ~155 lines per
file, ~465 in all, are machine-generic. Parameterizing `Ret`/`Hlt` over `M` (a section in
`Heavy/Wall.lean`) and one `decided_of_exc` theorem taking `cond`, the walker list and `out_*`
would remove ~130 per file.

`Ret`/`Hlt` with `ret_RL`/`ret_RRL` is a hand-rolled, one-cell-at-a-time version of Calls' `Ev` +
`link` with `lam = []` and several entry states. Calls with *several entries* (one `s0` per
entry state B, C, D) would replace the excursion-rule lemmas (`eB0 … tokO`, `tok1 … tok2_H`,
`ev_B … ev_D1`) by a `Prog` and one `link` check.

### #44 `0LA1LB_1LA0RC_0RD1RC_0RB---` — `Heavy/H44.lean` (540 lines, decided)

Layers [body + doc]: machine/closed/walkers ~90; boilerplate ~65; excursion rules (`eB0 … tokO_h`)
~75; *orbits* (`Adv N r o`, `ones_law` — C on `1^k r` takes `Nk k = 2^⌊k/2⌋` excursions of its
own, `orbit_token`, `orbit_bin`, `orbit_blank` — the blank is a binary counter, induction on
the number of steps; `orbit` by induction on length) ~210; `out_*`, `exc`, decider ~100.

Fit: **extension-needed.** No rank; every excursion comes back by an *orbit-multiplier*
argument: a token word's N excursions use at most `f(N)` excursions of its tail, and the blank
(its own tail) uses ⌊N/2⌋ of its own. The generic half is small and clean: "if a step on
`t :: r` needs ≤ f_t(N) steps of r's orbit, and the blank's N steps need < N of its own, every
orbit is defined" (induction on length, then on N). In Calls terms the multiplier is read off
the `Prog`: C on 1 calls C on the rest and again on the answer after B — two successive calls on
the tail's orbit. An *orbit totality* mode for `check` (calls only on the current word or on
previous answers, with a per-path bound, in place of a strict cost fall) would carry it.
After port: ~540 → ~260 (boilerplate and tail generic; rules as Prog; orbit core ~120).

### #40 `1LB---_0LC1LC_1RD0LA_0RC0RD` — `Heavy/H40.lean` (663 lines, decided)

Layers [doc + decl]: reflected machine/walkers ~95; boilerplate ~65; excursion rules
(`eC0 … hA0C`) ~55; block tokens `t3`, `t2`, `t10` (`tok1 … tok2_H`) ~80; orbits (`Orb N x`,
`tokens` — ≤ 3 tail excursions per excursion, `OC`/`blank_tokens`/`blank_orbit` — the blank
uses one per excursion, `orbit` by induction on length) ~265; `out_*`, `exc`, decider ~100.

Fit: **extension-needed**, the same orbit-multiplier shape as #44 (multiplier 3, blocks of
3–4 cells). After port: ~663 → ~300.

### #18 `---1LB_1RC0LB_0RB0LD_1LA1LD` — `Heavy/H18.lean` (1,129 lines, decided)

Layers [doc + decl]: reflected machine/walkers ~95; boilerplate ~65; excursion calculus with
`Option` outputs (`Ev`, `inc` = lazy-Fibonacci successor, `Gs`/`Gn` chains, `ev_*`) ~150; closed
forms (`ed_*`, `inc_runs`, `loop`) ~120; *claims A and B* (`Good`, `AP`, `BP`, `chain`,
`good_*`, `stepA`; `hpow`, `peel_ex`, `rank`, `outc`, `stepB`, `both`) ~580, a joint strong
induction on length where A bounds returns by `|w| + 2` with shape clauses depending on `w`'s
leading run, and B is a measure `4|S0| + rank S0` over `S = Hh^i ++ S0`; `exc`, decider ~100.

Fit: **bespoke** beyond the rule layer. Calls would carry the excursion rules (~150 → ~50);
A's clauses relate answer to input (length +2, `lead w`), which a (phase, input state, answer
state) table cannot state; B's measure is non-additive. After port: ~1,129 → ~950.

## `Hard/` (8 machines, 3,496 lines) [doc + section sizes; M11, M18 bodies read]

All eight are the three-part `Exempt` certificate (generated closed set, exempt set, rank;
~50 lines each, already generic) plus a hand "argument about the machine" on the exempt set.
None is a recursive scan over words: they are counter/multiplier machines on blocks of ones,
so **Calls does not apply**. The relevant generic tools are `Macro` (run rewrites with affine
exponents and induction on a variable) for the block lemmas, `MacroGraph` + `Ltg` for the
cell-by-cell induction on a half-tape, and small shared lemmas.

Per file: header+generated cert ~100; states/classes/closed facts 60–120 (`symbol_cases`,
`state_cases`, `Settles`, `settles_of_reaches`, `settles_of_halts` ~20 lines identical in all
eight, plus class facts by `decide`); run-level rewrites (fills, sweeps, erase, rounds,
`block`, `zig`, `absorb`, `pass`) 110–200 — `Macro` territory, many already built on
`Utmost.Sweep`; the exempt induction on one half-tape 40–90; result ~12.

| # | file | lines | the arithmetic that is bespoke | fit |
|---|---|---|---|---|
| #5 | `M5` | 523 | `z ↦ 3z+5` by residues mod 3, `gap` | Macro for rewrites; MacroGraph plausible |
| #11 | `M11` | 359 | `k ↦ 3k+1` (`block`) | Macro; MacroGraph plausible (3 residue nodes) |
| #18 (old) | `M18` | 491 | binary counter `count` (a+k, then k), wall cases | Macro + shared counter lemma |
| #32 | `M32` | 422 | `(m,n) ↦ (m−3, n+6)`, ≤ 2 restarts | Macro; Ltg on residue nodes maybe |
| #36 | `M36` | 460 | `k ↦ 3k/2+5` | Macro |
| Free5 | `Free5` | 396 | `n+5 ↦ 3(n+5)/2`, ends by `v_2` | Macro for rewrites; valuation bespoke |
| Free6 | `Free6` | 413 | same as Free5 (diff of the two is 153 lines) | share one core with Free5 |
| Free7 | `Free7` | 432 | `u ↦ 4u/3`, ends by `v_3`; a cycle at u=0 | Macro; valuation bespoke |

Valuation-terminated loops (Free5–7) are exactly what `Exempt.lean`'s docstring says no tuple
of weighted-automaton values ranks, so Ltg cannot carry them. `two_pow_dvd_of_three_mul` is
verbatim in Free5 and Free6; `three_pow_dvd_of_four_mul` in Free7 is its twin.
After port (inferred): roughly −30 to −40% each with Macro rules for the rewrites and the
boilerplate shared; ≈ 3,496 → ~2,300. Free5+Free6 as one parameterized module → another −250.

## `Docket/` (6 modules, 2,172 lines)

- **CounterA** `0LA1RB_0RC1RD_1LA0RB_0RB---` (366) and **CounterB** `0LA1RB_0RC---_1LA0RD_0RB0LD`
  (413) [body of `count` read]: Exempt certificate (`A:.*[.].*`), step lemmas, binary counter
  `count` (digits spaced 2 or 3), end-of-tape closed facts, induction on the right half-tape.
  Not Calls. `count` is the same 35-line skeleton as `Hard/M18.count` (set the digit, the
  sub-counter runs by the outer IH, clear it, the inner IH) — one generic *spaced binary
  counter* theorem serves all three. After: ~270 and ~310.
- **CounterC** `---1LB_0LC0LB_1LA0RD_1RC1RD` (170) [body]: reduction to `FrontierHalts`
  (proved in `Halters/H2`). Its hand part (`blank_of_classR`, `machineExempt_spec`,
  `exempt_halts`, `halts_of_frontier`, ~70 lines) re-derives the glue that
  `Extend/Kind2.lean` also re-derives for #7 (and `Few2/F15`, `Halters/H6` define the same
  `Frontier*` shape): one generic "frontier exempt class `q:.*[0]` ⇒ decided" theorem in
  `Utmost.Exempt` would take it. After: ~100.
- **Zigzag1** `0LA1LB_1RC1LA_1RD0RC_1RA---` (457) [doc + decl]: a non-writing walk, a turn
  rewrite `0 1ⁿ 0 0 → 1 0ⁿ 1 1`, a hand closed set (`pairs`, `closed_step`, ~60 — could be a
  generated `Mitm`), `Tok` (paired stretches, regular), `cscan`, `chain`, `main` by induction
  on the left half-tape. Not a recursive scan; **bespoke** with Macro for the steps.
  After: ~400.
- **Zigzag6** `---0LB_1LC1RD_1LA1LC_1RB0RB` (704) [doc + decl]: the closest thing to Calls
  in the slice outside `Heavy/`. Left visits follow three mutually recursive equations
  (entries A, B, C; exits B, D), each reading one cell and making ≤ 2 visits further left,
  the second on the first's answer; totality by length (visits rewrite in place). A generated
  prefix table (K = 7, 60 keys, 210 outcomes) abstracts the outcomes, checked by
  `table_check` — a depth-7 window automaton invariant, i.e. Calls' zero-weight `check` in a
  sparse form — and `table_ok` runs the abstract walk map `Phi` four steps from the empty
  prefix to the glider. Fit: **extension-needed** (mutual scans, mirrored; Calls' `check`
  walks every input state, 255 for depth 7, where this table keeps only the 60 reached).
  The table machinery (~120 lines: `get/has/stepAt/refsAt/keyOK/check/phiAbs/ok`) is itself a
  second, older generic checker that Calls' zero-weight mode subsumes. After: ~350.
- **Zigzag8** `---0LB_0LC1RC_1LA0RD_1RD1RC` (62): already `Utmost.Typed` (`Typed.find 128`).
  **full**, nothing to do.

## Who uses the generic wall modules [grep, repo-wide]

- `Utmost.HeavyReturn` is load-bearing for three decided machines only, #18, #40, #44, all
  through `Heavy/Wall.lean`'s `hret_of_exc` + `reaches_left_walk`. #7, #29, #63 tried it and
  were then decided by direct scans; their HeavyReturn routes are dead code.
- `Utmost.WallReturn` (697 lines) has **no load-bearing user** in `lean/`: only `H7.lean`'s
  `decided_of_wall`/`decided_of_wall000`, which nothing uses. `Heavy/Wall.lean` (160) proves
  the `Lang := True` case of the same bridge on positions. Keeping one bridge is clean-up;
  WallReturn's language form is the more general, Wall.lean's the one actually used.
- `Heavy/Depth.lean` (43) is used only by the superseded `H21.lean`/`H29.lean` routes, whose
  `Depth` hypothesis the depth-grows finding (4x2-heavy-depth.md §6) left without a use.
- Dead routes in all: `H7.lean` ~120, `H21.lean` ~110, `H29.lean` ~110, `H63.lean` ~85,
  `Depth.lean` 43 ≈ **470 lines**, plus their `#print axioms` lines in `HeavyBatch.lean`.

## Cross-cutting patterns

1. **Left/right continuation + dispatch** (`structure Left l` / `Right r`, `leftNil`,
   `Left.finish`, `Left.zero/one`, `left`, `settles`, `decider`): #7, #21, #25, #29, #62, #63
   here, and F17's `Decided.lean` still has 167 lines of it after the Calls port. 70–170 lines
   each. The shape is a second scan over the other half-tape whose "calls" are the right scan
   (`settles_or_returns` as oracle) and whose rules are a (state, cell) table checked by
   `microN`. A `Calls.Left` driver — scans in both directions — would cut each to ~20–40.
2. **Mutual scans** (several entry states, one `Frame` each, per-entry cost offsets): #25 (B, E),
   #44/#40/#18 (excursion entries B/C/D or A/B/C), #63's `Move main/tail`, Zigzag6 (A, B, C);
   #7's V entry can probably go through a `call [Z,X]` instead.
3. **Digit projection** (`enc`, `parse`, `lift`, zero-fall `cert`, Acc transfer, prefix
   lemmas): #21 `Digits`, #63 `Digits`/`Pass`/`Prefix` here; `Narrow/N38/Digits`
   (`enc`, `liftRead`, `inv*`, `read_of`, `encode_clean` with `bad`) and `Narrow/N43/Digits` +
   `Prefix` (`bad`, `cost`, `project`, `pass_of_digits`) outside. A `Utmost.Project` theorem:
   given a step relation on words, a letter relation, a code `enc`, a potential `bad` that
   never rises, `lift` (letter steps run on encodings with any suffix) and `project` (a step
   that keeps `bad` projects along `parse`), conclude `Acc` on words ↔ `Acc` on letters; with
   a prefix variant (`Flat.prefix`, `accPrefix`, `extendAcc` in H63; `Prefix.lean` in N43).
   The Acc bookkeeping is ~40 lines per use; with letter `Prog`s, `lift` becomes a decide
   check too. 4 proofs (2 here).
4. **Signed credits / bounded rises**: #7 (`+15`), #25 (E adds a cell), #18 (claim A,
   `|r| ≤ |w| + 2`). Cheap extension of `Table`.
5. **Regular input domain / letter alphabets**: #7 (X, Y, Z), the digit grammars of #21 and
   #63, #62's `Orbit` (regular), Zigzag6's window table. `check` passes from every input state.
6. **Orbit-multiplier totality**: #44, #40 (a token's N excursions use ≤ f(N) of its tail's;
   the blank is its own tail). Generic half ~30 lines; Calls mode that reads the multiplier
   off the `Prog`.
7. **Restart layers** remain the hard part: #29 closes by a finite allowance
   (`8·pairs + allowance`, maybe a Calls driver with final weights), #25 and #21 are open,
   and #63 is the one proof here that ranks a restart iteration of a transduction — by a
   *stack of pending passes* (`Context`/`Atoms`/`Termination`, ~400 lines, weights 3 per `a`,
   1 per `f`, phase offsets), not a finite-state additive cost. That is exactly the layer
   4x2-calls.md §7 found additive finite-state costs fail on for #21 and #38. Whether a stack
   potential of #63's kind ranks #21's `Round` is untried (speculation).
8. **Small shared lemmas**: `Ret`/`Hlt` calculus (×3, ~65 each); walkers/`exc`/decided tail
   (×3, ~90 each); spaced binary counter `count` (M18, CounterA, CounterB); frontier-exempt
   glue (Extend/Kind2, CounterC, F15, H6); `two_pow_dvd_of_three_mul` (Free5 = Free6) and the
   Free5/Free6 near-duplication; the `symbol_cases … settles_of_halts` preamble (~14 files).

## Summary table

| machine | dir | lines now | fit | est. after |
|---|---|---|---|---|
| #7 | Heavy/H7 | 848 | ext (letters/domain, signed credits, non-strict restart) | 200–250 |
| #25 | Heavy/H25 | 409 | ext (mutual scans, mirror); outer open | ~270 |
| #29 | Heavy/H29 | 791 | scan-only; outer maybe ext (driver + final weights) | 230–330 |
| #21 | Heavy/H21 | 742 | scan full; projection ext; outer open | ~290 (+82 Example) |
| #62 | Heavy/H62 | 3,310 | scan-only; termination bespoke (Orbit) | ~3,200 / ~650 w/ family checker |
| #63 | Heavy/H63 | 1,251 | scan full (mirror); projection ext; restart bespoke | ~870 |
| #44 | Heavy/H44 | 540 | ext (mutual scans, orbit multiplier) | ~260 |
| #40 | Heavy/H40 | 663 | ext (same) | ~300 |
| #18 | Heavy/H18 | 1,129 | rules only; bespoke | ~950 |
| — | Heavy/Wall, Depth | 203 | shared; Depth dead | ~200 (absorbs Ret/Hlt) |
| #5, #11, #18o, #32, #36 | Hard/M* | 2,255 | not Calls; Macro (+MacroGraph?) | ~1,500 |
| Free5–7 | Hard/Free* | 1,241 | not Calls; Macro + bespoke valuation | ~550–800 |
| CounterA/B | Docket | 779 | not Calls; Macro + counter lemma | ~580 |
| CounterC | Docket | 170 | frontier glue (generic) | ~100 |
| Zigzag1 | Docket | 457 | bespoke (+Macro) | ~400 |
| Zigzag6 | Docket | 704 | ext (mutual scans); its table ⊂ Calls zero-weight check | ~350 |
| Zigzag8 | Docket | 62 | full (Typed) | 62 |

Total 15,554 → ~10,800; ~8,000 with #62's family checker and Free5/6 merged.
