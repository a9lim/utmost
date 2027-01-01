# Unify reading: `Counters/`, `Blocks/`, `Seas/` (2026-12-31)

Slice of the unification question (how much of the hand-written `(4, 2)` proofs could sit on a
few general theorems, measured against `Utmost.Calls`). Marks: [body] = checked in a proof body,
[doc] = inferred from docstrings / theorem statements, [note] = from `decidability/targets/*.md`.

Machines in the slice (from `decidability/data/4x2-*-proved.tsv` and the batch roots):

| tsv | machine | module |
|---|---|---|
| counters3 | `1LB---_0RC0LD_0RD1RC_1LA0LB` | `Counters/T21.lean` |
| counters3 | `0LA1LB_0RC1RB_1LA0RD_0RB---` | `Counters/T10/` |
| bincounter | `---0LB_1RC1LC_1RD1LA_1LB0RD` | `Counters/BinCounter.lean` |
| nested | `1LA0LB_1LC0RD_1LA---_0RB1RD` | `Counters/Nested.lean` + `NestedShift.lean` |
| nested | `1LA0LB_0LC0RD_1LA---_0RB1RD` | `Counters/NestedAT1.lean` |
| nested | `1LA0LB_1LC0RD_0LA---_0RB1RD` | `Counters/NestedAT2*.lean` |
| (M4Batch) | `0LA1LB_1RC0LA_1RB0RD_0RB---` | `Counters/M4/` (termination open?) |
| blocks | 4 machines | `Blocks/T3,T16,T25,T26` |
| seas | 4 machines | `Seas/S1..S4` |
| counter, counters4 | 3 machines | `Generated.*` (emitted rank certificates, not hand proofs) |

## Per machine

### T21 `1LB---_0RC0LD_0RD1RC_1LA0LB` — `Counters/T21.lean`, 112 lines [body]

Not a hand proof: an emitted `Rank` certificate (hand-written 8-pattern closed set + run-parsing
side automata from `runsides.py`, `utmost rank --sweep --lean`). Nothing for Calls to carry; it
is already at the "one `decide +kernel`" level. 112 lines stays 112 (the hex is the bulk).
Its note (`4x2-counters3.md`) matters as evidence that a *plain rank* over run-length side
automata closes one pair counter once the closed set is written by hand.

### T10 `0LA1LB_0RC1RB_1LA0RD_0RB---` — `Counters/T10/`, 663 lines in 6 files [body]

| file | lines | layer |
|---|---|---|
| `Tape.lean` | 109 | ~20 step/rule lemmas (`⟨k, by cases w <;> rfl⟩`), 8 `Ret` combinators |
| `Scan.lean` | 108 | scan relation `Q` (8 rules), `Q.ret` soundness, answer invariants `Q.bound`/`grows`/`starts`, `scanN` dispatch by length induction |
| `Carry.lean` | 81 | `pad k`, `carry k`: an increment through k low `000` digits, `enter`, `grow01`/`grow101` |
| `Wall.lean` | 152 | outer restart argument: `rank w = 4·len + tie(first 3 cells)`, on `w` with its leading `000` digits stripped (`AllPads` quantifies over them) |
| `Stop.lean` | 127 | non-halting: `clock` family (`(000)^k 01`, `(000)^k 101`) grows a digit per carry; `endless` orbit lemma; `perpetual_sound` |
| `Decided.lean` | 86 | left continuation `atA` (induction on `l`), `atB`, `atD`, 4-state dispatch, `decideByStop` |

- **Scan layer (H: B on the right word with `0` to its left, returns A with `00` in front).**
  Calls carries the rules, `Q.ret` and every step lemma as it stands (one phase, `lam = [O]`,
  `rho = [O,O]`). Two things need extensions:
  1. *Stops into the caller's family with a measure.* `scanN`'s stop leaves include "crosses `11`
     and reaches `W w'` with `w'` shorter than the input" (the `Before` hypothesis), i.e. the scan
     and the outer wall induction are mutually recursive. Calls' `stop` lands in a fixed
     `E : List SCfg` that the caller must already know settles, with no information about the
     current word. What is needed is a stop leaf that carries the current word into a named
     family (`W x l`) plus a cost bound on `x` checked by the same walk as `ret` (call it
     `exit j pre k`, "return to the caller's outer family, with the table's bound").
  2. *Signed (growth) bounds.* `Q.bound` is `|x| ≤ |w| + 2`, `Q.grows` says equality forces a
     leading 0, `Q.starts` that answers to `1::w` start `00`. With a length weight and an
     automaton whose state is the first one or two cells (read last, so definite of depth 2),
     these are exactly table entries, except that the table holds `Nat` falls and here the
     answer can be *longer*. An `Int`-valued table (`some d`, `d` possibly negative, still
     requiring strict falls at calls only for `total`) covers all three at once.
- **Outer (Wall) layer: not Calls as it stands.** It is a restart iteration `W w → W w'` with a
  measure that is additive *after discarding the leading run of `000` digits*. A weighted
  automaton read from the far end can't weight "the leading pad" at zero (whether a `000` is in
  the pad depends on the cells nearer the head). Read from the near end it is a 2-state
  automaton. So the outer measure is "length + definite tie-break, read from the head outward";
  an extension that lets `check` read the word from the near end (or a pair of automata, one
  each way) would state it. The `carry` induction on k is the genuinely counter-like part:
  "an increment through k low zero-digits replaces w by `0x` where `H(w) = x`". It is short (20
  lines) and natural as an induction; a Calls *restart* construct (a leaf "restart the scan at
  the same boundary on the answer") with a lexicographic (pad-count, cost) measure could absorb
  it, but that is exactly the layer the calls lane found hard (#21, #38). Here the rank exists
  (it is essentially length), which makes T10 a good first target for such an extension.
- **Stop.lean: bespoke but reusable.** `endless` (orbit `f a → f (s a)` in ≥ 1 step never halts)
  is re-proved verbatim in `Gliders/T2/Stop.lean`, `Gliders/M3/Tape.lean`,
  `BDScan/Tape.lean` and here: it belongs in `Utmost/Sweep.lean` or `Local.lean`. The clock
  families themselves are translated-cycler-with-growing-counter facts and need `carry`.
- **Left continuation and dispatch** (86 lines): the usual `atA` induction on the left word,
  independent of Calls. Calls' `settles_or_returns` would shorten `clear` a little.
- **After porting** (Calls + Int tables + exit leaves, outer kept by hand): Tape 109 → ~15
  (definitions), Scan 108 → ~40 (Prog + frame + 3 checks), Carry 81 (kept), Wall 152 → ~110
  (`digitDrop`/`oneDrop` become table lookups), Stop 127 → ~105 (shared `endless`), Decided 86
  → ~75. **About 425 lines, from 663.** With a near-end automaton and a restart leaf the Wall
  and Carry layers could plausibly fall to ~40 together, giving ~300.

### BinCounter `---0LB_1RC1LC_1RD1LA_1LB0RD` — `Counters/BinCounter.lean`, 1,591 lines in 1 file [body for sections, doc for carryStep internals]

| lines | layer |
|---|---|
| 1–100 | emitted rank with the right frontier `ABCD:.*[0]` exempt (hex; `hE` is the rest) |
| 100–150 | `Rch`/`Settles` plumbing, 8 one-step lemmas |
| 150–255 | word algebra: `rp`, `flat`, `sw`, `ones`/`zeros` replicate-append lemmas (~20 lemmas) |
| 255–353 | configurations (`Cr`, `Ar`, `G`, `Dc`) and ~15 short fixed-length moves |
| 353–433 | run macros: `walkC`/`walkA` over `1^(3m)`, `cross` k blanks, `pass`, `haltRun`, `bounce`, `sweep` over a trail in `{a,b}*` |
| 433–572 | closed-set glider; passing a *list* of runs (`glidePass`, `cycle`, `stdCycle`/`stdHalt`/`stdClosed`) |
| 572–1329 | **abstract machine**: tokens `z o w b`, state `St = (a, R, L, TP, z)`, `realW`, `WF`, measure `mu = (|TP|, κ, comp R)` (`comp` = complement of the region read as binary), `lexInd` (3-deep strong recursion), `regionStep`/`lStep`/`carryStep` (the last ~150 lines), `main` |
| 1329–1533 | frontier → standard form: `trailSettles` (strong induction on tape length), `freshSettles`, `aWalk`, `frontier2` |
| 1533–1591 | `hE` from `blank_of_classR`, decider, `code_eq` |

- **No Calls-shaped scan at the outer level.** The cycle is frontier → glider walks left through
  runs → bounce → D-sweep right through the trail to the frontier → repeat. The glider pass
  could be a *mirrored* Calls scan (leftward, frames rebuilding the trail on the way back), but
  its "return" is the D-sweep running *past* the boundary to the right end, and what the next
  iteration needs is the word it leaves. Calls' `stop` carries no word. So even the scan layer
  needs (a) scans in the mirrored direction (cheap: mirror the machine, as `infer.py --mirror`
  already does) and (b) an *exit leaf that carries the output word* to the caller's family
  (the same extension T10 needs; see "extensions" below).
- **What an existing module already carries:** the step lemmas, short moves and the run
  macros (`walkC`, `walkA`, `cross`, `pass`, `haltRun`, `bounce`: affine exponents `3m`,
  `3j+2`, `k`) are exactly `Utmost.Macro`'s `checkRules` with `iterL` — about 170 lines of
  hand moves (100–150, 255–420) would become a rule list and one `decide +kernel`, ~40 lines.
  Nothing in the file imports `Utmost.Macro`. `sweep` over an arbitrary `{a,b}` trail is a
  2-case induction and stays.
- **The abstract machine is bespoke arithmetic.** The region is a binary counter (`z`,`w` = 0;
  `o`,`b` = 1; increment = rightmost 0-digit → 1, the `o`s right of it → `z`), and the
  carry into the top and prefix is a run-length map with a `mod 3` case split (`≡0` pass,
  `≡1` halt, `3j+2` bounce). The measure `comp R = Σ cd(tokᵢ)·2^i` is not finite-state
  additive (weights `2^i`), so no weighted automaton of Calls' kind states it; the lex
  triple on top of that is also out of reach. This is the "arithmetic reading" case.
  A generic counter theorem (see end) would carry `regionStep` and the `comp` part, maybe
  150 of the 760 lines; the rest is `realW` word algebra for this machine's tokens.
- **Reusable:** `lexInd` (a 3-deep lex strong induction) is generic and belongs in `Utmost/`
  (`Prod.Lex` well-foundedness would also do it in ~5 lines; Lean core has
  `WellFounded.prod_lex`/`Prod.lex` in `Init.WF`). The `ones`/`zeros` replicate-append lemmas
  recur across the slice.
- **After porting** (Macro for moves, shared `lexInd` and list lemmas, no Calls change):
  ~1,591 → ~1,330. With a generic binary-counter-region theorem: ~1,200. The abstract machine
  stays the core of the proof; this one is genuinely bespoke.

### Cross-cutting, found while reading the nested family [body]

- **The right-frontier exempt tail is copied 23 times.** `blank_of_classR` (class-0 right
  half-tapes are blank, by induction + one `decide`), `machineExempt_spec`, `exempt_settles`
  and the `decider`/`decided_table`/`decided` wrapper: about 45–60 lines per file, identical up
  to the closed set's sizes. Files: `Extend/Kind2`, `Few/F4`, `Few/F9`, `Bouncers/B3–B6`,
  `Docket/CounterC`, `Gliders/T19`, `T20`, `Narrow/N2`, `N37`, `Halters/H6`, `H6s`,
  `Few2/F16`, `Growing/G39`, `Counters/Nested`, `NestedAT1`, `NestedAT2`, `BinCounter`,
  `Seas/S2`, `S3`, `S4`. One theorem in `Utmost/Exempt.lean` — "if `A.dR` sends only blanks to
  class 0 (a `decide`) and the exempt marks are `ABCD:.*[0]`, then `hE` follows from
  `∀ q l k, Settles (.running q ⟨l, 0, zeros k⟩)`" — removes ~1,000 lines repo-wide.
- **Per-file plumbing** (`Rch`, `rch_trans`, `rch_run`, `Settles`, `settles_of_rch`,
  `settles_of_halts`, `hd0`, `zeros`, `ones`, `ones_snoc`, `settles_congr`) recurs in
  BinCounter, Nested, AT1, AT2 and the Seas files: ~35 lines each, a generic `Utmost` section
  parameterized by `M` and the closed set.

### Nested `1LA0LB_1LC0RD_1LA---_0RB1RD` — `Nested.lean` 829 + `NestedShift.lean` 970 = 1,799 lines [body for layers, doc for NestedShift internals]

| lines | layer |
|---|---|
| Nested 1–125 | emitted right-exempt rank, plumbing |
| 125–336 | configs; A walk over tokens `0`/`001` (`walk`, induction on the token list); turn at `11`; D sweep; `Ends` (every left half-tape is read by the walk as tokens then a stop) |
| 336–406 | the rule `Next`: `v 1 1 y ↦ v 0 0 0 g(y) 1`; `settles_dv` by `Acc Next`; `frontier` |
| 406–770 | bridge from words to run-length lists: `word`, `turn_unique`, `valid_step`, `fwd`, `closed_word`, `halt_word`, `acc_word`, `next_wf` (~365 lines) |
| 770–829 | exempt tail, decider |
| NestedShift 1–970 | pure arithmetic: `step` on run-length lists has no infinite chain. Gemini's nested recursion `F`/`G` as relations (`Ev`, `EvG`), trailing `{1,5}` trimming, measure `ν(Q) = (s(Q), Q[0])` with `sg = 3·len + cls`, lexicographic `nu_ind`, case analysis `general_case`/`main_step` |

- **Scan layer: Calls (mirrored), as it stands, nearly.** One excursion from a `D` visit to the
  next is a leftward walk reading tokens, a turn, and a D-sweep back to the right blank: a
  mirrored scan from the frontier (empty `lam`, blank beyond) returning past its start, with
  token-by-token recursion (each frame re-emits `g(token)` on the way back). No real nested
  calls, length falls trivially. What Calls lacks is only the mirrored direction (mirror the
  machine and the tape; a thin wrapper) — lines 125–336 (~210) would become ~40.
- **Outer layer: bespoke arithmetic.** The restart map is `NestedShift.step` on run-length
  lists (the rightmost run of ≥ 2 loses two cells, a run of 2 vanishes and flips parity of
  everything right of it). Its termination is a two-level nested recursion with a lex measure
  on `(3·len + class, head)`. Nothing finite-state additive, and not a mixed-radix counter in
  any simple sense: this is the case Calls can't reach, and the 970 lines are the proof.
- **The word ↔ run-length bridge (365 lines)** is generic in shape: a rule `Next` given on
  words by a regular decomposition (`v 11 flat(zs)`), transported to run-length lists. A small
  `Utmost/RunLength.lean` (`word : List Nat → List (Fin 2)`, `Valid`, decomposition
  `snoc_word`, `Acc` transport along an injective encoding) would serve Nested and (partly)
  AT1/AT2, maybe halving this layer.
- **After:** scan via mirrored Calls (−170), shared exempt/plumbing (−80), run-length library
  (−150): ~1,400 from 1,799. NestedShift stays.

### AT1 `1LA0LB_0LC0RD_1LA---_0RB1RD` — `NestedAT1.lean`, 1,088 lines [body for Run/desc, doc for Φ]

| lines | layer |
|---|---|
| 1–95 | emitted right-exempt rank |
| 95–190 | the scan relation `Run k w o` (9 rules; `tok` is the nested `F(F(y))` call), `Run.det`, `Run.length` (`|F(w)| = |w|+1`), `Run.shape` |
| 190–346 | padded binary value `vN K w = 2^(K-|w|)·le w`, `Run.desc` (falls at every F), `run_total` (totality by strong induction on `vN`) |
| 347–655 | outer potential: language `M`, Pop lemma `Q(F(F(y))) → Q(y)`, `Φ = len + φ₀ + 2·[M ∪ M0 ∪ M00000]`, four rewrites `reduce`, `phi_le` (Theorem 1) |
| 655–744 | no infinite F-chain: `acc_reduce`, `acc_of_red` (Φ bounded, vN falls), `acc_all` |
| 744–1000 | plumbing, walk/sweep moves, `Run.machine` (the bridge, by induction on `Run`, frames as a marker stack `segw`/`ptail`) |
| 1000–1088 | frontier, exempt tail, decider |

- **`Run` is a Calls program** (mirrored): read `0` → call with ctx `0`, re-emit `1` (the
  `zero` rule with its counter `k` is just this recursion unrolled); `11` → return; `100` →
  call on `y`, then call on the answer, return `00 ++ y₂`; `101` halts; `ε`, `1`, `10` stop
  into the closed set. `Run.det`, `Run.machine` and the moves (~250 lines) are what `Ev`,
  `link` and `settles_or_returns` give.
- **Scan totality needs signed tables.** `Run.length` says answers are one cell *longer*
  than the input. With a length cost and an `Int` table entry `d = −1`, both calls of `tok`
  are on strictly shorter words (`|y| < |y|+3`, `|y₁| = |y|+1 < |y|+3`), so Calls' `total`
  would prove `run_total`. The proof uses `vN` instead because `vN` also drives the outer
  chain (`acc_of_red`), so about half of 190–346 would stay.
- **Outer: bespoke** (Gemini's potential, ~400 lines). Φ is length plus a regular bonus (the
  last cells, membership in `M`, `M0`, `M00000`): an additive finite-state cost *with a
  regular language term*, which Calls' automaton could state, but the argument is "Φ never
  grows on reduced words and the padded value falls", a lex pair of a finite-state cost and a
  binary value, after a normalization (`reduce`). That is the restart layer again.
- **After:** Calls with mirrored scans + Int tables: 95–346 and 744–1000 (~500) → ~150;
  shared exempt tail (−50). **About 700 from 1,088.**

### AT2 `1LA0LB_1LC0RD_0LA---_0RB1RD` — 17 files, 3,627 lines [doc + body of `fg`/`bridge`/Abs headers]

| file(s) | lines | layer |
|---|---|---|
| `NestedAT2` | 923 | cert with learnt closure; moves; the word map `fg` (F and G, two mutually recursive scans, with fuel); `fg_len`/`fg_total` (F adds 2, G adds 1); `bridge` (each rule on the machine); cycler family `pf` and its nonhalting (~280 lines of `rfl` identities and prefix-family lemmas); `Stops`; decider |
| `NestedAT2Word` | 303 | `fg` without fuel as total `F`, `G`; dropping tails `tB`, `g0` |
| `NestedAT2Abs` | 809 | suffix abstraction: pattern tries `PT` (~200 generic lines), per-rule claims `fc_*`, images `BF0..BG2` of F and G by induction (`base_all`), `F_not_bad`, memoised `abm`, `closeM` |
| `O1`, `O1Data`, `O1Ca–Cd` | 319 | 1-ending half: emitted closure chain |
| `Big`, `Exc`, `O2`, `O2Data`, `O2Ca–Cc` | 1,250 | 0-ending half: big step identities, abstract excursions, induction on the stem |
| `NestedAT2Decided` | 23 | glue |

- **`fg` is Calls with two entry points.** `F(Y 001) = F(F(Y)) 1`, `G(Y 001) = F(Y) 00`,
  `F(W 0) = G(W) 00`, …: F and G call each other. Calls has one `Prog` whose calls all go to
  the root. Extension needed: **several mutually recursive scans** (a `Prog` per entry, each
  call naming its entry and frame). With it, `fg`, `fg_len`, `fg_total` (with `Int` tables:
  F grows by 2, G by 1) and `bridge` (~300 lines) become data plus two checks.
- **The images of F and G (`BF0`…`BG2`, `F_not_bad`, `base_all`; ~280 lines of Abs) are
  regular invariants of the returns**: "an answer of F on an input starting `1 0` starts with
  one of these prefixes". That is exactly what Calls' `check` with zero weights proves (table
  `none` = that (phase, input state, answer state) never happens), over a definite automaton
  of depth ≤ 6 on the nearest cells. So this part of the *outer* proof is Calls-shaped too.
- **The suffix abstraction itself is a candidate general theorem.** `abm` is an abstract
  interpreter of `fg` on pattern tries; `closeM_sound` says a closure check proves `Stops`.
  If `fg` were a `Prog`, the per-rule claims `fc_*` would be generic over the constructors
  (`read`/`call`/`ret`/`stop`), and `closeM` would become "**`Calls.Abs`: the restart
  map of a scan, closed on suffix patterns**" — an outer-layer tool, exactly the layer the
  calls lane found missing. In this slice only AT2 uses it; whether it reaches the open holes'
  restart iterations (#21, #38) is untested and, to me, the most interesting open question
  this reading raised.
- **Bespoke:** the cycler family (`CORE` translated cycler, ~280 lines; could be an emitted
  translated-cycler certificate if `Utmost` had one for families with a fixed prefix language),
  and the 0-ending half's big-step identities and excursion bound (Gemini's proof).
- **After:** Calls with entries + Int tables + Abs generic over `Prog`: `NestedAT2` 923 →
  ~600, Abs 809 → ~450 (the PT library moves to `Utmost`, images become a check), Word 303 →
  ~200, data files unchanged. **About 2,900 from 3,627**; most of the remainder is emitted
  data and the 0-ending half.

### M4 (#10) `0LA1LB_1RC0LA_1RB0RD_0RB---` — `Counters/M4/` + `M4.lean`, 767 lines [doc + body of `Scan`]

Not a proved machine: it is in `4x2-holes-left.tsv`; the Lean reduces it to `Termination`
(two iterations on words). Its scan `Scan w r` (13 rules, three sequential nested calls in
`aa`, returns `a x`/`b x` with `Fits`: answer length = input − 1 or − 2) is a **full Calls fit
as it stands** (length cost, non-negative falls, one entry; `G` is the scan on `10w`, i.e.
a `pre`). `Scan`, `Scan.fits`, `scans`, `Scan.sound`, `Scan.unique` (~250 lines of Scan/Tape/
Words) would become ~60. The open part is the outer `Visits` iteration, the restart layer.

### Blocks: the four block bouncers [body for T16/T25 layers, doc for T3/T3Model/T26 internals]

All four share one template: an emitted rank with a *non-frontier* exempt set
(`D:.*0[0].*`, `A:.*[1].*`, `B:.*[0]0.*`, `C:.*[0]1.*`), ~50 lines of step lemmas and ~30 of
"views" in continuation-passing style (`Ar l w → G …`, proofs built backwards), the two passes
as functions or relations on tokens, a **junk induction** (the cells past the last turn are
never written and shrink, so induct on them to reach the frontier: T16 `rr_all`, T25 `qall`,
T26 `qall`, T3 `zc_all`), and an outer measure at the frontier.

| machine | file | lines | passes | outer measure at the frontier |
|---|---|---|---|---|
| T16 `0LB---_1RC0LC_0RD0RA_1LA1RB` | `T16.lean` | 787 | left sweep `sp` (run parse with a counter `k`), right pass `pr` (tokens `11`,`100`,`1010`) | `mu R = cells R + [head term]` on the word past `k` clean blocks `111010` (`V k R`): cells = "length up to the last 1", a 2-state automaton read from the far end |
| T25 `1LB---_1RC0LB_1LD0RB_1LA0LC` | `T25.lean` | 1,057 | left pass `TT` (a relation with a nested bouncer iterated `n` times, `n` read from a run `1^(2n+1)`), right pass `rp` | `mu = 3·A(strip01 L) + bonus`, `A` = cells to last 1 + adjacent `11`s; growth lemma `gr` (a pass adds ≤ 4), ~210 lines |
| T26 `1LB---_1RC0RB_1LD1LC_1RB0LA` | `T26.lean` | 701 (+61 `Term/T26Visit`) | right pass `rp`, left pass `tr`/`lpass` | map on gaps `g ↦ 1 :: F 0 g`, after stripping leading gaps 3; termination is an emitted **`Utmost.Ltg`** certificate (frames → linear transition graph, lex linear rank) |
| T3 `---0LB_1RC0LC_1RD1LD_1LA0RB` | `T3.lean` 866 + `T3Model.lean` 1,475 | 2,341 | left pass = carry mod 3 over runs (`lp`), right pass reads gaps (`rp`) | **none**: §16–17 of `4x2-block-bouncers.md` show no local-feature linear measure exists (LP dual is a pumping cycle); the proof is a five-step structural argument (Gemini's) over token words |

- **Calls, scan layer.** Each pass is a token transducer; T25's `TT` is a genuine recursive
  scan (nested bouncer, calls on answers) and fits mirrored Calls with **`Int` tables**
  (`gr`: growth ≤ 4 per pass, accumulated over `n` passes by the recursion). T16's `sp`/`pr`
  are tail-recursive transducers that end at a *turn* and hand the word to the other pass; as
  Calls scans they need the **word-carrying exit leaf** (the pass ends at a turn, not by
  crossing back over its start).
- **Outer layer, the notable part.** T16 and T25's measures are additive finite-state costs
  *on the word with its leading clean part removed* (`V k R`, `strip01`); T26's is the same
  shape after `strip3` (and already mechanized by `Ltg`). So the restart iteration of three of
  the four *does* have a weighted-automaton rank, if the rank may ignore a leading periodic
  pad. Two ways to state that: a weighted automaton read from the **near** end (a 2-state
  "still in the pad" flag), or a **frame whose context is a regular/periodic language**
  (`lam = pad^k` for every `k`, as `V k` and T10's `AllPads` already do by hand). With a
  restart construct in Calls (a leaf "the bounce reaches the frontier with answer `y`; rank
  the frontier word") T16's `vall`/`mu` (~220 lines) and T25's `dec`/`gr`/`mu` (~350 lines)
  would become checks.
- **T3 is bespoke** and by its note provably outside any local linear measure. T3Model's
  abstract-predicate form (`settles` for any `P` closed backward under bounces, §17's
  junk argument) is itself a reusable pattern.
- **Reuse:** the CPS views (`hs`, `g_marked`, `g_same`, `al0`…`dr1`) are the machine table
  restated, ~80 lines in each of T3, T16, T25, T26 and S3: one generic lemma
  (`G q t ← G (step …)`, or Macro rules) covers them. The junk induction could be one
  `Utmost` theorem ("from every exempt turn, the next turn has a strictly shorter untouched
  tail or is at the frontier"), 20–45 lines saved per proof.
- **After:** T16 787 → ~450 (views, junk, measure as a check), T25 1,057 → ~550, T26 701 →
  ~560 (views, junk), T3 2,341 → ~2,150 (views, junk only). **Blocks ~4,890 → ~3,700.**

### Seas [doc for all four, body for S2's measure and S3's `FR`]

| machine | file | lines | structure |
|---|---|---|---|
| S1 `---0LB_1LC0LC_1RD0LA_1RB0RB` | `S1.lean` | 575 | a bounce from the left end (run macros `run_right`/`run_left`, `a mod 3` cases); outer by strong induction on `cnt` (number of 1s) with a `travel` sub-induction (the mark walks to the next 1) |
| S2 `1LB---_0RC0LD_1RB1RA_0LB0LC` | `S2.lean` | 800 | left kind: induction on the word beyond the mark; right kind: launches over a **stack of defects** on untouched junk, lex measure `(|S|, K+N, N)` with its own `Le3`/`Lt3`/`lex3` |
| S3 `---1LB_1RC1LC_0LA1RD_1RB0RB` | `S3.lean` | 858 | the left pass `FR L s out` is a recursive scan (6 rules, two return phases B/D, a nested call on `1 :: answer`); `fr_Q`: `|out| + e01 out ≤ |L| + e01 L + 1`; outer `mu v = 2(|v|+3+e01) + [v starts 1]` behind a body `(110)^k` |
| S4 `0LB---_1LC1LB_1RD1LA_1RB0RD` | `S4.lean` | 1,044 | a bounce reading units `000`, `1^a 010` up to a terminal, images by `reads`; outer: two inductions on `tl` (length to the last 1) over the `isI` language |

- **S3 is the cleanest Calls fit in this slice after #17's kind.** `FR` is a mirrored `Prog`
  (phases B, D; `t1DB`/`t1DD` call on `r`, then on `1 :: M`), `lp` is `link`, `fr_B`/`fr_D11`
  are zero-weight regular invariants, and `fr_Q` is a cost check with a far-end weight
  (`e01`: a lone final 1, a 2-state automaton) and an **`Int` table** (+1 growth). Lines
  124–525 (~400) → ~80. The outer `mu` is again finite-state additive behind a periodic body
  `(110)^k`: the restart + pad-frame extension would take `wall_step`/`fr11`/`fr_all` too.
- **S4**: the bounce is a transducer over units with an unbounded run inside `B_a = 1^a 010`
  (`run_cyc`, `run_unit` — Macro rules with an affine exponent), ending at the frontier
  (word-carrying exit). The outer `tl` is a far-end 2-state cost, but the induction is
  two-level (`nearA` under a hypothesis about all `isI` words of bounded length, then `allI`):
  a lex pair, with the `isI` language as a regular side condition. Restart extension with a
  lex pair of finite-state costs would carry it.
- **S1**: the outer is lex (`cnt`, distance of the mark to the next 1). `cnt` is additive;
  the travel distance is "zeros before the next 1 after the mark", finite-state from the near
  end. Same extension family as T10/T25 (near-end reading).
- **S2 is bespoke**: the stack-of-defects argument has a lex triple over `(|S|, K+N, N)`
  where `K` is a stack depth; it duplicates BinCounter's `lexInd` as `lex3`.
- **After:** S1 575 → ~470 (Macro for moves, shared exempt tail), S2 800 → ~720, S3 858 →
  ~480 (Calls + Int tables for `FR`; restart would take it to ~350), S4 1,044 → ~900.
  **Seas ~3,280 → ~2,570** (or ~2,300 with a restart construct).

## Synthesis

### Per machine

| # / name | lines now | layers (rough share) | Calls fit | after |
|---|---|---|---|---|
| T21 | 112 | emitted rank only | n/a (already a certificate) | 112 |
| T10 | 663 | steps 110, scan 110, carry 80, outer wall 150, nonhalt 130, left/dispatch 85 | scan: extension (Int tables, exit into caller family); outer: extension (restart + pad frame) | ~425 (~300 with restart) |
| BinCounter | 1,591 | cert 100, moves+run macros 320, word algebra 105, list-of-runs 140, abstract counter 760, frontier 200 | mostly bespoke; moves are `Utmost.Macro` (unused today) | ~1,330 |
| Nested | 1,799 | cert+plumbing 125, scan/walk 210, rule 70, run-length bridge 365, NestedShift 970 | scan: mirrored Calls; outer bespoke | ~1,400 |
| AT1 | 1,088 | cert 95, `Run` 95, `vN`/totality 155, potential+rewrites 400, machine bridge 255 | scan: mirrored Calls + Int tables; outer bespoke | ~700 |
| AT2 | 3,627 | `fg`+bridge 300, cycler family 280, Word 300, Abs 810, 1-/0-ending halves 1,570 | scan: extension (two entries, Int tables); images of F/G: Calls zero-weight check; Abs: candidate generic theorem | ~2,900 |
| T16 | 787 | cert 85, steps+views 90, passes 220, junk 15, measure/frontier 300 | passes: exit leaf; outer: restart + pad frame | ~450 |
| T25 | 1,057 | cert 85, steps+views 90, left pass `TT` 270, growth `gr` 215, measure 135, right pass/junk 45 | `TT`: mirrored Calls + Int tables + 2 entries; outer: restart + pad frame | ~550 |
| T26 | 762 | cert 90, steps+views 90, passes 110, gap map 180, Ltg bridge 160 | outer already `Utmost.Ltg`; passes: exit leaf | ~560 |
| T3 | 2,341 | machine side 866 (views, passes, junk), T3Model 1,475 | bespoke (no local linear measure exists, note §16) | ~2,150 |
| S1 | 575 | moves 100, bounces 110, outer 110, exempt tail 80 | scan small; outer lex (count, travel) | ~470 |
| S2 | 800 | bounce 90, exempt shapes 95, stack-of-defects outer 440 | bespoke | ~720 |
| S3 | 858 | cert 110, views 65, `FR`+`lp` 165, `fr_Q` 170, outer 240 | `FR`: mirrored Calls + Int tables (full fit then); outer: restart + pad frame | ~480 (~350) |
| S4 | 1,044 | moves/words 290, bounce 160, reading 95, lengths 145, outer 265 | bounce: exit leaf + Macro; outer lex on `tl` | ~900 |
| M4 (#10, open) | 767 | — | `Scan`: **full fit as it stands**; `Visits`: open restart | — |

Totals for the 14 proved machines: **17,040 → ~13,100** with the extensions below but no
restart construct; ~12,300 with it. Most of what remains is bespoke arithmetic (NestedShift,
BinCounter's abstract machine, T3Model, AT2's halves, S2's stack, AT1's potential).

### Extensions ranked by reach in this slice

1. **Shared boilerplate, no Calls change** (all 14). Repo-wide: the right/left-frontier exempt
   tail (`blank_of_classR/L` + `machineExempt_spec` + `exempt_settles`) in 28 files; the CPS
   view lemmas (`hs`, `g_marked`, `g_same`, per-state views) in 21; `rep_snoc`-style list
   lemmas in 23; `endless` in 4; `lexInd`/`lex3` in 2. Roughly 2,500 lines repo-wide.
2. **Signed (`Int`) tables in `check`** (5: T10, AT1, AT2, T25, S3). Every growth lemma here
   (`Q.bound` +2, `Run.length` +1, `fg_len` +2/+1, `gr` +4, `fr_Q` +1) is a table entry with
   a negative fall; calls still need strict falls. `ok`'s `D` and `d` become `Int`.
3. **Mirrored scans** (6: Nested, AT1, AT2, T25, S3, BinCounter's glider). Cheap: mirror the
   machine and frame (`infer.py --mirror` already does it on the Python side).
4. **Exit leaves that carry the word** (5–6: T10, BinCounter, T16, T26, S4, Nested). A scan
   that ends at a turn or at the far frontier, handing its output to the outer family, with a
   cost bound checked like `ret`. This is the bridge Calls' `stop` doesn't provide.
5. **Restart iteration ranked by a weighted automaton, with a periodic pad that rides along**
   (clean: T10, T16, T25, S3; with a lex pair: S1, S4; T26 is already `Ltg`). The outer
   measures of the closed bouncers/counters *are* finite-state additive once the leading
   clean part (`(000)^k`, `(111010)^k`, `(01)^k`, gaps 3, `(110)^k`) is weightless. Stated
   either by a near-end automaton or by frames with `lam ∈ pad*`. This does not contradict
   the calls lane's #21/#38 result; it says the closed proofs' restarts were of an easier kind.
6. **Several entry points** (2: AT2's `F`/`G`, T25's `TT false`/`TT true n`).
7. **`Calls.Abs`, suffix-pattern closure of a restart map** (1 here: AT2). Generic over
   `Prog`, it would be an outer-layer tool; worth testing on the open holes.
8. **Existing modules not used:** `Utmost.Macro` would carry the affine run moves in
   BinCounter, S1, S4, T25, Nested (none import it); `Utmost.Ltg` is used only by T26.

### On a generic counter theorem

There isn't one arithmetic skeleton here. T10 and BinCounter share "binary increment on a digit
region, overflow into a continuation" (BinCounter's `comp R = 2^|R| − 1 − value`; T10's `pad`
and `carry`), and a lemma for that ("a region that increments each bounce and overflows into
something smaller settles") would save ~100–150 lines between them. T21 needs no arithmetic.
The nested family are three different nested recursions (run-length lex; padded binary value
plus a regular potential; pattern abstraction). T3 is a mod-3 carry with no local measure.
What the counters do share is the pad-invariant restart rank of extension 5: the low digits
or clean blocks ride along unchanged, and the rank is on what's past them.
