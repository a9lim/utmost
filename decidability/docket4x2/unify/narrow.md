# Unifying the (4, 2) hand proofs: the Narrow / Narrow2 / GapScan / BDScan / CDScan slice

Reader lane of 2026-12-31. Measured against `Utmost.Calls` (`lean/Utmost/Calls.lean`; worked
example `Few6/F17`). Marks: [body] = checked in a proof body, [doc] = inferred from module
docstrings / statements, [note] = from the `4x2-*.md` prose.

Slice: `lean/Decidability/M4N2/Narrow/` (NarrowBatch: N2, N3, N6; Narrow2Batch: N23, N26, N27,
N28+N34, N30, N31, N36, N37, N38 (open, partial), N43 (open, partial), N48, N49, N50, N53, N54,
N55, N56, N57, N65, shared DScan), plus `GapScan/` (used by N30 and Few2/F16), `BDScan/` (used by
N38 and Few6/F19), `CDScan/` (used by Gliders M6, M7). 14,759 lines in all.

## Machine by machine

### #2 `1LB---_1RC0LD_1LD0RD_1LA0RC` — `Narrow/N2.lean`, 1 file, 501 lines [body]

Layers (line counts from the section markers):
- Generated three-part certificate (closed set, exempt `C:.*[0]`, `D:.*1[0]`, 12-level rank) and
  `machine_decided_of_exempt`: ~107 (50 of them the docstring).
- Settling helpers (`settles_of_run`, `settles_same`, `sym_cases`): ~30.
- Word datatypes for the pass/sweep (`YB`, `GB`, `flatY`, `flatG`, `sweepG`, `phAfter`, two list
  lemmas): ~65.
- Step lemmas, each `⟨k, rfl⟩` or `cases r <;> rfl`: frontier prefix (`F_*`, 20), pass blocks
  (`run_000/001/101/100*`, `halt_*`, `p_nil`, ~55), sweep blocks (`sw_t/s/end`, ~30): ~105.
- Inductions: `sweep` (over `YB` blocks with a phase bit), `pass_z`, `pass2`, `pass1` (three cells
  at a time, length induction), `round2/3`, `case100`, `frontier`: ~100.
- Exempt-class decoding (`machineExempt_spec`, `dL_one`, `left_of_class`, `blank_of_classR`,
  `exempt_settles`): ~53.
- Result boilerplate (`decider`, `decided_table`, `code_eq`, `decided`): ~22.

Calls fit: **bespoke outer, mechanizable steps.** The "scan" here is not a recursive scan with
returns: a leftward tail-iterative pass over the left word that accumulates a structured right
half `Y ∈ (111|110)*111`, then a rightward sweep over exactly that `Y`, then two more rounds over
the structured words the sweep left. No measure beyond the length of the round-1 word. A `Calls`
frame has a *free* caller tape with no invariant, so the pass's stop into the sweep (which needs
`Y` in a block language) cannot be an `E` leaf. What would carry it: **regular invariants on the
free tails** (an automaton state attached to `l` in the frame / `E` leaves), plus **mirrored scans**
(leftward pass). The step-lemma layer (~105) is exactly what `Macro.microN`/`link` replays.
Estimate after porting: ~380 as is (step lemmas → a handful of `decide` checks saves ~70; the
rounds stay); ~250 with a "tape-language" extension that lets each round be a `Prog` whose stops
carry a regular language of the left/right tape.

Exempt-class decoding (~50 lines: spec by `decide`, then peel one cell of the side automaton per
pattern cell) recurs in N2 and N37 (below) and elsewhere in `(4, 2)`; a generic
`Mitm.exempt_pattern` theorem (class ↔ the regex the generator was given) would remove it.

### #3 `---1LB_0RC1RD_1RB1RC_1LA0LD` — `Narrow/N3.lean`, 103 lines [body]

Pure generated ordinary certificate (custom side automata that parse runs; 13-level rank) plus
the 20-line result block. Nothing hand-written. Calls: not applicable; already minimal.

### #6 `1LA0LB_0LC---_0RA1RD_0RD0RC` — `Narrow/N6.lean`, 113 lines [body]

Same as #3: generated certificate over run-parsing sides (19 levels) plus the result block.
Not applicable; already minimal.

### #37 `---0LB_1RB0RC_1LD1RC_0LB0LA` — `Narrow/N37.lean`, 1 file, 596 lines [body + note §1–2]

Layers:
- Generated three-part certificate (exempt `C:1*01*[0]`, 21 levels): ~114 (docstring ~50).
- Helpers (`ones`, settling): ~42.
- Machine rules on unary runs: `hole_step/run/merge`, `sweepC`, `round`, `rounds` (induction on
  rounds `r`), `end0/1/2`: ~75. These are affine-run rewrites (`x 0 1^b C0 → x 1 1 0 1^(b-3) C0 1`),
  i.e. exactly `Utmost.Macro` rules with a run variable and `iterL`/self-induction steps.
- Two-run visit map `S a b` (`visit0/1/2`, `S_one/two/zero`): ~45.
- Base-3 arithmetic (`strip`, `decomp`, `phase` by strong induction on `3^J − 1 − u`, ~15 small
  omega lemmas split out to avoid `Classical.choice`), `S_pop`, `S_all`: ~200.
- Exempt-class decoding (`classL_spec` via three hand state sets `Lz/L1/L2`, `blank_of_classR`,
  `exempt_settles`): ~95.
- Result: ~22.

Calls fit: **bespoke.** There is no scan on words: the exempt set is two unary runs `1^a 0 1^b`
and the argument is a map on `(a, b)` in base 3, terminating by a descent at scale `log m`. A
weighted automaton cannot read base-3 digits of a unary run (the growing note says as much).
The rule layer (~75) fits `Macro.checkRules` as it stands (runs with affine exponents). After
porting: ~470 (Macro for the rules saves ~50; a generic exempt-pattern decoder saves ~70).

### #23 `---0LB_1LC1RD_1RD1LD_1LA0RB` — `Narrow/N23/`, 11 files, 1,415 lines [body for Scan, Trace, Returns, Decided, Weight head; doc for the rest; note §20]

Same family as #17 (one transition apart in shape): a scan `F w` starts in B right of a blank
(`lam = [O]`), returns A–D with `rho` = `11101`, `01`, `101`, `1101`; `T`/`U` are the caller's
next left cell. Every nested scan (`P`, `E`, `H`, `G`) is the same F-scan with a fixed `pre`/`ctx`
(`P w = F (1w)`, `E = U U P`, `H = T E`, `G w = E (a w)`), so **one `Prog`** covers it.

Layers:
- `Rank.lean` 78: generated cert (exempt `D:.*10101[0]`, `B:[0].*`), `code_eq`.
- `Scan.lean` 149: families and `To`/`Stops` combinators (~45), 16 step lemmas `⟨k, rfl⟩` (~20),
  ~25 derived composite returns (`To.E_A`, `H_d`, `To.G_B`, …, ~50). This is what `link` replays.
- `Weight.lean` 258: three costs (`weight`, `measure`, `budget`) priced per 1-run block `[k] =
  1^k 01`, the *first* block priced specially, period 4 in `k`, plus `zz` = number of `00` pairs.
- `Trace.lean` 112: an inductive chain `Trace z m w` bounding the tail chain
  `G w → B(a x) → G(11x) → …` with weights ≤ `m − 2i`; `Report` (what `H w` does).
- `Induction.lean` 131: lexicographic order (`zz`, then `mu`, then length with a `[7]` tie-break).
- `Short.lean` 115 + `Long.lean` 194 + `Runs.lean` 90: per-first-block reports — the hand
  version of `check`'s walk, one case per `k mod 4` / `k < 8`, with cost arithmetic.
- `Returns.lean` 134: classify returns under `Ready n` (`Returns`/`Pair`/`Exit` inductives) —
  the hand version of `Ev` + `total`.
- `Total.lean` 63: induction on `zz`.
- `Decided.lean` 141: blank-left-end restart `leftAblock` (lex strong induction on (`zz`, `wt`)),
  `Returns.settles` (induction on the left word: the left continuation), exempt entry (~40),
  dispatch.

Calls fit: **extension-needed.** The grammar is squarely `Prog`-shaped. Three things are missing:
1. **Tail restarts in a scan** (`G y ⟹ G (11 w)` happens *without* returning past the scan's
   left boundary: same left tape, new input). `call` needs a nonempty `ctx`; a `jump pre k`
   constructor (continue as the root scan on `pre ++ x`, same frame) ranked by the same `D`
   bookkeeping would turn the whole `Trace` layer into a strict fall per jump.
2. **Lexicographic cost**: `zz` (additive, a depth-2 definite automaton) first, then the block
   weight. When `zz` falls the weight may rise without bound, so no single additive cost
   (`K·zz + W`) works. `check` over a pair `(A₁, T₁), (A₂, T₂)` with lex comparison of the `D`s.
3. **Signed credits / a final weight**: the first block is priced differently, which a far-end
   automaton sees only in its final state; `mu = cost + g(color)` needs `Int` table entries
   (bounded rises allowed), not `Option Nat`.
With 1–3: grammar + automata + tables ~120, `Rank` 78, left continuation + exempt + dispatch
~110 → **~310** (from 1,415). With Calls as is (scan-only): `link` replaces the step lemmas and
the composite returns (~70 of `Scan.lean`) and perhaps `Returns.lean` (~134) if the lex induction
is kept by hand on top of `Ev`: **~1,200**.

### `GapScan/` (shared by #30 here and #16 in `Few2/F16`), 2 files, 338 lines [body]

Already a small generic layer: one module for the two tables that differ only at `D1`
(`table act`). `Scan.lean` 172: gap encoding (`bits`, `pref`, `Pos`, `count` of even gaps, ~60),
families `F/S/G/A/B`, `T/U/supply` combinators (~45), step rules (`F_zero`, `U_A`, `U_B`, `T_A`,
`T_B`, `G_nil/zero/long`, ~35), two run inductions (`F_pad`, `supply_even/odd`). `Frontiers.lean`
166: given `Total act` (every scan stops or returns A with a positive first gap), all starts
settle — the left continuation by induction on the left word (`Return.one/zero/settles`), the
blank-left-end B restart bounded to one retry (`leftB_unit`, `supply_result`), and state dispatch.

In `Calls` terms the scan is a frame with `s0 = B`, `lam = []`, returns A with `rho = [0]` and B
with `rho = [0, 0]`; `F (0v) ⟹ U (F v)` is `read 0 → call [] [1]`, and `U_A`/`U_B` are the
continuation (`ret B []`, and `read` of the answer's first cell then `ret A [0,1]`). So the scan
rules fit `Prog`/`link` at the cell level [body: checked `U_A`, `U_B`, `F_zero` against the table];
the gap encoding is a convenience of the hand proof that `Calls` would not need. `Frontiers.lean`
is a **left-continuation theorem** in miniature (see cross-cutting patterns).

### #30 `0LA0LB_1RB0RC_0RD---_1LA0RB` — `Narrow/N30/`, 6 files, 826 lines (+ GapScan 338) [doc + body for Scan, Weight, Decided; note §21]

Layers:
- `Scan.lean` 82: #30's own scan rules on gap words (`pair_*`, `turn_*`, `units_*`), composites
  of GapScan step rules. Fits `link` (as a cell-level `Prog` with nested calls; `G(p,p,w)` makes up
  to two further calls on the answer).
- `Stable.lean` 106 + `Pure.lean` 173: words with no even gap. `K` (the scan on `p w` with the
  `d p` prefix stripped), a *stability* invariant of live answers (`K(p,x)` settles and `K(x)`
  settles or yields `p^(3j+1)`), and induction on `excess` (Σ max(k−3, 0)) then number of gaps.
- `Weight.lean` 150: the cost through the first even gap (`width` + a 7-valued `Tag` credit).
- `Bound.lean` 216: the case analysis that a scan preserving the even count doesn't raise the
  cost (`Form`, `Bound`, `Scan`, `scan_zero`, `scan_units`, …) — hand `check`.
- `Decided.lean` 99: triple lexicographic induction (even count, cost, length) → `Total`, then
  GapScan's frontiers, code and dispatch (~30).

Calls fit: **extension-needed, heavy (close to bespoke).** The scan layer is Calls-shaped.
Termination needs (a) a **lexicographic** measure (even-gap count, then cost, then length);
(b) a **truncated cost**: `width (k :: w)` drops `width w` when `k` is even, so the cost counts
only the prefix up to the first even gap. That is not additive in Calls' sense
(`cost (pre ++ x) = cost x + costOf pre (color x)` fails) — it needs weights read from the near
end with an absorbing state; (c) the **stability invariant** on answers of the odd-gap scan
`K`, a statement about what the scan does on `p :: x` for every answer `x`. A `none` table entry
can state it only if the automaton separates answers from other words; untested.
After porting: as is, `link` replaces `Scan.lean` and GapScan's step rules (~100 saved) →
~1,050 with GapScan; with lex + truncated costs perhaps ~600; the stability layer probably
stays by hand.

### #26 `0LA0LB_1LA0RC_1RD---_1RB0RD` — `Narrow/N26/`, 6 files, 666 lines [body for Scan, Tape; doc for the rest; note §22]

Layers:
- `Scan.lean` 124: the scan as an inductive relation `Scan w r` on the **left** word (A reads
  nearest first; returns b/c/d to the right half), 8 rules incl. one with two calls (`b0`); `val`
  (binary value, sentinel 1); `falls`, `scans` (totality by strong induction on `val`),
  `Scan.unique`.
- `Tape.lean` 106: generated closed set (~30), `escape`/`glider` closed-set lookups, `Arrive`, and
  `Scan.sound` (each rule replayed: `⟨k, by cases r <;> rfl⟩`) — this is `link_sound`.
- `Words.lean` 119: shapes of returns (an initial 1 forces stop or a b/d return starting `10`,
  etc.) — regular invariants of answers.
- `Restart.lean` 172 + `Frontier.lean` 75: the right-frontier restart argument (`Front`), the
  forced `b,d,b,d,d` sequence, `P^m 0 t` stacks by strong induction on `val t` — outer argument.
- `Decided.lean` 71: induction on the unprocessed right half (`Right`), dispatch, code.

Calls fit: **scan-only (mirrored).** `Scan` + `Scan.sound` are `Ev` + `link_sound` for the mirror
image (`lam = []`; rules read cells of the left word). Totality does not need `val`: returns keep
the length, so both calls of `b0` are on words shorter than the input, and `total` with a
one-state, weight-1 automaton suffices [body: checked the rules]. `Words.lean`'s shapes are
regular invariants of the answers, the kind #17's zero-weight `paired` check proves. The outer
restart argument is a binary (multiplicative) descent through restarts, which no additive
automaton cost gives; it stays by hand. Needs: **mirrored frames** (or `Calls` applied to the
mirrored machine via `Utmost.Symmetry`), and **derived rule lemmas** from a `Prog` (inversion
and determinism of `Ev`, `Scan.unique`), since the outer argument cases on the scan's rules.
After porting: ~430 (Scan + sound + Words → ~90 of data and checks; Restart/Frontier/Decided
stay ~320, a little longer if inversions of `Ev` have to be restated).

### #65 `0LA0LB_1LA0RC_1RD---_1RB0RB` — `Narrow/N65/`, 6 files, 894 lines [body for Scan, Decided diff; doc for the rest; note §23]

#26's sibling (differs at D1). Layers:
- `Scan.lean` 162: left scan relation (11 rules, two with two calls: `b0`, `pd`), return shapes
  in the result type (`Block` = `R x | S x`), `val` + length bounds, totality.
- `Tape.lean` 101: machine, a stopping predicate (left escape + two glider families, `Utmost.Local`
  style), `Scan.sound` (the link).
- `Glider.lean` 89: the two glider families are perpetual (`stripe_step` via scan rules).
- `Prefix.lean` 242: three return classifications proved together by induction on length (for
  `S x`, `S G v`, `S S G v`), with `Clean v` (no c return) — invariants of answers.
- `Frontier.lean` 229: restart at the right blank; `SR T^k x` by induction on (k, |x|).
- `Decided.lean` 71: identical to #26's up to one line (`h.d` vs `h.b`), the stop predicate and code.

Calls fit: **scan-only (mirrored)**, as #26. Totality by length works here too (`pd`'s second call
is on `S x`, one cell shorter than `P w`) [body]. `Prefix.lean`'s classifications are invariants of
answers on regular input families; whether a zero-weight automaton expresses `Clean` (a fact about
the scan's behaviour, not a regular property a priori) is open — plausible since `clean_r` says every
R-block is clean. `Glider.lean`'s perpetuity and the restart descent stay by hand. After porting:
~650 (Scan/sound → ~90; if Prefix's classification goes through a zero-weight check, ~500).

Sibling duplication: #26/#65 share the machine shape, the left-scan encoding, `Arrive`, `Right`,
and `Decided.lean` nearly verbatim; a GapScan-style shared module (`table act`) would remove ~100
lines across the pair even without Calls.

### #31 `0LA0RB_1RA0LC_1LD---_1LB0LD` — `Narrow/N31/`, 6 files, 557 lines [body for Scan, Cost; doc for the rest; `4x2-zigzag5.md` §4]

The closest thing in the slice to what `Calls` generalizes: a rightward scan `Scan w u`
(11 rules), a 12-state far-end automaton with weights `w0`/`w1`, credit tables per (phase, input
colour, answer colour) packed six bits an entry, and one `decide +kernel` per rule
(`pair_check`, `ib_check`, …, `again_check`). Layers:
- `Tape.lean` 130: machine, stop predicate (glider + blank-left A), `Scan.sound` (link).
- `Scan.lean` 110: the relation; `Size` (returns have length |w|+1, b returns start with 1);
  totality by length then leading bit.
- `Cost.lean` 104: automaton, tables, 9 kernel checks (= `Calls.check` by hand).
- `Bounds.lean` 67: `Scan.bound` by induction over the rules (= `Calls.bound`).
- `Frontier.lean` 64: the restart at the blank left end, descending in `cost + bonus(color)`
  (`pair_bonus`, `b_bonus`, `d_bonus`).
- `Decided.lean` 82: left continuation `Left l` by induction on the left word, dispatch.

Calls fit: **extension-needed, light.** Three differences from `Calls` as it stands, each seen in
the body:
1. **Tail call** `again : Scan w (ret b x) → Scan x t → Scan (0 :: w) t` — the callee's outcome is
   the caller's, on the same left tape. `call` needs a nonempty `ctx`; a `jump` constructor fixes it.
2. **Signed credits**: `Bound` is `cost x + credit ≤ cost w + 16`, so returns may *raise* the cost
   by up to 16 − credit. `Table` is `Option Nat` falls; it would need `Option Int`.
3. **Final bonus** on the colour of the whole word, used by the frontier descent.
With those, and the frontier restart expressed as a top-level `jump` loop ranked by the same
automaton, the whole of Scan/Cost/Bounds/Frontier and the `Scan.sound` half of Tape become data +
three checks. After porting: **~220** (from 557), the left continuation and dispatch kept.

### #27 `0LB---_1LC1RD_1LA0RD_1RB0RC` — `Narrow/N27/`, 5 files, 586 lines [doc + Scan/Clean/Words heads; note §25]

Layers:
- `Tape.lean` 94: machine, closed-set lookups, `Scan.sound` (link), `turn`.
- `Scan.lean` 186: leftward scan `Scan w u` (11 rules, one nested `nest`), `Size` (returns are
  longer by 1 or 2, so every call is on a shorter word), `scans`, and `Scan.cert` (the cost never
  rises; equality only along `Clean` derivations).
- `Words.lean` 67: the cost, odd-length runs after dropping leading zeros (`odd`, `cost`).
- `Clean.lean` 109: the equal-cost sub-grammar, parity of leading zeros (`Clean.parity`), the five
  forced prefixes, `realize`, `sharp` (the bound 5 is attained).
- `Decided.lean` 130: restart at the blank right frontier ranked by `6·cost + allowance`
  (`Budget`, `Scan.pay`), the right-half induction, dispatch.

Calls fit: **extension-needed, light.** The scan is mirrored `Prog` data with length-ranked
totality (plain `total`). `cert` is a `Calls.bound` with non-negative credits, positive off the
`Clean` paths. The five-restart bound is "cost plus an allowance that is a function of the word's
near prefix and the parity of its leading zeros" — a **final bonus** on the colour (a far-end
automaton's final state does see the nearest cells). The restart itself (c(x) → F x, d(x) → F(0x))
is a top-level **`jump`** loop. With mirror + jump + final bonus, Scan/Words/Clean/most of Decided
become data + checks: **~230** (from 586). Without them, scan-only saves ~120 (→ ~470).

### #34 `---1LB_1LC1RD_1RD0LD_1LA0RB` and #28 `---1LB_1LC1RD_1RA0LD_1LA0RB` — `Narrow/N34.lean`, `N34Scan.lean`, `N34Decided.lean`, `N28.lean`; 834 lines [body for N34Scan; doc for the rest; note §18–19]

Layers:
- `N34.lean` 95: generated cert (exempt `B:[0]110.*`, 12 levels), `code_eq`.
- `N34Scan.lean` 268: rightward scan `Scan w a` (B on `w` with `10` to the left; returns b/d with
  `11v` / `0111v` on the right), `pop`, `Returns`, the three step lemmas `start_nil`, `push`,
  `extend`, `Scan.sound` (link, ~40); totality `scan_total` by lexicographic (`zz` = `00` pairs,
  then length) with the bound "`zz` never rises; at equality `|v| ≤ |w|` in B, `|w| − 2` in D"
  (~150).
- `N34Decided.lean` 277: the left-end visit `visit y`, `Scan.inert` (inserting `1111110` in front
  commutes with the scan: `lift`), `Good` (all pads at once), the outer descent by lex
  (`zz (0Y)`, `2|Y| + credit Y`) with credits 14/9/5 for short initial runs, and #28's decider.
- `N28.lean` 194: #28 differs from #34 only at C0; every C0 after the first step has a 1 to its
  right (`Inv`), where #28's three-step detour lands where #34's one step does (`sim`); the other
  class halts. Bespoke but generic in shape (see cross-cutting).

Calls fit: **scan-only now; extension-needed (lex + jump) for the rest.** In Calls terms the frame
is `s0 = B`, `lam = []`, return on the `0` of the token with `rho_b = [1,1]`, `rho_d = [0,1,1,1]`;
`push` is `read 1, read 1, call [] [0,1]` and `extend` is `read 0, call [] [1]` [body]. So `link`
carries `Scan`, the step lemmas and `Scan.sound` (~80). Totality needs a **lexicographic** pair
(`zz`, length): the note does not bound how much the length rises when a `00` pair is lost, so no
`K·zz + |w|` is known to work (§17 found `K = 16` empirically for the *outer* measure, not this
one). The outer loop is a restart at the blank left end (**jump**) under a lex measure with
a final-state credit, plus the pumping lemma `Scan.inert`, which is a derived-rule fact about the
`Prog` (two scans related by a fixed prefix), bespoke as things stand. After porting: scan-only
~740; with lex + jump ~500 (N28's 194 and `Scan.inert` stay).

### #36 `---0LB_1RC1LD_1LA0RD_1RC1RA` — `Narrow/N36/`, 6 files, 505 lines [body for Scan, Cost decls; note §34]

Layers: `Scan.lean` 43 (leftward scan, 6 rules, one nested: `nest : Scan w (c x) → Scan x u →
Scan (1w) (tick (tick u))`); `Tape.lean` 98 (machine, glider `perpetual` + `perpetual_sound`,
`Arrive`, `Scan.sound` = link); `Cost.lean` 95 (6-colour far-end automaton, credits, 7 kernel
checks incl. `drop_check` for pairs of c returns with the bonus); `Bounds.lean` 82 (`Scan.bound`,
`scans` by strong induction on the weight); `Frontier.lean` 102 (right-end restarts: at most the
c→c pair, ranked by `M = W + bonus`); `Decided.lean` 85 (`Right` induction on the unprocessed
right half, dispatch).

Calls fit: **extension-needed, light** — the same three as #31, seen in the body: **signed credits**
(`credit` bounds `W(x) − W(w)` by `5 − entry`, so d and a returns may raise the weight), a **final
bonus** on the colour (`measure = cost + bonus`), and the right-end restart as a top-level **jump**
loop; plus the **mirror** (left word). `tick` is a fixed continuation after a call (`next q` =
`ret q' pre`), which `Prog` already expresses. After porting: **~200** (from 505): data +
checks ~80, glider and dispatch ~100.

### `Narrow/DScan/` (shared by #48, #49, #50), 3 files, 286 lines [body for Pass, Growing head]

`Pass.lean` 118: the #49/#50 table parametrized by one bit (`machine d`), escape predicate with a
translated-cycler nonhalting proof (`forever`, `escape_sound`), `Pass`/`Stops`/`Done` (iterated
passes), run lemmas (`gap`, `lead`). `Growing.lean` 84: a **machine-free word grammar**
(`Returns`, `Ends`, `Finishes`) realized on #49 leftward and on #48 rightward, and the growing-gap
induction (`through`: `F²(1 0^n 100 w) = 1 0^(n+1) 100 F(w)`, so a finite pass sequence on `w`
gives one on `block n w` for every `n`; `total`). `Decided.lean` 84: lifting `∀ w, Done d w` to
every start (right-half induction, `zero_all`).

This is already the `Calls` idea (grammar as a relation, realized per machine) done by hand, and
already in both directions. `Returns` is `Prog`-shaped: a pass with one nested call
(`nested : Returns w x → Returns (block 0 w) (0100 x)`) and a run rule (`gap`), length-ranked.

### #49 `0LB---_0RC1LC_1RD1LD_1LA0RD` — `Narrow/N49/Decided.lean` 56 (+ DScan) [body; note §30]

`inner`, `returns`/`ends`/`realize` (the link for the leftward direction, ~30), `total`, decider.
Calls fit: **scan-only (mirrored).** The pass `F` fits `Prog` + `link` + `total` (length). The
outer argument is the *iteration* of `F` at the D frontier, which terminates by the growing-gap
simulation `through`, not by a measure (the gap grows every other pass) — bespoke, and the kind
of restart the calls note says additive costs fail on. After porting: ~45 own + the shared
Growing induction.

### #48 `0LA1RB_1LC1RC_1RD0LC_0RA---` — `Narrow/N48/`, 2 files, 173 lines [doc + body heads; note §32]

`Tape.lean` 89: machine, escape predicate with two hand translated-cycler proofs (`a_runs`,
`d_runs`), the rightward realization of `Growing.Returns` (the 111w case is 14 steps, 1100w
4 + 10). `Decided.lean` 84: frontier, left-half induction, states A/B/D dispatch.
Calls fit: **scan-only** (rightward `Prog`, same grammar as #49). Outer as #49. After porting:
~140.

### #50 `0LB---_1RC1LC_1RD0LD_1LA0RD` — `Narrow/N50/`, 3 files, 315 lines (+ DScan) [doc; note §31]

`Rules.lean` 128: the nested pass (`F(11w) = 011 E(w)`, `E(00w) = F(F(w))` — a call on a call's
answer, which `Prog` expresses), `Run p w` predicates. `Stack.lean` 124: a stack of pending tests
(`A`, `B`, `F`, `T`, `E`, `Q`) with a cost (A, F, Q cost 1; T 2), and the joint induction that
removing a block costs at most 1 (`zeroCost`, `blockCost`). `Decided.lean` 63: induction on the
input word for every stack, the `[]` and `11` special cases, decider.
Calls fit: **scan-only.** `F`/`T`/`E` as one `Prog` (length-ranked; `E(00w) = F(F w)` needs
`|F w| < |00w|`, which holds only if F's answer is at most one cell longer — unverified). The outer
argument is a cost on *stacks of pending iterations* at the frontier — an interesting object: a
`D` budget on the continuation of an unbounded restart, which is what `Calls` lacks for restarts.
Bespoke as things stand. After porting: ~260.

### #53 `0LB---_0RC0LC_1LA0RD_1LB1RD` — `Narrow/N53/`, 7 files, 859 lines [body for Stream head; doc for the rest; note §33]

Layers:
- `Stream.lean` 176: **a second "scans as data" formalism, independent of `Calls`.** Five
  operations `Op = t | u | k | r | f`, each reads one bit and gives `(emitted word, stack of ops to
  run on the rest)` (`rule`), `Eval stack w y` its meaning (`det`, `append`, `split`, `cons`),
  and a fuel-bounded prefix evaluator `read` returning `(output prefix, residual stack)`.
  Several mutually recursive scans (T in B on a 1, R in A on a 0, F with a waiting 1) are just
  different ops.
- `Tape.lean` 131 + `Total.lean` 122: the machine, escape predicate, realization of each op on the
  tape (the link), totality by length (every op adds exactly one bit; the nested `T(001w)` calls
  on a shorter word).
- `Cover.lean` 173 + `Data.lean` 92: a 564-row prefix cover (generated by `n53.py`), each row
  checked by the prefix evaluator in the kernel, 16 rows per `decide +kernel`.
- `Wall.lean` 84: `T^16 (p w) = p z w` for the 49-bit wall `p`, by `read` in the kernel; the
  visit jump.
- `Decided.lean` 81: frontier from the cover, right-half induction, dispatch.

Calls fit: **extension-needed (several scans).** Calls has one frame (one start state and
`lam`); #53 has three scans with different start states, which `Prog` cannot name. With
**multiple frames** (a `Prog` per scan, `call` naming its callee) the op table, `Tape`'s
realizations and `Total` become data + `link` + `total` (length). The outer argument is a
certificate (prefix cover + wall) over the *iteration* of the pass; it needs a prefix evaluator
of the scan language, which `Stream.read` is and `Calls` does not have. After porting: ~600 with
multi-frame Calls; ~450 if a generic prefix evaluator for `Prog` (output prefix + residual
continuation, fuel-bounded) replaced `Stream`'s. Conversely `Stream`'s one-bit-rule CPS form is
itself a candidate generic: it is `Calls` restricted to "read one cell, call a stack, prefix a
word", and it already has multiple scans and a prefix evaluator.

### #54 `0LB---_0LC1LA_1RD0LA_0RC0RD` — `Narrow/N54/`, 5 files, 474 lines [doc; note §26]

`Scan.lean` 120 (right scan `D w` with exits a/b/c, `E` postprocessing, returns keep the length so
the nested call on `00x` is shorter: length-ranked totality); `Tape.lean` 90 (machine, two
nonhalting tests, link); `Glider.lean` 97 (the left-frontier return commutes with prepending
`M = 10000`; `H⁴(M^k 0000000 1 v) = M^(k+2) …`, perpetual); `Frontier.lean` 93 (under any number
of M blocks, the two-visit laws and the E-iteration down to the marker); `Decided.lean` 74.
Calls fit: **scan-only.** Scan + link fit `Prog` (a call on `00 ++ answer` is a `next` call) with
`total` by length. The outer layer is a block-commutation law (`H(Mw) = M H(w)`) and a glider
family, bespoke. After porting: ~370.

### #56 `---0LB_1RB0RC_0RA0LD_1LC1LD` — `Narrow/N56/`, 4 files, 493 lines [doc; note §27]

`Pass.lean` 108 (rightward pass `f`: `f(0w) = 1 f(w)`, `f(101w) = 011 f(w)`, `f(11w) = 010 w`, C/D
return recorded as a bit); `Tape.lean` 103 (link); `Contexts.lean` 167 (iterations X of `f` and Y
of `t = 1 f`, three block laws `t(101w) = 101 t(w)` etc., twelve contexts closed under removing
one input block, joint strong induction on |w|); `Decided.lean` 115.
Calls fit: **scan-only.** The pass is a tail-recursive `Prog` (length-ranked). The iteration
argument (contexts) is bespoke, and shared in shape with #55 and #50. After porting: ~400.

### #55 `1LA0LB_0LC0RD_0RA---_0RB1RD` — `Narrow/N55/`, 5 files, 609 lines [doc; note §28]

#56's mirror in structure: leftward pass (`f(0w) = 1 f(w)`, `f(100w) = 001 f(w)`,
`f(11w) = 000 w`); `Pass.lean` 101, `Tape.lean` 103 (link), `Contexts.lean` 144 (contexts =
X/Y + any finite string of f/t; block-removal maps A, B, C), `Normalize.lean` 147 (weight f = 1,
t = 2; removing `11` never raises it; strong induction on weight), `Decided.lean` 114.
Calls fit: **scan-only (mirrored).** After porting: ~510.

### #57 `0LB---_1LC1RB_0RD0LD_1LA0RB` — `Narrow/N57/`, 7 files, 664 lines [doc + Check/Invariant heads; note §29]

`Pass.lean` 100 (three modes G, L, P — P runs G twice — as `Eval : Mode → Word → Option Word`,
totality by induction on the word); `Tape.lean` 139 (joint realization of the three modes);
`Check.lean` 107 + `Invariant.lean` 135 + `Data.lean` 26 (a 2,557-state DFA with one root per
language `D_0 … D_85`, `D_{n+1}` = inverse image of `D_n` under the pass, rows with child indices
as witnesses, `D_84 = D_85` by one `decide +kernel`); `Frontier.lean` 87 (perpetual growth
families, the eleven-step escape); `Decided.lean` 70.
Calls fit: **extension-needed.** The modes need **several frames** (or modes as phases if they
share a start). The fixed-point check is a regular-invariant check in `Calls`' zero-weight sense,
but it needs (a) *both* directions (a word in `D_84` has a successful pass, i.e. `stop` excluded
for some colours — `ok` accepts every `stop` leaf today), and (b) witness rows, since walking all
pairs of 2,557 colours per phase is far beyond the kernel budget of `check`. A generic
"inverse-image fixed point of a scan" checker would be a natural Calls companion (it would also
fit any outer iteration whose pass is a finite transduction, e.g. #55/#56's `f`). After porting:
scan-only ~560; ~350 with a generic fixed-point checker over `Prog`.

### `BDScan/` (shared by #38 here and #19 in `Few6/F19`), 3 files, 327 lines [doc + decl lists]

`Tape.lean` 136: the two tables (they differ in whether a return over a left 1 keeps the state or
swaps B/D), the realization of the right scan R. `Scan.lean` 99: `R(1w) = B 00w`,
`R(01w) = B 110w`, `R(00w)` with a nested call on the first call's answer; every return adds one
cell, so the nested call is on a shorter word (length-ranked totality). `Reduction.lean` 92:
away from the edge a scan consumes a left cell; at the blank edge D halts via A and only B
restarts (reduction of the whole machine to the restart iteration).
Calls fit: **full for the scan layer** (one `Prog` per table, or the swap as a parameter of the
continuation; `link` + `total` with length) → ~90; `Reduction.lean` is a left-continuation
instance (see cross-cutting). After porting ~180.

### #38 `---1LB_1RC0LD_0RB0LD_1LA0LB` (open; reduction) — `Narrow/N38/`, 6 files, 688 lines (+ BDScan) [doc; note §36]

`Pair.lean` 156 (W: two B returns encoded as one derived scan, both directions), `Wall.lean` 88
(pairing preserves accessibility past the 27-step drift prefix), `Clean.lean` 99 (count of `111`
never rises under W; cut before the first triple), `Digits.lean` 140 (three-digit recursion,
both directions), `Exact.lean` 103 (reduction to `DigitTermination`), `Example.lean` 102 (a
certified chain of 12 paired returns, kernel derivation check).
Calls fit: the scan is BDScan's (full). Everything here is the open restart iteration —
**bespoke** (and the calls note found no additive cost for it). Two pieces are mechanical in
principle: `Pair.lean` is a *derived grammar* (a composite scan's rules from R's, both
directions), and `Example.lean` is evaluation of the scan on a concrete word, which a `Prog`
evaluator would make one `decide`. After porting: ~620.

### #43 `---1LB_0LA1RC_1RD0LC_0RC1LA` (open; reduction) — `Narrow/N43/`, 9 files, 1,042 lines [doc; note §35]

`Tape.lean` 102 + `Scan.lean` 74: the right scan D (C on a 0; returns b/c; `D(1x) = c(H(D x))`,
`D(00x)` nested on the answer; `|H(D x)| = |x| + 2`, so both calls are smaller).
`Reduction.lean` 105: left continuation, the edge restart. `Pass.lean` 95: four digit-level
operations (A, S, F, D') for the projected iteration. `Digits.lean` 134 + `Exact.lean` 94 +
`Prefix.lean` 173: the projection to digit jumps (both directions) and the constraint that every
jump is `p1u → q00u` with one unit of weight gained. `Example.lean` 113 + `Witness.lean` 152: an
explicit-stack derivation checker and 25 certified consecutive jumps (14 checkpoints, 66,264
stack steps).
Calls fit: **scan-only** for Tape/Scan (~176 → ~60); Reduction is a left-continuation instance;
the rest is the open iteration, **bespoke**. The explicit-stack checker is the third stack
evaluator in the slice (with #53's `Stream` and #50's `Stack`). After porting: ~900.

### `CDScan/` (shared right scan of #33, Gliders M6 and M7), 7 files, 788 lines [doc + decl lists]

`Scan.lean` 127 (`Variant` = plain | clear | turn, differing only at B1; `Eval v x t`; `push`,
`Resume`; returns add one cell; `Eval.unique`), `Tape.lean` 119 (realization, `perpetual` for
translated cyclers), `Total.lean` 116 (totality by length; the frontier reduced to accessibility
`Remaining v g` of the restart relation, with a nonhalting test `g`), `All.lean` 111 (left
continuation `Ready`, dispatch, `decided33` conditional on `Remaining plain`, `decidedM6/M7`),
`Rules.lean` 124 + `Power.lean` 95 + `Shape.lean` 96 (the restart-map algebra R, J, powers and
frames used by the M6/M7 glider proofs).
Calls fit: **full for the scan layer** (Scan + Tape + Total's totality, ~300 → ~90: one `Prog`
with the variant in the continuation, three `link`s). `All.lean` is a left-continuation instance.
Rules/Power/Shape are the outer restart algebra for the two gliders, bespoke. After porting ~580.

## Mirror scans need no extension

Eleven of the proofs scan the *left* word (#26, #65, #27, #36, #49, #55, parts of #2, and the
continuations everywhere). `Utmost.Symmetry` already has `TM.reflect`, `run_reflect` and
`machineDecidedBy_reflect`, so a leftward scan is `Calls` on `TM.reflect machine`, either by
proving the whole machine on its reflection and transporting `MachineDecidedBy` once, or by a
~20-line transport of `Reaches` per proof. I count it as "Calls as is" below.

## Summary table

| # | lines now | layers (scan / measure / outer / other) | Calls fit | est. after |
|---|---|---|---|---|
| 2 | 501 | 3-block left pass, right sweep over structured Y, three rounds; exempt decoding | bespoke (steps mechanical) | ~380 |
| 3 | 103 | generated cert only | n/a | 103 |
| 6 | 113 | generated cert only | n/a | 113 |
| 37 | 596 | unary-run rules, base-3 arithmetic, exempt decoding | bespoke (rules → Macro) | ~470 |
| 23 | 1,415 | #17-family scan; 3 block costs, trace chain, lex induction, left cont. | ext: jump/loop + lex + signed | ~310 (scan-only ~1,200) |
| 30 | 826 +338 GapScan | gap scan; truncated cost, lex, stability invariant | ext heavy | ~600 (scan-only ~1,050) |
| 26 | 666 | left scan (len-ranked); return shapes; binary-value restart | scan-only | ~430 |
| 65 | 894 | left scan; prefix classifications; gliders; restart | scan-only | ~650 (~500) |
| 31 | 557 | right scan, 12-state cost, frontier bonus — Calls by hand | ext light: jump + signed + bonus | ~220 |
| 27 | 586 | left scan (len); odd-run cost; ≤5 equal-cost restarts | ext light: jump + bonus | ~230 (scan-only ~470) |
| 34+28 | 834 | right scan, lex (zz, len); inert pumping, lex outer; #28 detour sim | scan-only; ext lex + jump | ~740 / ~500 |
| 36 | 505 | left scan, 6-state cost, pair-of-returns bonus | ext light: signed + bonus + jump | ~200 |
| 49 | 56 +286 DScan | pass (grammar shared with #48); growing-gap iteration | scan-only | ~45 own |
| 48 | 173 | same grammar rightward; gliders | scan-only | ~140 |
| 50 | 315 | nested pass; stack-of-tests cost | scan-only | ~260 |
| 53 | 859 | 5-op stream (own data form), prefix cover, wall | ext: multiple frames (+ prefix evaluator) | ~600 / ~450 |
| 54 | 474 | right scan (len); block commutation; glider | scan-only | ~370 |
| 56 | 493 | pass; 12 contexts | scan-only | ~400 |
| 55 | 609 | pass (left); weighted contexts | scan-only | ~510 |
| 57 | 664 | 3-mode pass; DFA inverse-image fixed point | ext: frames + two-sided regular check | ~560 / ~350 |
| 38 (open) | 688 +327 BDScan | pairing, digits, exact reduction, example | scan full (BDScan); rest bespoke | ~620 + ~180 |
| 43 (open) | 1,042 | right scan; digit projection; witness | scan-only | ~900 |
| CDScan | 788 | shared scan of #33/M6/M7; restart algebra | scan full; rest bespoke | ~580 |

Sum: 14,759 now. With `Calls` as it stands (scan layers ported, mirror via reflection): roughly
12,200 (saves ~2,500, mostly step lemmas, `Scan.sound`s, totality inductions). Adding the light
extensions (1)–(3) below: ~11,500. Adding lex (4) as well: ~10,400. With multiple frames and the
heavy ones too: ~9,700. The generic left-continuation theorem (cross-cutting) would take a
further ~1,000 off any of these. All rough, ±20%.

## Extensions that matter, by proofs unlocked

1. **`jump` — a tail restart / loop in a continuation** (continue as the root scan on `pre ++ x`
   in the same frame, ranked by the same `D` bookkeeping; at the top level, a restart at the blank
   end). Needed by #31 (`again`), #23 (the `G → G(11x)` chain), #36, #27, #34 (outer), and it is
   the shape of every frontier restart. Unlocks full ports of #31, #36, #27 with (2)/(3); part of #23.
2. **Signed credits** (`Table := … → Option Int`, bounded rises allowed): #31 (`cost x + credit ≤
   cost w + 16`), #36 (`W(x) − W(w) ≤ 5 − entry`), #23 (first-block corrections). Small change to
   `ok` (`D : Int`).
3. **A final bonus on the colour of the whole word**: #31, #36, #27 (allowance by near prefix),
   #23 (first block priced specially). Used by restarts, where the *whole* word's last-read
   (nearest) cells matter.
4. **Lexicographic pairs** (`zz` = number of `00` pairs, then an additive cost): #23, #34, #30.
   `zz` is itself a depth-2 definite automaton, so this is `check` over two `(Auto, Table)` with a
   lex comparison of the `D`s.
5. **Multiple frames** (scans with different start states calling each other): #53 (T/R/F),
   #57 (G/L/P), and the left continuation everywhere (see below).
6. Heavier, one proof each: truncated / near-end costs (#30), two-sided regular invariants with
   witness rows at thousands of colours (#57), regular invariants on the free tails (#2).

(1)+(2)+(3) together take #31, #36 and #27 to full ports (~1,650 → ~650); with (4) #23 and #34's
totality follow.

## Cross-cutting patterns beyond the scan layer

- **The left continuation** (induct on the unprocessed half; each cell is crossed by a phase
  map, halts, or launches a scan with a waiting cell; a restart at the blank end) appears in
  essentially every proof here: F17 `left`, GapScan/`Frontiers`, #23 `Returns.settles`, #26/#65/#36
  `Right`, #31 `Left`, #27, DScan/`Decided`, #48, #53, #57, CDScan/`All`, BDScan/`Reduction`, #43
  `Reduction`, #54–#56. 60–130 lines each. It is a second, mirrored `Prog` whose `call`s go to the
  first frame — so multiple frames (5) would make it data too, leaving only the blank-end restart
  as a hypothesis. A generic theorem "total scan + finite crossing table + blank-end hypothesis ⟹
  all starts settle" would remove ~1,200 lines across the slice even without Calls.
- **Block commutation / pumping**: `scan(u ++ w) = u' ++ scan(w)` for a fixed block — #34
  `Scan.inert` (`1111110`), #54 (`H(Mw) = M H(w)`, `M = 10000`), #55 (`100`), #56 (`101`), #65
  (`T`), #49/#48 (growing gap). Derivable mechanically by evaluating a `Prog` symbolically on the
  fixed prefix; a **prefix evaluator for `Prog`** (output prefix + residual continuation, as #53's
  `Stream.read` does for its own form) would make them `decide`s, and would also carry the
  derivation certificates of #38 (`Example`), #43 (`Witness`), #53 (`Wall`, `Cover`).
- **Stacks/contexts of pending iterations with a weight** (#50 `Stack`, #55 `Contexts` +
  `Normalize`, #56 twelve contexts, #53's residual stacks, #43's explicit stack): the outer
  iteration ranked by a cost on the *continuation*, not on the word. Plausibly one generic
  "iteration under contexts" theorem; it is also the closest thing here to a ranking of restarts.
- **Sibling tables**: GapScan (#16/#30), BDScan (#19/#38), CDScan (#33/M6/M7), DScan (#48/#49/#50)
  already share modules; #26/#65 do not and duplicate ~100 lines (`Decided.lean` is identical up to
  one line). #28 from #34 (`N28.lean`, 194) is a detour simulation between tables that differ at
  one transition, generic in shape (an invariant that makes the detour land where the other step
  does).
- **Translated-cycler nonhalting** proofs (`forever`, `glide_runs`, `a_runs`, `d_runs`,
  `safe_runs`, `perpetual_sound`) are hand-written in ~11 files; DScan/`Pass.forever` is already
  the generic statement (`run (n+1) (start w r) = start w (f r)` for all `r` ⟹ never halts) and
  could move to `Utmost/`.
- **Exempt-class decoding** (#2, #37, #23): per machine, decode the side-automaton classes back
  into the exemption patterns (50–95 lines). A generic `Mitm` lemma relating classes to the
  pattern the generator was given would remove it.
- **Result boilerplate** (`decider`, `decided_table`, `code_eq`, `decided`, ~20 lines) in every
  proof; minor.
- Machine rules on unary runs (#37's holes and rounds) fit `Utmost.Macro.checkRules`, which no
  file in this slice uses.

## Observed precursors of Calls in the slice

#31 and #36 are `Calls`' design done by hand (automaton, packed credit tables, one kernel check
per rule); DScan's `Growing.Returns` is a machine-free grammar realized on two machines in
opposite directions; #53's `Stream` is an independent one-bit-rule CPS form of scans-as-data with
multiple scans and a prefix evaluator. A unification would do well to take `Stream`'s multiple ops
and prefix evaluator into `Calls`.
