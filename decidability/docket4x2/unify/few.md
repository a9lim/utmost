# Unify reading: `Few/`, `Few2/`, `Few6/` (less F17), `Bouncers/`, `Halters/` (2026-12-31)

Slice of the unification question (how much of the hand-written `(4, 2)` proofs could sit on a
few general theorems, measured against `Utmost.Calls`). Marks: [body] = checked in a proof body,
[doc] = inferred from docstrings / theorem statements, [note] = from `decidability/targets/*.md`.

Machines in the slice:

| dir | machine | status | root |
|---|---|---|---|
| Few/F1 | `---0LB_1RC1LC_0RD0LD_1LA1RD` | proved | FewBatch |
| Few/F4 | `1LB---_1LC0LA_1LB0RD_0RB1RC` | proved | FewBatch |
| Few/F9 | `---1LB_1LC0RD_0LC1LA_0RB1RD` | proved | FewBatch |
| Few/F5, F11, F12 | #5, #11, #12 | reductions | FewBatch |
| Few2/F15 | `---0LB_0LC1LC_1RD0LA_1RC0RD` | proved | Few2Batch |
| Few2/F16 | `0LA0LB_1RB0RC_0RD---_1LA1RA` | proved | Few2Batch |
| Few2/F8, F13 | #8, #13 (open) | reductions | Few2Batch |
| Few2/F14 | #14 | `never` (in GlidersBatch) | GlidersBatch |
| Few6/F20 | `---1LB_0RC1RD_1RB0LC_1LA0LD` | proved | Few6Batch |
| Few6/F19 | #19 (open) | reduction | Few6Batch |
| Bouncers/B1..B6 | 6 machines | proved | (batch) |
| Halters/H1,H2,H3,H4,H6,H6s | 6 machines | proved | (batches) |

## Per machine

### #1 `Few/F1` (772 lines, 6 files) — proved

Layers [body for Scan/Tape/Small/Total skeletons, note §"#1 decided by left scans"]:
- machine + closed set + glider cutoff (Tape.lean top, ~40).
- scan relation: `Scan : Phase → Result → Result → Prop`, two *left* scans `a`, `e` with
  `Option Word` results (none = stop propagated) — 10 constructors (Scan.lean, ~40) plus a
  proof-producing evaluator `run` (~50).
- soundness `Scan.sound` + 3 frame-shift lemmas (Tape.lean, ~60): one `⟨k, rfl⟩` per rule.
- termination: lexicographic (mass = max 1 zeros, then leading ones), with an answer bound
  `Bound`/`limit` (tie adds ≤ 1 leading 1) composed through `limit_three`; the pure-run cutoff
  (e on 1ⁿ, n ≥ 12, stops, by a period-3 induction from 3 kernel base cases) and 13 small long
  calls by the evaluator (Small 115 + Total 167 = 282).
- outer restart at the right frontier: `Front w` (D on blank with 11w calls e(w), return
  restores with 11x), same lex measure, exceptions 1ʲ and 1ʲ01ⁿ (j ≤ 4) by evaluator and
  pure-run lemma (Frontier.lean, 182).
- left continuation: induction on unprocessed right cells, `Ready r` (Decided ~60) + dispatch
  over states (~45).

Fit:
- scan layer: **Calls, with the mirror** (left scans; `infer.py --mirror` exists, `Calls` itself
  is right-only, so the machine would be reflected by `Symmetry` or Calls gets a direction bit).
  Two scan kinds: `a(0w)=01w`, `a(ε)=01`, `a(1w)=1·e(w)` is non-recursive except through `e`,
  so it can be inlined into `e`'s `Prog` (a `read` after the previous call's continuation),
  leaving one frame (`e`: C, lam = 10 mirrored, rho = 1). If inlining fails at `link` (a's
  start config must be reachable symbolically from the return), it needs **several entry
  frames** (extension 1).
- termination: **extension** — the lex measure (zeros, leading ones) has an unbounded second
  component, and leading ones is a *prefix* property that a far-end automaton cannot weight.
  Whether some other additive far-end automaton ranks e is untested (infer.py's LP would
  answer it). Pure-run cutoff `e(1ⁿ)` stops for n ≥ 12 is a regular fact (count mod 3 capped):
  expressible as a `none` table entry with zero weights and `strict := false`.
- frontier restart: a restart iteration (tail call on the answer); needs the restart
  extension (a top-level `Prog` whose calls are ranked too) plus the lex measure. Bespoke
  otherwise.
- left continuation and dispatch: bespoke-but-formulaic (same shape as F17's `left`).

After port: scan-only ≈ 772 − 200 (Scan+sound+evaluator) + 40 (Prog/frame/link) ≈ 610;
with a lex-table extension and restart support ≈ 250.

### #4 `Few/F4.lean` (435 lines, 1 file) — proved

Layers [body]:
- machine, closed set, exempt `C:.*0101[0]`, 11-level rank, `machine_decided_of_exempt`
  (Exempt.lean does the work): data ~60.
- settling helpers (`rch_trans`, `settles_run`, `settles_halt`, `settles_same`) + three
  closed-set facts (`closed_B`, `closed_C`, `closed_cyc`): ~60. (Generic helpers re-derived,
  see cross-cutting.)
- count `cnt` of 1s on alternate cells + 4 rewrite lemmas: ~15.
- visit `V W` = C at right end with 1010W to its left; step lemmas `run_start`, `run_pass`,
  `step_D1/D0/B1/B0`, `end_D/end_B`: ~55 (all `rfl`).
- the visit: leftward walk over pairs (`walk`, `walk_I`, `turn`), zigzag back (`zig`, an
  induction on the converted pairs), outer induction `visits` on `cO W` (one fewer 1 on even
  cells per visit): ~85.
- exempt-class glue: `machineExempt_spec`, `left_of_class`, `blank_of_classR`,
  `exempt_settles` (exempt classes → explicit tape shapes): ~75.
- decider/code: ~25.

Fit:
- walk + zigzag: **Calls (mirrored)**, as a nested scan: passing a pair (`run_pass`) is a `call`
  on the rest with the converted pair as `ctx`; the zigzag crossing that pair back (`step_*`)
  is the continuation `next q`, phases = mode (D or B) × the cell under the head; the turn at
  `l=1, r=0` is a `ret`, `l=1,r=1` a `stop` (halt), running off the word an `escape` stop into
  `closed_B`/`closed_C`. Termination of the scan layer is plain length (the callee's word is
  two cells shorter). [inferred from the step lemmas; not linked]
- outer visit restart (`V W` → `V (0 :: L)`, `cO` falls by one): **additive**, but a count of
  1s at even positions *from the near end*. A far-end automaton knows suffix parity only; with
  the total-length parity in the input state a table might still express it [guess]. Either
  the restart extension, or keep `visits` by hand (~10 lines).
- exempt glue: **generic candidate** — "every configuration in the exempt classes has shape
  `P`" is a recurring 40–75-line proof (see cross-cutting); `Exempt`/`Mitm` could offer a
  decidable check from a pattern to its classes.

After port ≈ 435 − 55 (step lemmas) − 85 (walk/zig) + 35 (Prog/frame/link) ≈ 330; with a
generic exempt-shape lemma ≈ 270.

### #9 `Few/F9.lean` (682 lines, 1 file) — proved

Layers [body: docstring, `Inv`, `Next`, `next`, `settles_of_inv`]:
- data: machine, closed `C:[0].*`, exempt `B:.*0[0]`, 4-level rank (~95).
- settling helpers + `closed_C` (~45), re-derived (same as F4's).
- the counter right of cell 0: `JF` (odd cells blank), `run_D0/B1/D1`, `inc` (binary
  increment with carries), `exc_one` (~60).
- configurations left of the frontier `St`, binary value `val`, state weights `kap`,
  potential `phi = 4·val W − κ(q)·2^k`, lower bound (~80).
- `lead` (distance to first 1) and its append lemmas (~80).
- invariant `Inv` (5 fields, parities of `lead`) and seven per-transition lemmas
  `next_A1 … next_D1` checking invariant + potential fall (~210).
- `settles_of_inv` (fuel induction on the potential), `frontier` (~25).
- exempt glue `machineExempt_spec`, `left_of_class`, `blank_of_classR`, `exempt_settles` (~55).

Fit:
- the potential is a **StepPotential** (`Utmost/StepPotential.lean`: base-b number on the tape
  plus κ(q)·b^(−p), one bracket per transition). Here base 2, heaviest far left, κ = (3, 2, 4,
  −2). It does *not* apply as stated: (a) the excursion into the counter is a macro step,
  not a transition; (b) the brackets are only negative under `Inv`. An extension —
  "step potential on one side of a frontier, with excursions as macro transitions, checked
  on a regular invariant" — would carry the seven `next_*` lemmas, `settles_of_inv` and most
  of `val`/`kap`/`phi` (~330 lines). `Inv` itself is regular (parities of distances plus
  `JF`), so the invariant check could be a `Mitm`-style automaton check.
- the counter excursion (`inc`, `exc_one`): **Calls** — binary increment is a scan
  (`1` → write 0, call rest; `0` → write 1, return), ranked by length. Small (~45 lines).
- not a nested-scan proof; Calls carries at most the excursion.

After port: with the StepPotential extension ≈ 682 − 330 − 45 + 40 ≈ 350 (most of the rest
is data and glue); with shared helpers/exempt-glue ≈ 250. Without it, ~640.

### #5 `Few/F5/` (711 lines, 6 files) — open, conditional reduction

[doc + `Run`, `Series` bodies]
- `Scan.lean` 141: machine, closed set, `Series` (left scans from A, grouping consecutive A
  returns into a count; stop/b/c/d/again) and its soundness lemmas (`pair`, `turn`). The
  A-return series re-scans on `1x` when the caller's next cell is a 1.
- `Runs.lean` 111: the two-letter recursion `Run` on X = 1, Y = 101 with counted results
  (`pairs putY n`), the statement `Total`.
- `Region.lean` 149: lifting the letter recursion to arbitrary bit words (words that are not
  letter strings are covered by a fixed suffix, one bit at a time).
- `Frontier.lean` 120: `total_iff` (Total ↔ totality on the payloads of the first growth) —
  analysis of the open recursion.
- `Decided.lean` 102: left continuation over the right part bit by bit, reduction theorem.
- `YPump.lean` 88: a three-step pump giving returns with arbitrarily many leading Ys
  (`no_cutoff`) — a negative family.

Fit:
- `Series` + soundness: **Calls (mirrored)**. The count `n` of A returns and the `pairs n`
  prefix are an artifact of the letter grouping: a `Prog` on bits makes each A return a phase,
  and the re-scan on `1x` is the caller's continuation reading its own (fixed) `ctx` or, at
  top level, the left continuation. [inferred]
- `Runs` + `Region` (260): **become unnecessary for the reduction** — the open hypothesis would
  be `∀ w, ∃ o, Ev G G w o` on bits, and `settles_or_returns` + the left continuation gives the
  conditional theorem. The letter recursion stays useful as the *readable* form of the open
  question, and `Frontier`/`YPump` (208) are bespoke analyses of it. To keep them, a small
  bridge "letter recursion ⇔ Ev on the encoded words" would be needed (~40).
- left continuation: formulaic.

After port ≈ 711 − 141 − 260 + 40 (Prog) + 40 (bridge) ≈ 390, of which 208 is the bespoke
analysis of the open question.

### #11 `Few/F11/` (676 lines, 6 files) — open, conditional reduction

[doc]
- `Scan.lean` 51 + `Tape.lean` 97: G(w) from D on 11w (left scans), one nested call (111w
  after an inner B return); `perpetual` (B, C run right over blanks; D on 11 drifts left on a
  blank background), `Scan.sound`.
- `Digits.lean` 123: two-letter recursion S/U on X = 11, Y = 011 and its soundness into `Scan`.
- `Total.lean` 90: lifting from digits to arbitrary words (length bound until a scan extends
  the tape; longer returns are already in the letter language).
- `Tail.lean` 230: closure families (`Stable`, `wrap`, `xs`, `ys`) proving S total on
  `(X?X)*` followed by ε or `Y Xⁿ`; reduces `DigitTotal` to `TailTotal` — bespoke analysis.
- `Decided.lean` 85: left continuation, `code_decided_of_tail`.

Fit: same shape as #5. `Scan`+`Tape` (148) → **Calls (mirrored)** data + `link`. `Digits` +
`Total` (213) are the letter encoding and its lift, unnecessary if the open hypothesis is stated
on `Ev`; `Tail` (230) is bespoke analysis of the open recursion. The `perpetual` non-halting
checks are small `Mitm`-free closed sets (`escape` stops in Calls).

After port ≈ 676 − 148 − 213 + 40 + 40 ≈ 395, of which 230 is bespoke.

### #12 `Few/F12/` (918 lines, 8 files) — open, conditional reduction

[doc + statements]
- `Scan.lean` 131: commands T = 0, R = 10 (isolated ones), the scan from C with 1 on the right;
  `mass` (commands weighted), `Scan.cost` (returns weigh 2 or 3 less, even with three recursive
  calls), `total`; the restart iteration `Next` (B on 1111 at the blank end replenishes).
- `Tape.lean` 146 + `Sound.lean` 92: machine, perpetual checks, drift runs, `Scan.sound`,
  `Next.reaches`.
- `Check.lean` 109: a fuel evaluator `read` for the scan, `scan_iff`, `grow` computing `Next`.
- `Shape.lean` 187, `Floor.lean` 73, `Example.lean` 46: the open iteration `Next` (shape of
  growth results, `termination_iff`, the floor lemma, a twice-growing example) — bespoke.
- `Total.lean` 134: left continuation (`Ready`, `Data`, `wall_settles` from `Acc Next`).

Fit:
- scan + cost + total: **Calls full** (additive: commands weigh by kind, a 2–3-state automaton
  parses T/R; falls 2 or 3 per return are table entries). Mirrored. This is the cleanest fit in
  the Few directory after #17.
- `Tape`/`Sound`: **Calls `link`**; drift runs and perpetual checks stay (escape leaves).
- `Check`: a Prog evaluator would be generic (see cross-cutting: F1 `run`, F12 `read`/`grow`).
- the open part is the restart iteration `Next` (what the note on #21/#38 calls the outer
  argument). Bespoke.

After port ≈ 918 − 131 − 238 − 109 + 40 + 25 ≈ 505, of which 306 is bespoke analysis of
`Next`, 134 left continuation.

### #15 `Few2/F15*` (822 lines, 7 files) — proved

Layers [doc + statements; Scan.lean step lemmas read]:
- `F15.lean` 229: data (runsides closed set, exempt `C:[0]100.*`, 7-level rank) ~90; exempt glue
  (`blank_of_classL`, `dR_one`, `dR_far`, `dR_even`, `blank_head`, `shape_of_classR`,
  `exempt_settles`) ~110; `decided_of_frontier` ~20.
- `Scan.lean` 107: `Family`/`To`/`Stops` combinators, `pad`/`retry`/`zeros3` context
  transformers and 12 step lemmas `g_*`, `zeros_*`, `retry_*`, `pad_D` (one `⟨k, rfl⟩` each).
- `Rules.lean` 112: the scan's rules as `Turn w k x` / `End w` (returns with a *retry count* k;
  block b leaves 100, and a C return there rescans on `1x` with 00 more context).
- termination: `Trace` 73 + `Total` 132 + `Clean` 104 = 309. Length, paying two cells per
  retry; a return longer than its input at that price has its payload in the regular language
  "no 00 or 010" (`Clean`, `Strong`); the nested `ab` call is shorter or covered by a finite
  trace of successive count-0 returns (`Trace`, `Ready`).
- `Decided.lean` 65: left continuation over the right word, `frontier`.

Fit:
- step lemmas + rules: **Calls (mirrored), with two entry frames** — the retry loop (C return
  after block b → rescan on `1x` with `00` more context, unboundedly often) is not a finite
  `Prog` tree over one frame; as mutual recursion it is: a second scan `R(x)` = "G on 1x with
  100 to its right", whose C continuation calls `R` on the answer with ctx `00` and whose D
  continuation crosses `00` (`pad_D`, the "two ones per retry"). The count k disappears into
  the recursion depth. [inferred]
- termination: **extension-needed or an LP search** — a length cost plus a regular exception
  class with its own finite-trace argument. A far-end automaton with the `Clean` language in
  its states and length weights might express it (Clean is regular, the trace is finite), but
  the trace argument is a second, non-additive step. Bespoke as it stands.
- exempt glue: generic candidate (110 lines here, the largest instance).

After port ≈ 822 − 219 (Scan + Rules) + 50 ≈ 650 with the termination kept (it would also need
restating on `Ev`, roughly line-neutral); with a generic exempt-shape lemma ≈ 560.

### #16 `Few2/F16*` (589 lines, 5 files; + `GapScan/` 338 shared with #30) — proved

Layers [doc + statements]:
- `F16.lean` 193: data (evtc closed set, exempt `C:.*0[0]` and `B:[0].*`, 8-level rank) ~65;
  exempt glue (`dL_zero`, `dL_two`, `dR_zero`, `blank_of_classL/R`, `left_blank_head`,
  `machineExempt_spec`, `exempt_settles`) ~110.
- `GapScan/Scan.lean` 172 (shared): words as gap lists, `Family`, `T`/`U`/`supply` contexts,
  rule lemmas for the parametrised table (`D` on 1 varies between #16 and #30).
  `GapScan/Frontiers.lean` 166 (shared): the two frontiers from `Total` (left continuation).
- `F16/Scan.lean` 39: five rule lemmas on bits/gaps (`S_011`, `S_010`, `G_pair`, …).
- termination: `Bound` 191 + `Total` 130 = 321. Lexicographic: number of even gaps, then span;
  at equal count a scan adds at most two cells and leaves a protected end (`Safe`), and the
  next scan cannot grow. The nested (odd) call uses the even-gap bound on the first return.
- `Decided.lean` 36.

Fit:
- rule lemmas: **Calls** on bits, if gaps are read one zero at a time. `G_pair` has a context
  `supply (n+3)` that depends on the gap `n`; read per zero it is a `ctx` of one cell per call.
  [guess; not linked]
- termination: **extension (lexicographic)** — the even-gap count is a 2-state far-end
  automaton weight, but the second component (span) can grow at equal count, and `Safe` is a
  regular side condition. `K·count + length` with a large `K` fails if a count drop lets the
  span grow without bound; whether it does is not stated in the notes. LP search untested.
- GapScan is already a shared two-machine module; a Calls port would make it a `Prog` per
  table and delete most of `GapScan/Scan.lean`.
- exempt glue: generic candidate.

After port ≈ 589 − 39 − 110 (exempt glue, if generic) ≈ 440 with the termination kept;
GapScan/Scan shrinks from 172 to ≈ 60.

### #8 `Few2/F8/` (1,008 lines, 8 files) — open, two reductions

[doc + statements]
- right D scan: `Scan.lean` 129 (`Eval`, `Edge`, `total_iff ↔ WellFounded Edge`) + `Tape.lean` 98
  (walk on blanks, `Eval.sound`) → **Calls (right, unmirrored)**; `total_iff` is Calls' `total`
  question stated as well-foundedness.
- `Prefix.lean` 159: a seven-state quotient of the first four bits bounds every chain of C
  returns with 111 by two (`Eval.bound`, `passA/B/C`, `nestedB/C`). This is exactly a
  **Calls zero-weight check** (definite automaton on the first four cells, read from the far
  end, `strict := false`), like #17's parity. ~100 of the 159 lines go; `no_three`, `sharp`,
  `Link` (~60) stay.
- left C scan: `Left.lean` 135 (`G` with tags, `Falls`: the rightmost changed digit goes 1 → 0,
  returns keep length) → **Calls (mirrored)** for the rules; `Falls` is a binary-value descent,
  not a finite-state additive cost, but the scan itself terminates by length.
- `Wall.lean` 131: the wall restart `Jump` (B at a new blank runs the left scan; only tag d
  restarts), `finish_wall` from `Acc Jump`: the open restart iteration. Bespoke.
- `Tail.lean` 216: discarding the unused end (appending 0/01 never changes the tag; `Fresh`),
  `termination_iff` — bespoke analysis of the open part.
- `All.lean` 66, `Example.lean` 74 (nine restarts via a checked chain).

After port ≈ 1,008 − 227 (right scan) − 100 (Prefix automaton) − 90 (Left rules) + 80 ≈ 670,
of which ~420 is the bespoke wall analysis.

### #13 `Few2/F13/` (1,121 lines, 9 files) — open, reduction

[doc + statements]
- `Scan.lean` 176: left scans from B on a zero; returns B (leaves 010) or D (leaves 1010);
  `Scan.length` (loss 2 or 3), `Scan.sound`, `Scan.retry`. → **Calls (mirrored) full**:
  additive (length, loss by phase is a table entry).
- `Blocks.lean` 107: `pairs` (adjacent-ones count) never rises, and a scan that keeps it has
  its examined part in the block alphabet {0, 10} (`Pure`). The count bound is a **Calls
  additive check** (weight on a 1 followed by a 1: 2-state far-end automaton); `Scan.pure` is
  a regular-invariant statement (zero-weight check) [guess].
- `Requests` 125, `Rules` 115, `Normalize` 113, `Layers` 165, `Check` 88, `Example` 97: the exact
  stack characterisation of restart chains (`Layer n`, `chain_iff`, `missing_iff`,
  `Escapes`), a finite test for one return, a seven-restart family. The open restart
  iteration. Bespoke.
- `Decided.lean` 135: left continuation + `restart` at the blank right half.

After port ≈ 1,121 − 176 − 60 + 40 ≈ 925; almost all of the remainder is the bespoke
restart analysis (~700).

### #14 `Few2/F14/Glider.lean` (115 lines) — a never-halting translated cycle (GlidersBatch)

[body statements] `period : run 438 (start l) = start (0 :: 0 :: l)`, then induction for
`never`. **Other generic module**: a translated cycle is what `Margin.loopB` / `Fenced`'s
`never_of_shift` certify, and a `Mitm` closed set could hold it too; a shared
"`run k c = c` shifted ⇒ never halts" lemma would make this ~30 lines. Not a Calls matter.

### #20 `Few6/F20/` (472 lines, 5 files) — proved

[doc + statements; `Cost.lean` cost lemmas read]
- `Tape.lean` 113: machine, `perpetual`, pending contexts by mode, 6 step lemmas (`base_step`,
  `leaf_step`, `start_step`, `c_step`, `b_step`, `d_eq`).
- `Cost.lean` 99: X = 1, Y = 01; modes f/j/h (01 or 1 pending on the right); `cost` with
  `cost_X w = cost w + (3 or 2 by the parity of w's first run)`, `cost_Y` likewise — this
  **is a Calls far-end weighted automaton** (2 states: parity of the first run). `credit`
  by (mode, exit, parity in, parity out), `fee` by mode.
- `Rules.lean` 104: four frame kinds; `first_lt`, `base`, `leaf`, `b_bound`, `c_bound`,
  `retry_lt`, `retry_bound` — the table's per-rule checks (Calls `ranked`).
- `Total.lean` 81: call induction, and a *second* cost at the wall (bonus 3 for an even first
  run) for the returns on the blank right half (`end_d`, `end_call`).
- `Decided.lean` 75: right data cell by cell, dispatch.

Fit: **Calls full, one frame (mirrored)** [inferred from the rule table in `4x2-few6.md` §3,
not linked]. The modes j and h are not separate scans: `j(w)` is "run f(w) with 01 pending",
i.e. a `call` with `ctx = [0,1]` whose continuation is j's row; `h(w)` is `ctx = [1]` with h's
row. The D columns chain f(YXw) → j(Ev) → h(Ev′) → f(Lv) with the last a tail call, so the
tree is finite. The mode `fee` then disappears: Calls' `check` accounts the whole tree of
`f(YXw)` against its input's cost, so the fee becomes part of the credits the LP would find
(`infer.py rank` with F20's 2-state parity automaton plus a one-cell lookahead, since
`cost` reads two cells). So Tape+Cost+Rules+Total's call induction (~330) become data + three
checks. The wall (`D(x)` at the blank right end starts `f(Ex)`, second cost with +3 on even x)
is a restart ranked by an *additive* far-end cost with a per-colour offset: the restart
extension (extension 3) would carry it; by hand it is ~30 lines. This is the best fit in the
slice after #17 (same lane, same method).

After port ≈ 80 (machine, frames, Prog, automaton, tables) + 30 (wall) + 50 (left) + 25 ≈ 185.

### #19 `Few6/F19/` (970 lines, 8 files) — open, reduction

[doc + statements]
- `Tape.lean` 95 + `Rules.lean` 84: left moves with two ones waiting on the right; `sweep` over
  runs of ones (via `Utmost.Sweep`), one binary rule whose result is prefixed by `(01)^(n+1)`
  for an odd run `1^(2n+1)`. → **Calls (mirrored)**: read the run two cells at a time (call
  with ctx `00`, continuation `ret [0,1]`), so the unbounded prefix is recursion depth.
- `Run.lean` 103: the two-letter recursion (X = 1, Y = 01) and `pure` (its soundness via `enc`).
- `Tail.lean` 195: lifting the pure-prefix run to an arbitrary suffix (like #5's `Region`) —
  unnecessary if the open hypothesis is `Ev`-totality on bits.
- `Block` 136, `Plans` 163, `Growth` 114: a calculus of plans (J/V) passed across `Y⁺XYY`
  blocks, `starts_iff`, five cells of growth at arbitrary lengths — bespoke analysis.
- `Decided.lean` 80: left continuation.

After port ≈ 970 − 179 − 195 + 40 + 40 (bridge to the letter form) ≈ 675, of which ~516 is
bespoke.

### Bouncers B1–B6 (5,071 lines, one file each) — all proved

All six have the same architecture [doc for all six; body read for B4's Steps, Sweeps,
`bf_main` and exempt section; section line ranges for all]:

| | lines | data | steps | sweeps/moves | one bounce | measure over bounces | frontier induction | exempt glue |
|---|---|---|---|---|---|---|---|---|
| B1 `0LA1LB_1RC0LC_0LA0RD_1RB---` | 724 | 99 | 52 | 55 | 135 | 173 | 142 | 68 |
| B2 `0LA1LB_1RC0LA_0LA0RD_1RB---` | 868 | 130 | 82 | 48 (gaps) | 146 | 214 | 179 | 69 |
| B3 `---0LB_1RC1LD_1LA0RB_1RC0LC` | 810 | 107 | 52 | 69 | 129 | 183 + 27 | 180 | 63 |
| B4 `0LB---_1LC0RD_1RB0LD_1RB0RA` | 661 | 111 | 52 | 43 | 100 | 175 | 117 | 63 |
| B5 `0LB---_1LC0RD_1RB0LD_1RB1LA` | 818 | 116 | 52 | 134 | 129 | 235 | 89 | 63 |
| B6 `0LB---_1LC0RD_1LD0LD_1RB1LA` | 1190 | 107 | 52 | 139 | 191 | 525 | 113 | 63 |

- **data**: machine, learnt closed set, frontier exempt (`ABCD:[0].*` for B1/B2, `ABCD:.*[0]`
  for B3–B6), a rank of 7–35 levels, `machine_decided_of_exempt` — tool output, nothing to port.
- **steps**: `G q t` (settles), `hs` (one step back), `g_marked`, `g_same`, and eight
  `step_Xy` lemmas, one per transition (`cases l <;> rfl`). Identical in form in all six, and
  in H1–H6. Generic: one lemma computing `step M (.running q ⟨l, s, r⟩)` from `M.trans` would
  delete ~45 lines per file (~270 over the bouncers).
- **sweeps/moves**: per-cell settles lemmas in each state (`cl0`, `cl1`, `dl0`, `dl1`, `br10`,
  `br110`, …), each one `hs` of a step lemma.
- **one bounce**: the bounce as a function on gap/count lists (`sw`, `BR`, `f3`/`lsA`, `bn`/`lsw`,
  `bnc`, `bnc6`) and its soundness by list induction (`sweep`, `lsweep`, `back`).
- **measure**: how the bounce changes a measure, case by case on the function's clauses
  (`mu_sw`, `cnt_sw`, `br_gap`, `mu_one`, `psi`, `dec`, `s1`). B1: lex (zero gaps `cnt0`, then
  `mu`: twice the cells up to the first zero gap after leading 2-gaps, +3). B2: lex (zero gaps,
  `h₀ ≥ 3`, cells). B3: `2·cells + [tk]` plus closed-set marks. B4: `2·len1 w + first cell`
  after a riding prefix `(101)ⁿ`. B5: `6·cells + terms for the first two counts` after a riding
  prefix of units `(2, 1)`. B6: `12·active + 11·riding blocks + three local terms`.
- **frontier induction**: strong induction on the measure over bounces (`bf_main`, `bf_all`),
  plus class lemmas for the closed set's marks on the shapes (`classR_tow`, `inS_pre`, …).
- **exempt glue**: `blank_of_classR` (or L), `machineExempt_spec`, `exempt_reaches`, decider,
  `code_eq` — word for word the same in B3–B6.

Fit:
- one bounce + sweeps + steps: **Calls, several entry frames** (mirrored for B3–B6). A bounce is
  an out-and-back pass, so its crossings are LIFO and fit the call/return discipline: each parsed
  piece is a `call` on the rest with the piece's outgoing rewrite as `ctx`, and the sweep back
  over that piece is the continuation. Termination of the scan is length. The parsing loops run
  in different states (B over `1ʲ` in B1, D over `0ᵏ` in B4–B6), so one frame per looping state
  is needed (extension 1). **B2 is the exception**: its bounce is already a genuine recursion
  `BR` with one start (B on a 0), two return phases and two nested calls — Calls with one frame,
  unmirrored. [inferred from the lemma shapes; not linked]
- measure over bounces: this is a **restart** (bounce to next frontier visit), the layer Calls
  does not carry, and the largest one. But unlike #21/#38 these restarts *are* ranked by
  finite-state weights: cell weights that depend on a *near-end* state (riding prefix, first
  one or two counts, "up to the first zero gap") and in B4 also on a far-end state (`len1`,
  cells up to the last 1), with a lexicographic pair in B1/B2. That is the shape of a `Rank`
  level (two-sided weighted automaton, lexicographic tuple), checked per bounce instead of per
  step. **Extension 3 (per-pass rank)**: given the bounce as data (a piecewise rewrite /
  rational transducer, as the Calls `Prog` of the bounce would give it) and a two-sided
  weighted automaton tuple, check the fall by a closure over product states. H1 already does
  exactly this check by hand with `decide` (below), which is evidence the check is finite.
  [the two-sided/near-end reading is mine, from the measure definitions]
- frontier induction: would become the extension's soundness theorem.
- exempt glue: **generic** (extension 4, see cross-cutting).

After port: with only the shared step lemma and exempt glue ≈ −110 per file (5,071 → ~4,400).
With Calls multi-frame for the bounce ≈ a further −150 to −250 per file. With a per-pass rank,
each bouncer ≈ 150–250 lines (data + Prog + automaton tuple + checks + glue), so ~1,200 in all.

### Halters (4,706 lines) — all proved

**H3** `---1LB_1RC0LD_1LD0RB_0LA0LC` (153) [body]: rank with `C:[0]` exempt; every exempt
configuration halts in two steps (`halts_C`, `exempt_halts`). **Other generic module
(Exempt)**: already ~all tool output plus ~45 lines of exempt glue; with the generic glue
≈ 100. Nothing for Calls.

**H1** `---0LB_1LC1LB_1RD0RA_1LB0RC` (829) [doc + `valid`/`tok_check` body]:
- data ~58, steps 49, the C-macro (two-cell macro step, `cm`) 82, the sweep and return (turn
  `Turn J I`: sweep right reading tokens a = 01, b = 111, c = 0011 to a terminal, march back)
  91, marches and passes 70, **measure on clean passes 384**, startup + decider 94.
- measure: lex (`zr`: count of `00` pairs and odd 1-runs, then `|X|`), proved by running the
  count on the old tape token by token and on the new one chunk by chunk: a 15-state product
  set `valid` closed under tokens with the count never rising (`tok_check` by `decide`), then
  `good` by induction. This is a **hand instance of the per-pass rank** (extension 3): a
  token transducer `F(a) = 11`, `F(b) = 110`, `F(c) = 0110` plus terminal images, a weighted
  automaton, a product closure. The ~380 lines would become data + one check.
- sweep/return: the pass is out-and-back, so **Calls** (multi-frame: tokens parsed in several
  states) could carry the sweep/march lemmas (~160).
- junk phase (`turn_halts`: passes eat `J`) and startup (`halts_C`, induction on the right
  half): bespoke but short.
After port ≈ 829 − 45 (steps) − 160 (Calls) − 330 (per-pass rank) + 80 ≈ 370.

**H2** `---1LB_0LC0LB_1LA0RD_1RC1RD` (641) [doc]: `Docket/CounterC.lean` (outside the slice)
reduces to `FrontierHalts`. Macro rules R1/R3 (53), a doubled-digit binary counter right of a
wall (Q-states, 35 + 103 + 50), five Q-step cases (69), a binary potential `mu = 4^z · base`
with `base = 2·Σ 2^(−pos) − 2^(−head)` of the cells left of the wall (82 + 74). Fit: the
potential **is a StepPotential** (base 2, heaviest at the wall) *over macro steps* (Q-steps),
with the counter's leading zeros folded in by `4^z` — the same extension F9 needs
(extension 5: step potential on one side of a frontier, with macro excursions, on a regular
invariant). R1/R3 are `Macro` rules (runs `1^i`, `1^k`) — `Utmost.Macro` carries them
(~50 lines). Counter increment `inc` is a Calls scan. After port ≈ 641 − 50 − 45 − 150 (if the
StepPotential extension exists) ≈ 400; otherwise ≈ 550.

**H4** `0LB---_1LC1LB_1RD0RD_1LA1RC` (848) [doc + `psim`/`zsim` statements]:
- data 64, steps 53, rounds (the macro step `round`, `round_sound`) 72, rounds in coordinates
  (Z- and S-rounds on `u = 1^d 0 x v`, `Sform a b v`) 199, rounds on a known prefix (`psim`,
  `psim_sound`: simulation on a known prefix with an unread rest) 142, phases end (`zsim`,
  length induction with nine-round exceptions) 101, phase II (ladder for `a ≤ 7`, top check
  at `a = 8`, downward induction) 119, phase I and the whole machine 97.
- Fit: `psim` re-derives what **`Utmost.Macro`'s symbolic executor** (`microN` on `SCfg` with a
  free tail) already gives; `round` is a Macro rule with runs. The round is a restart with a
  *non-monotone* outer argument (Z-rounds shrink `u`, S-rounds ladder up in `a` to a top at 8,
  then downward induction) — bespoke; not a rank. After port ≈ 848 − 45 − 120 (psim → Macro)
  − 50 (round via Macro) ≈ 630.

**H6** `---1LB_1LA0LC_1LA0RD_1RC1RD` (910) [doc]:
- data 106, steps 41, lists 25, passes 65, block words on the tape (`KW`, coded counters) 139,
  turns and walls (`TauRel`) 73, **good words 324**, every D-visit 44, exempt glue 92.
- a turn is a recursive call (`TauRel`: one turn of `c` replaces spent runs by runs `2k + 2`,
  worked off nearest first, each a turn of the block word inside it) → **Calls-shaped**
  (calls on parts of the answer, a fold = a chain of calls each consuming a prefix), but the
  words are coded as block-length lists, so a `Prog` on bits needs the mirrored frame at the
  D-visit and frames for the run-working job (extension 1).
- measure: `mu` = twice Σ ⌊(2k+2)/3⌋ over blocks (finite-state additive: 2/3 per cell plus a
  mod-3 correction), or `2·zp − 1` counting only through the *nearest* wall (a near-end
  property), with an invariant `Inv` on the far block's residue mod 3. Calls' far-end
  automaton handles the first, not the "nearest wall" cut; a near-end/two-sided automaton
  would [guess]. So: Calls with extension 1 and a two-sided cost (extension 2 below).
After port ≈ 910 − 41 − 90 (glue) − 200 (passes/turns via Calls) − 250 (if ranked) ≈ 330;
scan-only ≈ 600.

**H6s** `---1LB_1LB0LC_1LA0RD_1RC1RD` (1,325, the largest file in the slice) [doc]:
- the recursion on unit words (`J`, `Ev`) 57, an evaluator 77, folds 19, **inert prefixes 230**,
  classes 44, words computed outright 145, runs and folds 109, machine + rank 62, steps 55,
  passes 153, states on the tape 39, the simulation `sim` (recursion against the machine) 133,
  every D-visit 70, exempt glue + decider 86.
- termination: "no measure falls at every call"; the recursion is finite-state up to an inert
  prefix `(0 | 11)*` that rides along every derivation (`transp`), with 12 core classes, the
  family `2 0ᵏ`, and 8 result classes computed by the evaluator. That is a **typing**: the
  shape of `Utmost.Typed` (types of words, each entering state fixes how the visit ends and the
  type of the word it leaves; `Grounded` by nest/level, lemma 2 by induction on length then
  nest). Whether H6s's class table passes `Typed.consB`/`groundB` directly is untested; the
  riding prefix and the infinite family `2 0ᵏ` are what would need checking [guess].
- `sim` (133) + passes (153) + steps (55): the link layer — **Calls `link`** for the job
  recursion, if `J`'s jobs become frames (extension 1).
- Calls' `check` with `strict := false` and zero weights can state "the result of a class's
  callee is in a result class" (a regular invariant on returns), but the termination here is
  not a rank, so `total` does not apply; what is needed is "finite-state call graph on
  classes + structural induction" — **extension 6: Calls with a class table instead of a
  rank** (a `check` variant whose `total` comes from well-founded recursion on the word
  inside a class, i.e. what `Typed`'s `Grounded` does).
After port: with Calls multi-frame for `sim` ≈ −250; with a Typed/class-table `total` the
inert-prefix and class layers (~420) would shrink to data, ≈ 450 in all.

## Summary table

Lines exclude F17. "as is" = Calls as it stands (plus running it on `M.reflect` for left
scans) and the two shared lemmas of cross-cutting items A and B; "ext" = with the extensions
named. All estimates ±30%.

| # | dir | now | fit | as is | ext |
|---|---|---|---|---|---|
| 1 | Few/F1 | 772 | Calls scan (mirror, inline `a`); lex measure + frontier restart need ext | 610 | 250 |
| 4 | Few/F4 | 435 | Calls scan (walk/zigzag); visit restart by hand; exempt glue | 330 | 270 |
| 9 | Few/F9 | 682 | StepPotential over macro steps + regular invariant (ext 5); Calls only for `inc` | 640 | 250 |
| 5 | Few/F5 (open) | 711 | Calls scan; letter lift vanishes; 208 bespoke | 390 | 390 |
| 11 | Few/F11 (open) | 676 | Calls scan; lift vanishes; 230 bespoke | 395 | 395 |
| 12 | Few/F12 (open) | 918 | Calls full on the scan (length; needs a `none` leaf); restart `Next` bespoke | 505 | 505 |
| 15 | Few2/F15 | 822 | retry needs ext 1; termination = length + regular exception + trace (bespoke/LP) | 710 | 560 |
| 16 | Few2/F16 | 589 (+338 GapScan) | Calls on bits for rules; lex (even gaps, span) needs ext 2 | 480 | 300 |
| 8 | Few2/F8 (open) | 1,008 | two Calls scans + a zero-weight check (Prefix); wall bespoke | 670 | 670 |
| 13 | Few2/F13 (open) | 1,121 | Calls full (length, pairs count); restart stack calculus bespoke | 925 | 925 |
| 14 | Few2/F14 | 115 | translated cycle: generic cycler lemma, not Calls | 30 | 30 |
| 20 | Few6/F20 | 472 | **Calls full, one frame**; wall = additive restart (ext 3) | 215 | 185 |
| 19 | Few6/F19 (open) | 970 | Calls scan; lift vanishes; 516 bespoke | 675 | 675 |
| B1–B6 | Bouncers | 5,071 | bounce: Calls (ext 1; B2 one frame); measure over bounces: per-pass rank (ext 3, two-sided, lex) | 4,250 | 1,200 |
| H1 | Halters | 829 | passes: Calls (ext 1); measure: per-pass rank, already a hand `decide` instance | 780 | 370 |
| H2 | Halters | 641 | Macro rules; StepPotential over macro steps (ext 5) | 550 | 400 |
| H3 | Halters | 153 | Exempt only | 100 | 100 |
| H4 | Halters | 848 | `psim` re-derives Macro's symbolic executor; outer argument bespoke | 630 | 630 |
| H6 | Halters | 910 | turns as calls (ext 1), near-end "nearest wall" cost (ext 2) | 800 | 330 |
| H6s | Halters | 1,325 | `sim` as Calls link (ext 1); termination = class table mod inert prefix (ext 6 / Typed) | 1,240 | 450 |
| | **total** | **19,068** | | **≈ 14,900** | **≈ 9,000** |

## Extensions, by how many proofs in this slice each unlocks

1. **Several entry frames** (mutually recursive scans, a `call` naming its callee's frame, one
   table per frame or a shared one). Needed where a loop runs in a state other than the start:
   B1, B3, B4, B5, B6 (parse loops), H1 (token parse), H6/H6s (run-working jobs), F15 (the
   retry loop), possibly F1 (if `a` cannot be inlined). **~10 proofs.** F20 does *not* need it
   (its modes are call sites with a `ctx`).
2. **Measures a far-end automaton cannot state**: near-end or two-sided cell weights (riding
   prefix, first counts, "up to the nearest wall", leading ones) and lexicographic pairs.
   F1, F16, B1–B6 (restart measures), H1, H6. `Rank.Level` is already a two-sided weighted
   automaton with lexicographic tuples, so the form exists; what is missing is checking it
   against a `Prog` rather than a step. **~10 proofs**, mostly together with 3.
3. **Restart / per-pass ranking**: the outer iteration (bounce → next frontier visit, wall
   restart, visit → next visit) as data (the pass as a `Prog` or a piecewise rewrite) and a
   rank that falls per pass, checked by closure over product states. Carries B1–B6's measure
   and frontier layers (the largest layers, 170–525 lines each), H1's 384-line measure (which
   *is* such a check, done by hand with `decide` on a 15-state product set), F20's wall, F4's
   visits, F1's frontier. **~11 proofs, ~3,000 lines.** This does *not* contradict the
   calls note: these closed machines' restarts have finite-state ranks; #21/#38's do not.
4. **Generic exempt-frontier glue** (`blank_of_classR/L`, `machineExempt_spec`,
   `exempt_reaches`: "exempt class = head on blank with a blank half-tape (times a fixed
   word)"). Word for word the same in B3–B6 (checked by diff, only the class counts differ),
   mirrored in B1/B2, with variants in F4, F9, F15 (110 lines), F16 (110), H3, H6, H6s.
   28 files in the M4N2 tree define `blank_of_classR` or `blank_of_classL`. **13 proofs here,
   ~60–110 lines each.** Calls-independent and cheap: do it first.
5. **StepPotential over macro steps on a regular invariant**: F9 (base-2 potential left of
   cell 0, counter excursions as macro steps, parity invariant `Inv`) and H2 (base-2 potential
   left of a wall, Q-steps, `4^z` factor). 2 proofs, ~300 lines each.
6. **A class table in place of a rank** for Calls' `total`: finite-state call graph on word
   classes modulo an inert prefix, then structural induction (what `Typed`'s `Grounded`
   does). H6s. 1 proof, but the largest file.
7. **A `none` leaf** (continuation that cannot occur / input outside the language), already
   anticipated in the calls note: F12 (isolated-ones words), F13 (block alphabet), F8.
8. **A proof-producing `Prog` evaluator** (`eval fuel G w : Option {o // Ev G G w o}`): F1's
   `run`, F12's `read`/`grow`, F13's `check`, F8's `checkChain`, H6s's `ev` (50–150 lines each),
   and it makes the kernel examples of the open holes one-liners. 5 proofs.

## Cross-cutting patterns

- **A. Step lemmas and settle helpers re-derived in every file**: `G`/`Settles`, `hs` (one step
  back), `g_marked`, `g_same`/`settles_same`, `settles_run`, eight `step_Xy` lemmas by
  `cases l <;> rfl`. 21 files in the M4N2 tree define `hs`; `Utmost/Sweep.lean` already has
  `step_atR_right`/`left`. One lemma computing `step M (.running q ⟨l, s, r⟩)` from
  `M.trans`, plus `Rank.reaches` helpers, removes ~45 lines per file (~500 in this slice).
- **B. The left continuation** (`Right r`/`Ready l`: induction on the unprocessed cells,
  each handled by one scan): F1, F5, F8, F11, F12, F13, F15, F19, F20 (and F17's `left`). It is
  a scan in the *other* direction whose calls are the right scans; "scans in both directions"
  would make it data. Short each time (40–100 lines), so lower priority than 3 and 4.
  `Utmost.Local.reaches_of_blank_right` is the same induction for sets that do not look right
  of the head; it is used only by `Docket/Zigzag1`.
- **C. Open holes carry a letter encoding and a lift** (F5 `Runs`+`Region` 260, F11 `Digits`+
  `Total` 213, F19 `Run`+`Tail` 298, F12's command stacks): the recursion is stated on two
  letters and then lifted to arbitrary bit words. With the scan as a `Prog` on bits the
  conditional theorem needs neither ("`∀ w, ∃ o, Ev G G w o` → decided"); the letter form
  survives only as the readable statement of the open question, via a small bridge. ~770
  lines across four reductions.
- **D. Bouncers and halters are passes, not nested scans.** Their inner layer (one bounce,
  one pass, one round, one turn) is out-and-back and so LIFO, which Calls can express; their
  outer layer is a restart with a finite-state measure, which is extension 3. H1 shows the
  check is finite and mechanical. H4 is the exception: its outer argument (Z-rounds, a ladder
  up to `a = 8`, then downward induction) is not a rank.
- **E. `Macro` is under-used**: H4's `psim` (142 lines) is simulation on a known prefix with an
  unread rest, which `Macro.microN` on `SCfg` with a free tail does; H2's R1/R3 are Macro rules
  with runs. Neither file imports `Utmost.Macro` (checked).
- **F. Translated cycles** (F14 `period` then induction; F1's glider and F4's cycler sit in
  the closed set instead): a generic "`run k c = c` shifted ⇒ never halts" lemma, or the
  `Margin.loopB` certificate, covers them.

## Verification marks

[body] read: F1 `Tape.lean` in full, skeletons of all F1 files; F4 `zig`/`turn`/`walk`/`visits`
and section layout; F9 `Inv`, `Next`, `next`, `settles_of_inv`; F5 `Run`, `Series`; F12 `mass`,
`Scan`; F20 `cost`; B4 Steps, Sweeps, `bf_main` and exempt section; B4 vs B5 exempt sections
diffed; H1 `valid`/`tok_check`; H3 outline. Everything else is from module docstrings,
theorem statements, section line ranges and the `4x2-few*.md` / `4x2-few6.md` §3 notes. No
`Prog` was written or linked; every "Calls fits" is a reading of the rule lemmas' shapes.
