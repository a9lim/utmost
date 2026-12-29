# The family `1LA0LB_?LC0RD_?LA---_0RB1RD` (A/AT, hE group)

Lane notes, 2026-12-29. (`4x2-nested.md` is an earlier lane's notes on the T-side counters M1 and M2,
a different family.) Three holes:

- `1LA0LB_1LC0RD_1LA---_0RB1RD` (A, code 3,757,654,125), "the A member";
- `1LA0LB_0LC0RD_1LA---_0RB1RD` (AT, code 3,746,295,269), "AT1";
- `1LA0LB_1LC0RD_0LA---_0RB1RD` (AT, code 3,757,614,821), "AT2".

Each ranks with the right frontier `ABCD:.*[0]` exempt (`4x2-aside-exempt.tsv`), over the closed set
`A:[0].*`. Scripts in `decidability/docket4x2/nested2/` (`tm.py` simulator, `macro.py` the run rule).
First look in `4x2-bincounter.md` §6.

## 1. The A member: one D visit as a rule on runs [hand, ran]

A: 0 → 1LA, 1 → 0LB. B: 0 → 1LC, 1 → 0RD. C: 0 → 1LA, 1 halts. D: 0 → 0RB, 1 → 1RD.

From `D` on the right blank of a word `w` (blanks beyond): `D 0RB`, `B 1LC`, `C 1LA` write `1 1` and
put `A` on the last cell of `w`. Then:

- **The walk left (A).** On 0, `A` writes 1 and goes on. On a 1 at `c`: it writes 0 and `B` reads
  `c-1`. If that is 1, `B` writes 0 and turns right (**turn**: `1 1 → 0 0`). If it is 0, `B` writes 1
  and `C` reads `c-2`: a 1 halts (`1 0 1`), a 0 becomes 1 and `A` goes on at `c-3`
  (`0 0 1 → 1 1 0`). Running off the left end is the closed set (a `0 0 1` token on blanks included).
  So `A` parses the word right to left into tokens `a = 0` and `b = 001` until a `1 1`.
- **The sweep right (D).** `D` skips 1s; on a 0 it steps to `B`, which on a 1 writes 0 and goes on in
  `D` (`0 1 → 0 0`); on `0 0` it would turn, but what the walk left behind has no `0 0`, so the sweep
  reaches the right blank: the next visit is in `D` (with a `B` visit one step after each `D` visit).
- **Together:** `w = v 1 1 y` (`y` the tokens) becomes `v 0 0 0 g(y) 1` with `g(a) = 1`,
  `g(b) = 1 0 0`.

On runs: write the word as `(gap, run)` pairs. Let `i` be the rightmost run of length ≥ 2. Every gap
right of it must be ≥ 2 (a gap of 1 is `1 0 1`, a halt); with no run ≥ 2 the walk leaves the tape
(closed) unless some gap is 1 (halt). Then `r_i → r_i − 2`, and the gaps `s_i, …, s_{n−1}` right of it
become **runs** `s_i − 1, …, s_{n−1} − 1, 1`, with gaps `3, 2, …, 2`. If `r_i = 2` the run vanishes
and the gap before it absorbs the 3. So gaps turn into runs: the "transposition".

`macro.py`: the rule against the machine on 20,000 random run lists (19,056 next visits, 409 halts,
535 closed): no mismatch [ran].

The neutral pattern is `(2, 1)` (`0 0 1`): `(001)^k` passes through a visit unchanged but for one more
`001` at the end, which is the "unary log" of §6 of the bincounter notes. From `C` on `1^n` the
number of `D` visits is `(4^⌊n/2⌋ − 1)/3` (n ≤ 14) [ran]: each 2 cells of a run quadruple the count.

## 2. The rule as a shift of slot values [hand, ran]

Write the word as slots alternating run, gap, run, …, run, storing a run `r` as `r` and a gap `g` as
`g − 1` (so the neutral `0 0 1` is a gap slot 1 then a run slot 1). Then one `D` visit is:

- `p` = the rightmost run slot with value ≥ 2 (every gap slot right of it must be ≥ 1, else halt;
  no such `p`: closed, unless a gap slot is 0);
- `e_p −= 2`, a **2 is inserted** right after `p`, and a **1 is appended** at the end. Every other
  value is kept; the slots right of `p` just move one place, so the old gap values sit in run slots
  and the old runs (all 1) in gap slots.
- If `e_p` reaches 0 the run vanishes and the slots `p − 1, p, p + 1` merge into one gap slot
  `e_{p−1} + 3` (at the left end the blank absorbs it).

`enc.py` checks this against `macro.py` on 20,000 random run lists: no mismatch [ran].

So a value ≥ 2 in a run slot is **active**, in a gap slot **dormant**, and 1s are inert in either.
A step decrements the rightmost active value, makes every dormant value right of it active, and
leaves a dormant 2 next to it. From a lone run `m` (standard form) the count is `2^⌊m/2⌋ − 1`.

**An almost exact potential** [hand]. With `h(e) = ⌊e/2⌋` and `R_j = Σ_{l > j} h(e_l)` (all slots
right of `j`), `Φ = Σ_{active j} (2^{h(e_j)} − 1) · 2^{R_j}` drops by exactly 1 at every step that is
not a merge, and at a merge into an even gap (`d + 3` with `d` even). A merge into an odd gap `d`
raises `h` by one more (`h(d + 3) = h(d) + 2`), which doubles the weight of every active slot to the
left: that is the only place Φ fails.

`pot.py` [ran]: on 400 random starts × 400 steps, Φ fell by exactly 1 at every normal step (61,565),
every merge into an even gap (30,597) and every merge at the left end (146); it rose at 808 of the 853
merges into an odd gap (the other 45 had no active slot to their left).

## 3. Why the A member is hard: merges accumulate [ran, open]

Every even active value ends by vanishing into the gap on its left (`+3`); odd ones end at 1. A gap
can absorb a cascade: from `[12, 3, 1]` (encoded) the gap after the 8 goes `2 → 5 → 8 → 11` in four
visits, and the 11 later turns into a run of 11 (5 rounds). `fast.py` (compressed simulator, checked
against `enc.py`) gives, for `[x, d, 1]`:

- `d ≡ 1, 2 (mod 4)`: `V = 2^⌊d/2⌋ (2^{x/2} − 1)`, doubling per round of `x`, as Φ predicts;
- `d ≡ 0, 3 (mod 4)`: about ×4 per round (`d = 4`: `4 (4^{x/2} − 1)/3`; `d = 3`: 2, 8, 40, 136, 648,
  2184, 10376, 34952, 166024, ×16 per two rounds).

So the count is still single-exponential, but no potential of the form
`Σ_active (B^{h(e_j)} − 1) · B^{Σ_{l>j} w(e_l)}` with local weights can fall at every step [hand]:
the toggle needs `w_run ≤ w_gap`, a round needs `h(e) ≥ h(e − 2) + w_gap(2)` with `h ≤ w_run`, and a
merge needs `w_gap(d + 3) ≤ w_gap(d) + w_run(2)`; together these force `w_gap(d + 3m)` to grow both like
`3m/2 · c` and like `m · c`. The extra growth is real (the ×4 rows), carried by odd merges, which come in
chains through neutral slots.

Also seen [ran]: over random starts with up to 9 slots and values ≤ 9, the number of live values (≠ 1)
reaches 18 from 4 and the largest value 19 from 8, so neither stays at its initial size.

**Narrower exemptions (from main, the narrow-exemption survey).** The ranks go through with only
`B:.*0010[0]` exempt (A member, 7 levels), `B:.*000[0]` (AT1, 7 levels), `B:.*0[0]` (AT2, 4 levels).
For the A member that is the `B` visit after a `D` visit whose word ends `0 0 1` (last run 1, gap
≥ 2): the visits where the walk passes at least one `b` token. It shrinks the entry phase, not the
termination argument.

## 4. Probes after §3 [ran]

- **Exact counts in C** (`nested2/encv.c`, the shift rule with neutral blocks compressed; 400 random
  words agree with `fast.py`). `V([x, d, 1])` for `x = 2..12`: `d ≡ 1, 2 (mod 4)` double per round
  of `x`; `d ≡ 0 (mod 4)` give `4^k`-type rows (`d = 4`: 4, 20, 84, 340, 1364, 5460); `d ≡ 3`
  satisfy `s_{k+2} = 16 s_k + 8` (`d = 3`: 2, 8, 40, 136, 648, 2184, …). Each row is a linear
  recurrence in `x`, and the rows scale by 4 per 4 in `d`. Longer words: `[8] + [2, 1]^k` gives
  30, 646, 5414, 103974, 230950, 476710, 10569254, 88688166 for `k = 1..8`.
- **What a round of the leading run sees.** Each time the leftmost run `x` steps, the dormant
  context right of it is a head followed by log entries `5` between neutral blocks whose lengths
  roughly double or quadruple (`d = 4`: `[8 ·3 5 ·19 5 ·83 5 ·339 …]`, `·k` = k neutral slots;
  `d = 3`: alternately `[11 ·7 5 ·31 …]` and `[2 ·1 2 ·1 5 ·7 5 ·39 …]`). An activated `5` costs 3
  steps and leaves `1, 5` (it moves one slot right); an `8` head regenerates as `8`. So a round
  grows the context by one log entry, and the head decides whether the next round costs ×2 or ×4.
- **Bigger rank shapes, no exemption** [ran, dead at this size]: `utmost rank SPEC --shapes
  2:2,3:2,4:2,3:3,5:2,4:3,6:2` with 2·10⁸ conflicts and an 8-minute limit, on each member. The
  greedy level search stops at 2–3 levels (dimensions ≤ 3) with 28–29 class transitions left
  unremoved, for all three.
- **AT1 on a fixed left end** (`nested2/at1probe.py`). D visits come as `D, B, C` triples. From
  `1^16 00`, 30 D visits, then closed. The word read left to right (1 > 0) drops at every D visit;
  the first changed cell alternates between the right end (`1^k → 1^{k-2} 0^3` when the word ends
  in `1^k`, `k ≥ 2`) and a point that walks left into the original block two cells every six
  visits. Behind it the tape is a tail of `1 0^5` blocks. (A lex drop alone proves nothing: the
  word grows by a cell per visit, and the A member drops lexicographically too.)

- **Hankel ranks** (`nested2/hankel.py`, `hankel_at.py`) [ran]. For the A member, the halting
  indicator of a word has Hankel rank 4 at every size tried (prefixes and suffixes up to 7 cells):
  which words halt is a small regular set. The count of D visits (to halt or closed) has rank 8,
  12, 19, 26 for words up to 8, 10, 12, 14 cells, still growing, so it is not a small weighted
  automaton; the same for AT1 (5, 8, 12, 18) and AT2 (5, 8, 13, 21). No exact rational potential.
- **Counts from `1^n 00`** [ran]: AT1 3, 3, 7, 7, 13, 13, 15, 15, 19, … (+12 per 6 cells, so about
  2n); AT2 2, 2, 3, 3, 6, 6, 12, 12, 18, 18, 36, 36, 72, 72, 108, …: ratios 2, 2, 3/2 repeating,
  about `6^{n/6}`. AT2 from `1^n 00` keeps a log `(1 0^4)*` on the right and moves its head part
  through `X 1^r → X 1^{r-2} 0^3 1 → X 1^{r-2} 0^7 1 → X 1^{r-2} 0^3 1^4` (+ a log block), with
  `X 1^r 0^10 1 → X 1^{r-2} 0^3 1^7`: a counter whose digits cycle through three phases.
- **A record argument for the A member** [hand]. In tape order the rule only changes cells from
  the first `1` of the chosen `1 1` on, and changes that cell from 1 to 0. So the turn position can
  reach a new minimum at most `|w|/2 + 1` times, and between two such records the run is the run of
  the suffix after the `0 0 0` alone (until its walk leaves its left end, which in the full word is
  when the walk enters `0 0 0` and goes on into `v`). That suffix is `g(y) 1`: a word whose gaps
  are all exactly two cells. So every word terminates if every such *gap-2 word* does. The
  sub-words a gap-2 word's records hand down are gap-2 again but not smaller in any simple sense:
  `[2, 2, 2]` (runs) hands down `[1]`, `[4, 1]`, `[10, 1, 1, 1]`, and `[4, 4]` hands down
  `[2, 2, 5, 1, …]`, with more runs of 2 or more than it had (`nested2/word.py`, the rule on
  binary words, checked against `enc.py` on 3,000 words).

## 5. The A member in Lean, up to the rule [lean]

`lean/Decidability/M4N2/Counters/Nested.lean` (Lake target `NestedBatch`, about 1.3 s; axioms
`[propext, Quot.sound]`). The certificate is `utmost rank '1LA0LB_1LC0RD_1LA---_0RB1RD' --sweep
--exempt 'ABCD:.*[0]' --lean machine` (closed set `4 × 2` side states, rank of 4 levels).
Proved, for every half-tape:

- `walk`, `turn`, `sweep`, `visit`: from `A` with `k + 1` ones to its right on
  `rev(flat zs) ++ 1 1 v`, the machine reaches the `D` visit with half-tape `swp k true zs (0 :: v)`;
  `swp_eq` gives it as `rev(0 0 g(zs) 1^k) ++ 0 :: v`.
- `ends`: every half-tape under the walk ends at a `1 1`, at a `1 0 1` (halts, `halt_w`), or off
  the far end after `[]`, `[1]` or `[1, 0]` (the closed set, `closed0..2`).
- `frontier`: each of the four states on the right frontier gets to the walk with one or two ones
  behind it, to a halt, or to the closed set.
- `decided_of_terminates (hT : ∀ w, Acc Next w)`: the hole (code 3,757,654,125) is decided, where
  `Next w' w` is `w = v ++ 1 1 ++ flat zs ∧ w' = v ++ 0 0 0 ++ g zs ++ [1]` on tape-order words.

Open: `hT`. Nothing else in the module depends on it. Not in a proved TSV, since the hole is not
decided until `hT` is.

## 6. A termination proof of the shift rule (neon), being formalized

A consult with Gemini (neon, 2026-12-29, about 20 minutes; the prompt was §2–§4 and `enc.py`)
returned a complete proof that the shift rule terminates from every run-length list. Its text is
`nested2/consult-neon-shift.md`. Its shape:

1. **Suffix isolation.** In `e = P ++ [g] ++ S` with `S` starting at a run, `S` evolves as it
   would alone until it stops; each of its left vanishes adds 3 to `g`. (This is §4's record
   argument in run-length form. On words it is trivial: `Next` acts on a suffix, so it commutes
   with prepending a prefix.)
2. **Big step on gap-2 lists.** `state(D)` (runs `D`, every gap two cells) never halts; let
   `F(D) = (M, D')` be its left-vanish count and the gaps of its closed end (trailing 1s
   trimmed). Then `F(a :: D) = G(a, 1 + 3m, D')` for `(m, D') = F(D)`, with
   `G(1, g, D) = (0, g :: D)`, `G(2, g, D) = (1 + m, D')` for `(m, D') = F(g :: D)`, and
   `G(r, g, D) = G(r - 2, 2 + 3m, D')` for `r ≥ 3`. Termination of every list follows from
   termination of `F`, by induction on length.
3. **The `{1, 5}` tail.** Trailing entries in `{1, 5}` stay in `{1, 5}` with `m = 0`, so `F` can
   be taken on lists with those trimmed (`Fbar`).
4. **The measure.** `s(Q) = 3|Q| - 2, 3|Q| - 1, 3|Q|` as the first entry of `Q` outside `{1, 5}`
   is `2 mod 4`, `0 mod 4`, odd, and `ν(Q) = (s(Q), Q[0])` lexicographically. Every call made in
   evaluating `Fbar(Q)` is on a smaller `ν`, proved together with bounds on the output
   (odd head: `m = 0`, `s(Q') ≤ s(Q) - 2`; even head: `m ≥ 1`, `s(Q') ≤ 3|Q| - 4`, and
   `≤ 3|Q| - 7` when `m ≥ 3` or the head is `2 mod 4` and `m ≥ 2`), through an invariant that
   alternates between even and odd iterations of `G`.

Checked here [ran]: `nested2/bigstep.py` (my own `F`, `G`) agrees with `enc.py` run directly on all
259 lists of length ≤ 3 with entries ≤ 6 (18 skipped at a 3,000-step cap) and on 238 random lists
of length 4–7; `nested2/fbar.py` asserts `ν(call) < ν(Q)` at every call and the output bounds,
with 0 failures on all 3,510 lists of length ≤ 4 with entries ≤ 8 and on 1,221,776 random lists of
length ≤ 9 with entries up to 21 (269,570,613 calls). The structural `step` of
`lean/Decidability/M4N2/Counters/NestedShift.lean` agrees with `enc.estep` on 400 random lists
(`#eval`). The hand proof is formalized there (`terminates : ∀ e, Valid e → Acc Succ e`, below).

## 7. The A member decided [lean]

`Decidability.M4N2.Counters.Nested.decided : MachineDecidedBy (TM.ofCode 4 2 3757654125) decider`,
axioms `[propext, Quot.sound]`, Lake target `NestedBatch` (row in
`decidability/data/4x2-nested-proved.tsv`). From scratch `NestedShift.lean` takes 24 s wall
(55 CPU-s, 2.7 GB peak RSS, nearly all `omega`) and `Nested.lean` 0.7 s (0.55 GB).

- **`NestedShift.lean`** (a subagent's formalization of §6; its notes are
  `nested2/lean-shift-notes.md`). `F`, `G` and `Fbar` are relations on actual runs (`Star`, `Ev`,
  `EvB`), not partial functions; the gap-two list carries a trailing gap and run of one, so no
  trimming of trailing 1s is needed, and the `{1, 5}` quotient is built into `EvB` ("every positive
  list that trims to `Q` closes, with `m` left vanishes, to one that trims to `Q'`"). The measure is
  `sg = s + 2` in `Nat`, induction nested on `(sg, head)`. Nothing in the hand proof was wrong; it
  uses determinism of `Fbar` silently (proved as `evb_det`), and `k = 1` needs no separate base
  case. `omega` pulls in `Classical.choice` on implications and conjunctions; a local `omega_d`
  rewrites those with `Decidable.*` lemmas first. `omega` with fifteen or so implication
  hypotheses blows up (reported as `timeout at isDefEq`); explicit case lemmas fixed that.
- **The bridge in `Nested.lean`.** `word e` spells a run-length list. `snoc_word`: every word ending
  in `1` is blanks then `word e` with `e` valid (every successor under `Next` ends in `1`). `fwd`:
  `step e = next e' lv` gives `Next ((if lv then 0 0 0) ++ word e') (word e)`; `next_prefix`
  carries it under any prefix. `turn_unique` (the walk's reading of a half-tape stops in one
  place) gives `next_det` and, with `halt_word` and `closed_word`, that halting and closed lists'
  words have no successor. `acc_word` then follows by induction on `terminates`, and `next_wf`.
- **Run-length side automata** (`runsides.py` from main, nothing exempt) [ran, dead at these
  pairs]: six `(L, R)` pairs on each of the three members, 60 s each (`0=2.1,1=2.2 / 0=1.1,1=2.2`,
  `0=3.1,1=3.2 / 0=2.1,1=3.2`, `0=2.1,1=4.4 / 0=2.1,1=2.1`, `0=4.2,1=2.2 / 0=1.1,1=3.2`,
  `0=3.2,1=3.2 / 0=3.2,1=3.2`, `0=5.1,1=1.2 / 0=2.1,1=1.2`): no rank, with 55–116 class transitions
  left for AT1 and AT2 and 18–41 for the A member.

**AT1 and AT2 stay open.** Their rules are not the A member's (§4: AT2's walk writes `0 1` at the
frontier turn, AT1's zigzags), so `NestedShift` doesn't apply as is; the counts from `1^n` (§4)
grow like `2n` for AT1 and `6^{n/6}` for AT2. A run-length form and a consult like §6's would be
the next step for each.

## 8. AT1 and AT2: consults in flight

`nested2/dvmap.py` runs one D-to-D frontier cycle for any member (`dv`), with the walks inside it.
Every word of up to 12 cells terminates under AT1 and AT2 (8,191 words each; the same split,
3,735 closed and 4,456 halting; at most 18 frontier visits for AT1 and 97 for AT2) [ran]. A
frontier cycle of AT1 or AT2 can hold several walks (the sweep restarts the walk at a `0 0`), so
the A member's D-to-D rule has no direct analogue; from `1^9 0 0`, AT2's cycles hold 1–5 walks and
AT1's 1–9. Two Gemini consults (same shape as §6: find a macro rule, then a termination proof)
were started on 2026-12-29 with prompts in the session scratchpad.

## 9. AT2 does not settle: a translated cycler (neon) [ran]

The AT2 consult (`nested2/consult-neon-at2.md`) found that `hE` is false for AT2.
`CORE = 1^6 0^7 1 0^3 1 0^2 1^3` (23 cells). From D on the blank right of `u ++ CORE`, for any `u`,
AT2 reaches `u ++ 0^3 1^17 ++ CORE` with D on the blank to its right after 976 steps (10 frontier
visits), never reading left of `CORE`. Checked here by direct simulation, for four prefixes and for
five consecutive cycles from `CORE`. The shortest words that reach it are 14 cells from D
(`11111100000011`, `11111100110001`) and 13 from A [read]; my exhaustive check (§8) stopped at 12.

neon's other results [read; the checks marked ran were repeated here]:
- **Walk to walk.** The macro rule goes walk to walk, with a D turnaround (`0 0 → 0 1`) at the
  frontier or mid-tape.
- **`T = 00100` is neutral.** `dv(w ++ T) = dv(w) ++ T` [ran, 1,500 random words].
- **`G = 00 1^7 00` divides by six.** `dv^6(w ++ G) = dv(w) ++ G ++ T^2` [ran, 1,500 words]. The
  general lemma is `dv(w ++ 0 0 1 0^m) = dv(w) ++ 0 0 1^{m-1} 0 0`, and it explains the `6^{n/6}`
  counts from `1^n 0 0`.
- **Orbits that are not translated cyclers.** `CORE ++ G^d` diverges while growing in `d + 1`
  zones (CORE ++ G: 180 visits without settling [ran]).
- **A proposed closed set.** neon proposes `D:.*CORE(T|G)*[0]` as a non-halting regular set to add
  to the closed set. Its conjecture [open]: under the frontier map with trailing `T`/`G` stripped,
  every word reaches halt, closed, or `.*CORE`. It tested every word of up to 20 cells and 200k
  random words.

So AT2 needs a new certificate: a closed set that includes the cycler family (and the `G`
orbits, which no translated-cycler rule covers), then a rank or a proof over it.

**Toward a closed set for AT2** [ran]:

- **The families meet neon's regular set once per period, not at every frontier visit.** From
  `CORE` and from `CORE ++ T`, the word matches `.*CORE(T|G)*` at visits 10, 20, 30, …; from
  `CORE ++ G`, at 60, 120, 180; from `CORE ++ G ++ G`, at 360, 720. So a closed set has to carry
  every configuration of each period. That includes the walked and swept forms of each `T` block
  and the six phases of each `G` block (a mixed-radix clock over the `G`s).
- **Evtc plus the cycler's literal orbit.** That is
  `triage/addtc.py 1LA0LB_1LC0RD_0LA---_0RB1RD OUT 'D:11111100000001000100111[0]'` (on main), giving
  977 patterns with only a blank tail. Over it, `utmost rank --sweep --closed @OUT --exempt
  'ABCD:.*[0]'` left 231,854 class transitions at a 150 s limit: the literal orbit makes the side
  automata large.
- **The learner.** `utmost closed SPEC --start 'D:11111100000001000100111[0]'` finds a closed set
  over 5 × 5 side states (200 classes, 77 marked) containing that start. Its `--start` rejects
  the 28-cell `CORE ++ T` and longer starts, so I haven't checked whether the learnt set also
  covers the `T` and `G` tails.

**AT2 is back in an `hE` group, over a bigger closed set** [ran]:

- **The learner on long starts.** `utmost closed --start` now takes starts of up to 64 cells
  (`Start` has its own `MAX_START_SPAN`, apart from the survey's `MAX_SPAN = 24`). From
  `D:CORE[0]`, `D:CORE 00100[0]` and `D:CORE 00111111100[0]` it learns the same closed set: window
  local closure, 5 × 5 side states, tables `[0,1,2,3,0,4,2,3,4,4]` /
  `[0,1,2,3,0,1,2,3,4,4]`, mask `0x7bc0a281ce03c0a7bc0e7bc0a281ce7bc0a7bdce`.
- **A new rank option.** `utmost rank --closed-start CONFIG` unions that learnt set into the
  `--closed` patterns.
- **The exempt rank.** `utmost rank 1LA0LB_1LC0RD_0LA---_0RB1RD --sweep --closed 'A:[0].*'
  --closed-start 'D:11111100000001000100111[0]' --exempt 'ABCD:.*[0]'` finds one: 4 levels,
  dimensions `[1,2,2,3]`, 0.01 s, sides 6 × 5. Its audit passes to span 16
  (`--max-span 16 --max-steps 200000`). All 131,072 exempt starts halt (93,477, slowest 17,180
  steps) or enter the set (37,595, longest 7,043 steps).
- **Without the exemption** there is no rank: 6 class transitions are left with `--sweep` (420 s
  limit, the search ended early), and 43 without `--sweep`.
- **What's open.** `hE'`: every right-frontier configuration halts or enters
  `A:[0].* ∪ closure(D:CORE[0])`. That should be easier than neon's conjecture, since the learnt
  set over-approximates the cycler family (it holds the `T` and `G` tails). A Lean certificate
  would come from the same command with `--lean`.

**AT1** [ran]:

- **Every word terminates to 21 cells.** All words of up to 21 cells halt or close (2^21 with a
  leading 1; at most 38 frontier visits), and there is no cycler in sight.
- **Its exempt rank's audit passes to span 18.** That is the aside TSV's rank, evtc's closed set
  with `ABCD:.*[0]` exempt (`--max-span 18 --max-steps 400000`). All 524,288 exempt starts halt
  (397,105, slowest 764 steps) or enter the set (127,183, longest 1,058 steps). The times are
  small and grow slowly, unlike AT2's.

## 10. AT1: a termination proof (neon), to formalize

The AT1 consult (`nested2/consult-neon-at1.md`, about 70 minutes) returned a complete proof that
every frontier configuration of AT1 halts or closes [read]. It is simpler than the A member's.

- **Turnaround to turnaround.** Each D turnaround writes `1 0` and puts A to its left, at the
  frontier and mid-sweep alike. The configuration is `(L, R)`: a word `L` and a stack `R` of
  run-length segments to the right of the marker.
- **A bisimulation.** Four pair types show that trailing `[3]` segments and four trailing word
  rewrites preserve the outcome: `001000 → ε`, `00111 → ε`, `11000 → 0`, `1111 → 0`. I checked
  the rewrites against the machine: the same outcome on 4,000 random words [ran].
- **The inner loop** (`R ≠ []`) conserves a size and decreases a fixed-length binary value.
- **The outer loop** on reduced words has a potential `Φ(L) = |L| + φ₀(L) + b(L)`, with
  `b` read off a regular set `Σ* 1001 (0011 | 000001)*`. `Φ` never increases, and the
  zero-padded word falls lexicographically at every step, so a value below `2^Φ` falls.
- **What neon ran.** It checked each claim exhaustively to 16–17 cells and on 200k random
  trajectories. Its §5 sketches a Lean formalization that needs only `Nat` descent, with no
  nested recursion.

Not yet checked here beyond the rewrites; the Lean is the real check. With AT1's existing
exempt rank (evtc's closed set, `ABCD:.*[0]`), this proof is `hE` for AT1.

## 11. AT1 decided [lean]

`Decidability.M4N2.Counters.NestedAT1.decided : MachineDecidedBy (TM.ofCode 4 2 3746295269) decider`
has axioms `[propext, Quot.sound]` and is in `NestedBatch` (about 1.4 s, 670 MB). It was
formalized by a subagent; its notes are `nested2/lean-at1-notes.md`. It doesn't use neon's stack
encoding. It uses a nested recursion on frontier words in tape order:
`F(v 1 1 0^k) = v 0 0 0 1^k`, `F(y 0 0 1 0^k) = F(F(y)) 0 0 1^k`; a `1 0 1` halts, and `0^k`,
`1 0^k`, `0 1 0^k` close. neon's potential stays bounded along a chain of reduced words and a
padded value falls, so the chain ends. No step of neon's proof failed. The certificate is the
`ABCD:.*[0]` exempt rank over evtc's set. AT2 (§9) is the family's open hole.

## AT2 lane (2026-12-29)

**`hE'` over the learnt set is false** [ran]. The learnt closure of `D:CORE[0]` is small and easy
to read: its left automaton (tables above, read in tape order toward the head) tracks the last
two cells and has a sink for "a `1 0 1` occurred"; the marked classes are all non-sink. So the
set is "no `1 0 1` left of the head", with local conditions at the head; every frontier word
without a `1 0 1` is in it. That holds `CORE`, `CORE ++ T` and `CORE ++ G`, but not `u ++ CORE` once
`u` has a `1 0 1`, and the cycler never reads `u`. So `D:101 ++ CORE[0]`,
`D:101 ++ 11111100000011[0]` (17 cells) and the like never halt and never enter
`A:[0].* ∪ closure(D:CORE[0])`. The rank's own audit finds it at span 17
(`--max-span 17 --max-steps 200000`): `A:1011111110001100[0] is exempted and neither halts nor
enters the closed set`. The audit to span 16 passed only because the shortest such start is 17
cells. A closed set for AT2 has to hold `.* CORE (T|G)*` with every prefix, as neon's regular set
does.

**The floor reduction** [hand; ran on 1,351 random words, 0 mismatches]. The head crosses a cell
holding 1 leftward only by `A1 → 0LB`, and then `B0 → 1LC` and `C1` halts if the next cell is 1.
So the head never passes the right `1` of a `1 0 1` going left without halting. For `w = u 101 x`
with that `1 0 1` the rightmost one (so `x` has none), the run of `w` is the run of `x` alone
(blanks to its left) until `x`'s head first reaches cell `-1` (its *edge*), in the same steps and
state. Edge in `A`: `w` halts. Edge in `B` (from `A1 → 0LB` on `x[0]`): `B` reads the floor's
right `1`, writes 0 and goes right in `D`, and the next floor is strictly further left. Edge
never reached: `w` never halts. Since 101-free words never halt (the learnt set, Lean-checked),
everything lives in the 101-free world, where "closed" means "reaches the edge". neon's
conjecture there is (**): every configuration with no `1 0 1` left of the head reaches its edge or
enters `.* CORE (T|G)*`.

Exhaustive over 101-free words with a leading 1 to 18 cells (`fm.py`, `strip.py` in
`docket4x2/at2/`) [ran]: every word reaches its edge or passes 3,000 visits; the latter are 2, 5,
53, 167, 486 words at lengths 14–18, all ending in `CORE` once `T`/`G` are stripped. With `T`/`G`
stripped the most visits to the edge are 0, 0, 1, 1, 4, 4, 7, 7, 15, 15, 18, 18, 26, 28, 29, 34,
37, 44 for lengths 1–18 (about linear), and the stripped word grows by up to 62 cells on the way.
A follow-up consult with neon on (**) is in flight (`nested2/consult-neon-at2b.md` when it lands).

**The cycler family, closed at the frontier** [ran]. Let `CF_0 = CORE, …, CF_9` be the words of
the cycler's ten frontier visits (so `dv(u CF_9) = u 0^3 1^17 CF_0`), and
`g_0 = 00 1^7 00, g_1 = 00 1^5 0, g_2 = 00 1^3 0^5, g_3 = 00 1 0^3 1^4 00, g_4 = 00 1 0^3 1^2 0,
g_5 = 00 1 0^8` the local phases of `G` (`dv(w g_k) = w g_{k+1} T^e` for `k < 5`,
`dv(w g_5) = dv(w) g_0`, `dv(w T) = dv(w) T`). Then
`PF = D:Σ* CF_j (T | g_0 | … | g_5)*[0]` is mapped into itself by `dv`: 3,000 random words with
any prefix `u` (101s included), any `j` and up to five blocks, 0 failures (`at2/pf.py`). Read as
frontier visits, that is all the non-halting family needs: a decider can stop on "halted, in the
rank's closed set, or a frontier visit in `PF`" (`Utmost/Local.lean`'s `machineDecidedBy_of_stop`
takes any predicate with a proof that nothing in it halts), and `PF` never halting follows from
the ten cycler transitions (concrete runs that never read `u`) and the three tail lemmas. So the
cycler family needs no Mitm; the rank over `A:[0].* ∪ closure(D:CORE[0])` stays as it is. What
`hE` then needs: every frontier configuration halts, enters that closed set, or reaches a
frontier visit in `PF`. By the floor reduction that is (**) with `PF` as the exit.

**Local rules on frontier words** [hand, ran]. With `F = dv` on 101-free words (tape order):
`F(y 1^r 0^k) = y 1^{r-2} 000 1^{k-1} 00` (`r ≥ 2, k ≥ 1`) and `F(y 1^r) = y 1^{r-4} 0^5 1`
(`r ≥ 4`); delegating, `F(y 001 0^k) = F(y) 00 1^{k-1} 00` (`k ≥ 1`, neon's lemma, `k = 1`
included) and `F(y0 00111) = F(y0) 00001`; nested, `F(y0 001) = F(F(y0)) 1` and
`F(y00 11) = F(y00)` with its last two cells replaced by `1001`, when `y` doesn't reach its edge
(`at2/t13.py`, `t15.py`, a few hundred random `y`). The walk turns at the nearest run of length
`≥ 2`, so a 101-free word reaches its edge exactly when a walk starts with only single 1s to its
left. And `dv` lowers the word lexicographically (left-aligned, `1 > 0`) at every visit that
doesn't reach the edge: the leftmost cell it changes is the left `1` of its leftmost turn, which
becomes 0 (41,427 stripped steps, every word to 16 cells, all strict). With bounded length that
would end every chain; the cycler family is exactly where the length grows.

**The frontier map is two short recursions** [hand; ran, every word to 14 cells and 5,000 random
words to 80 cells, 101s included, 0 mismatches: `at2/fg.py` against `fm.py`]. The sweep has no
special frontier event: `D` on `0 0` writes `0 1` and puts `A` to its left whether the `0 0` is
written or blank, so a frontier visit is just the walk entering the word from the right with
`0 1` beyond it. Follow the walk entering a word `V` from the right (A on its last cell) until the
head first steps past `V`'s right end; it does so in `D` or in `B`, and nothing to the right is
read before then. That *arrival* is a function of `V` alone (`at2/spec.py`, `Arr`), and a `B`
arrival onto a `0` sends `A` back into `V` one cell further left with one more `1` behind it. Writing
`G(W)` for the content at the (always `D`) arrival of `W 0`, everything collapses to
(tape order; `E` = the head reaches cell -1, `H` = halt, both absorbing):

    F(W 0)   = G(W) 00        G(W 0)   = G(W) 1
    F(W 11)  = G(W) 001       G(W 11)  = W 000
    F(Y 001) = F(F(Y)) 1      G(Y 001) = F(Y) 00
    F(Y 101) = G(Y 101) = H   F, G of ε, 1, 01 = E

`|F(w)| = |w| + 2`, `|G(w)| = |w| + 1`, so the nested call `F(F(Y))` is on a word shorter than
`Y 001` and both are total by length. All the earlier local rules are instances. Every recursive
call is on a prefix starting at cell 0, so the left context is always blank and no floor reduction
is needed: words with `1 0 1` are covered directly (`H` comes out of the recursion). Each case is a
fixed handful of machine steps with the right half-tape untouched, which makes the Lean bridge a
dozen short lemmas, each `rch_run k` with abstract tails. The tails also close by the rules:
`F(v T) = F(v) T`, `F(v g_5) = F(v) g_0`, `F(v g_k) = v g_{k+1} T^e` for `k < 5`. What remains is
(**) restated: every `F`-orbit reaches `E`, `H` or `Σ* CF_j (T|g_0..g_5)*`.

**Lean: AT2 reduced to one statement about the word map** [lean]. `lean/Decidability/M4N2/Counters/NestedAT2.lean`
(in `NestedBatch`; the module builds in 1.4 s, `NestedBatch` in 2 s at 0.6 GB):
`decided_of_stops : (∀ w, Stops w) → MachineDecidedBy (TM.ofCode 4 2 3757614821) (decider hS)`,
axioms `[propext, Quot.sound]`, `code_eq` by `decide +kernel`. The pieces:
- the rank certificate emitted by `utmost rank … --closed 'A:[0].*' --closed-start 'D:CORE[0]'
  --exempt 'ABCD:.*[0]'`, unchanged;
- `fg`, the two recursions above with fuel, on nearest-first `List Bool`, and `bridge`, which runs
  every rule on the machine with the half-tape right of the word abstract (fourteen cases, each a
  composition of the step lemmas `walk_a`, `walk_b`, `turn`, `sw0`, `sw1`, `back`);
- the stopping set `N` = the rank's closed set, or `D` on a blank with blanks to its right whose
  left half-tape is in the cycler family (`pf`, a fuelled parse of `Σ* cf_j (T|g_0..g_5)*`);
  `pf_step` (the ten cycler steps by `rfl` with the prefix abstract, the five local `g` steps by
  `rfl`, `T` and `g_5` through `fg`) and `pf_nonhalt` show nothing in it halts;
- `frontier` takes each of `A`, `B`, `C`, `D` on a blank with blanks to its right to the start of
  a frontier orbit, and `reaches_all` combines it with the rank (`Rank.reaches_of_exempt` with
  `stopAt N`); `machineDecidedBy_of_stop` gives the decider.

The hypothesis is `Stops w` for every `w`: iterating `fg _ true` from `w` reaches `.stop` or a
word with `pf`. Nothing about the machine is left in it. `fg` is total with fuel `|w| + 1`
(`fg_total`, from `fg_len`: `F` adds two cells and `G` one, so the inner call of `F(F(Y))` is on
a shorter word than `Y 0 0 1`).

**`Stops` checked exhaustively** [ran, `docket4x2/at2/stops.c`, a direct simulation that tests
`pf` at every frontier visit]: every word of 1–22 cells (all `2^L`, `1 0 1`s and leading zeros
included) stops; at 22 cells 3,430,135 halt, 681,553 reach the edge and 82,616 reach the family,
the slowest taking 8,723 visits (`1111011000011000110010`; 5,444 at 21 cells; the visit counts grow fast because a
`g` tail is a mod-6 counter that steps its prefix once every six visits, and tails nest). Every
1-ending word of 17–24 cells stops within 35 visits, as neon found for the 101-free ones. (A
first version of this program left the previous word's cells on the tape and reported thousands
of false caps at 21 cells; the fixed one clears what each run wrote.)

**The 0-ending half of `Stops` (neon, third consult)** [neon: hand + ran; re-run here].
`docket4x2/nested2/consult-neon-at2c.md` has the argument, `docket4x2/at2/neon/prove_o2.py` its
checks (0.6 s, all pass when run against `at2/fg.py`). The shape:
- Write a 0-ending word as `U 0^t`, `U` ending in `1`. `F(U 0^t) = G(U) 1^(t-1) 0 0`, and
  `X 0 0 1^r 0 0` collapses, after a few visits and modulo the tails `T`, `g_0`, to a word fixed by
  `r mod 6` (`X 0^4`, `X`, `F(X)`, `X 0^3`, `F(X) 0^4`, `X 0^7`, `F(X) 0^7`, `X 0^10`). One step of
  this "bigstep" changes `|U|` by at most `-1`, except two cases (`U = V 0 0 1`, `V` 1-ending,
  `t ≡ 4` or `0 mod 6`), which gain one.
- Every `F` and `G` step lowers the word in left-aligned lexicographic order, the first changed
  cell lying inside the input [ran here: every word to 14 cells, 0 exceptions]. So with `|U|`
  bounded the orbit is finite.
- The bound: an excursion through the `+1` cases returns to its starting height within at most
  four levels (hand case analysis on the two endings `11`, `0001` of `Im F` and four small
  suffix certificates, `C1`–`C4`, 166 nodes, sound by an abstract `F`/`G` on suffixes). So
  `|U| ≤ |U_0| + 4` throughout, and every 0-ending orbit stops or leaves a 1-ending stem.
- Two image lemmas carry the case analysis: `F(w)` never ends in `1 0 1^k` or `1 0 0 0 1^k`.

I re-ran the script and the lexicographic check; I did not re-derive the excursion subcases. If
it holds, `Stops` reduces to its 1-ending half (O1): every 1-ending word reaches `E`, `H` or
`Σ* CORE` under `F`. (The stem's tails compose: `fg_tB` and `fg_g5` in the Lean module are the
needed facts, `F(v T) = F(v) T` and `F(v g_5) = F(v) g_0` with `E`/`H` passing through.)

**O1 is open, and the suffix methods stall on it** [ran; neon]. Every 1-ending word to 24 cells
stops within 35 visits (above), and neon's 30,000 random words to 120 cells within 37; the
16-cell suffixes of `F^t(w)` collapse from 15,257 at `t = 0` to 4 at `t = 33`. neon proves a set
of universal funnels: every word ending in `1^6`, `0^7 1`, `0^8 1`, `0 0 1^4`, `0^6 1 0 0 1`,
`0^6 1 0 0 1 1 1`, `1 0 0 0 1 0 0 1 1 1` or `(0 0 1 1 0 0 1)^2` reaches `Σ* CORE` within 30 visits,
whatever is to its left (`o1_funnels.py`), and `G^3(X)` ends in `000`, `0011` or `111` for
every `X`. What blocks a finite proof: `F(Y 0 0 1) = F(F(Y)) 1` reads arbitrarily far left in the
first one or two visits (on `1^60 (00001)^m` the reach is `Θ(m)` at both), so an abstraction by
the last cells loses what it needs, and splitting on further cells leaves 112 open suffixes at
17 cells, growing about `1.25^L`. Here, an abstract interpretation keeping only the last two
cells of the unknown prefix found spurious cycles through one-cell windows, for the same
reason. On random 80-cell 101-free words the orbit sometimes reads back to the original word's
first cell and still ends in the family, so the long reach is real, not an artifact.

What might work: lemmas about the images of compositions (`G^3` is one), so that the first two
visits' outputs are known to end in a funnel however far they read. The lexicographic decrease
gives a structural handle too: on an infinite orbit every prefix eventually freezes, so the
walk's reach moves right without bound; if the depth from the right end were also bounded, the
window of last cells would be a finite-state system whose cycles can be enumerated.

**Two probes on O1** [ran]:
- *How soon the funnels catch an orbit.* With neon's ten universal funnels (`1^6`, `0^7 1`,
  `0^8 1`, `0 0 1^4`, `0^6 1 0 0 1`, `0^6 1 0 0 1 1 1`, `1 0 0 0 1 0 0 1 1 1`, `(0 0 1 1 0 0 1)^2`,
  `1 1 1 0 0 0 1 0 0 1 1 1`, `0 0 1 1 0 0 0 1 0 0 1 1 1`), every 1-ending word to 18 cells and 3,000
  random ones of 25–150 cells either dies or ends in a funnel within 7 visits (most within 2).
  So O1 would follow from "`F^{≤7}(w)` dies or ends in a funnel", a statement about at most seven
  calls; it is the deep reads of those calls that resist.
- *A visit is not a bounded-crossing transducer* [dead]. If every frontier visit crossed each cell
  boundary a bounded number of times, `F` would be a regular function and O1 a finite automaton
  check. On pumped words it does (`(001)^m`: 8 crossings, `(00001)^m`: 4, and `F(X B^m)` inserts a
  fixed block per extra `B` in 773 of 774 cases tried), and on random words the peak stays at
  22–28 for 20–320 cells. But hill-climbing finds 98 crossings at 60 cells and 76 at 120, in a
  triangular profile (a zigzag of growing amplitude), so there is no uniform bound.

**O1 reduced to one loop (neon, fourth consult)** [neon: hand + ran; identities re-checked here].
`docket4x2/nested2/consult-neon-at2d.md`, `docket4x2/at2/neon/reduce_o1.py` (0.5 s, passes) and
neon's running notes `docket4x2/at2/neon/o1_notes.md`. With `s5 = 0^5 1 0 0 1 1 1`:
- New tools: `H(w) = G(G(w) 1)` minus its last two cells, with `H(A 0) = G(A) 0`,
  `H(A 11) = G(A) 00`, `H(A 001) = F^2(A)`; `H(w)` ends in `1` iff `w` ends in `1001`.
  `G^2(X) ∈ Σ*(00|11)`, `G^4(X) ∈ Σ*(000|111)`. The spine: while `u_i = Y_i 001`, put
  `u_{i+1} = F(Y_i)`; then `F(w) = F(u_d) 1^d`.
- Many more universal funnels by `abs_F` with no splitting (`1^5`, `0^4 1 0 0 1 1`, …), and a chain
  of links (`F^2(X 0011 0011) = H(X) s5`, `F(X 00111) = F(X) 00001`, and a five-line case split
  on the first visit's `0 0 1^r` ending) by which **all of O1 follows from (★): every `W s5`
  reaches `E`, `H` or `Σ* CORE`**.
- (★) in turn reduces, through `F^3(V 0^6 100111 001001) = F^2(G^2(F(H^3(V)))) 11 s5` and the
  `G^3`/`G^4` images, to three narrow cases of `W` ending in `111`, each requiring `V`, `H(V)`,
  `H^2(V)` all to end in `1001`. What is left is that this five-visit loop through `111 s5`
  can't repeat forever. Witnesses re-enter it once (a 66-cell word) and twice (a 49-cell word,
  the 37-visit maximum); simulated annealing to 500 cells (8M evaluations) never exceeds 37 visits.

Re-checked here with my own code on 9,691 words (every word to 12 cells, 1,500 random to 60): the
`H` rules and its `1001` criterion, the `G^2`/`G^4` images, the links above, the `F^3` identity and
the spine, with `E`/`H` agreement, 0 mismatches. Also re-checked by exhaustion to 16 cells: `F(w)`
never ends in `1 0 1^k` or `1 0 0 0 1^k`, and `G(w)` never ends in `1 0` (the image lemmas of the
0-ending proof; their inductions read right to me). Random words past the visit cap (four, of
37–76 cells, all 0-ending) were followed in the stem view (`s ↦ strip(F(s))`): their stems reach
`E` or `H` in 65–118 steps, the long visit counts being the tails' slowdown.

**AT2 proved on paper (neon, fifth consult): every frontier orbit stops** [neon: hand + ran;
reviewed and re-checked here; not yet in Lean]. `docket4x2/nested2/consult-neon-at2e.md`,
`docket4x2/at2/neon/prove_o1.py` (1.8 s against `at2/fg.py`, passes) and `o1_notes.md`. O1 needs
no loop argument after all: the loop's output has a specific shape that closes outright.
- *Stage 0.* The image lemmas (`G(w) ∈ Σ*(000|100|001|11)`, `F` of a 0-ending word ends in `00`,
  Lemmas 1–2, `G^2`, `G^3` images, length bounds) make the suffix abstraction `abs_F`/`abs_G`
  sound for every word; six identities with an arbitrary prefix `X` (e.g.
  `F^3(V 0^6 100111 001001) = F^2(G^2(F(H^3(V)))) 11 s5`, `F(X 00111) = F(X) 00001`).
- *Stage 1.* Eight funnels close by `abs_F` from `Σ* CORE` with no splitting; `0^7 1` and
  `0 0 1^4` via the `G^3` image.
- *Stage 2 (Theorem A).* For every `X`, `F^2(G^2(F(X))) 11 s5` closes within 37 visits: split `X`
  by its ending into `0`, `11`, `101`, `0001`, `01001`, `11001` (a partition), push each through
  `abs` of `F`, `G`, `G`, `F`, `F` (16 to 94 abstract suffixes per case), close each.
- *Stages 3–5.* Hence `0^6 100111 001001` closes (the identity above), then `s5` closes by
  `abs_F` directly, then `0011 0011`, `0000 100111 001001`, `0^4 100111`, `0011`, `00111` (by
  the identities), and every 1-ending word reaches `0011`, `00111`, `001111` or `1^5` within
  three visits (the five-line Link 6). Every 1-ending word reaches `E`, `H` or `Σ* CORE` within
  68 visits.

What I checked: read `abs_F`/`abs_G` and the closure loop line by line against the recursion (the
base sets follow from the image lemmas; the `1 0 1^k`/`1 0 0 0 1^k` filter is sound by Lemmas
1–2; truncating a nested result and pruning to minimal suffixes only coarsen); the closure
order is acyclic (Theorem A uses Stage 1 only, `s5` comes after the loop shape); Link 6 and
Identity 1 by hand; the identities numerically on 9,691 words (above). For O2 I re-ran the
script, checked the image lemmas, ran `bigstep0` on 3,500 random 0-ending words of 16–150 cells
(height gain at most 2, bound 4; all terminate within 30 bigsteps), and compared its outcome
(followed by the 1-ending stem's `F`-orbit) with the machine itself on 400 random 0-ending
words of 14–24 cells: 400 agree. The O2 excursion subcases (2a–2c, certificates C1–C4) I have
read but not re-derived.

**Plan for the Lean proof of `∀ w, Stops w`** [plan]. All of it is about `fg` alone, in a new
module beside `NestedAT2.lean` (or two, O1 and O2):
1. A total `F w := fg (w.length + 1) true w` (and `G`), with fuel monotonicity
   (`fg n b w = .word c → fg (n + k) b w = .word c`, same for `.stop`) so identities can be
   stated without fuel. `fg` works on nearest-first lists, so "ends in `s`" is `s.reverse` a
   prefix; worth fixing one convention for the whole module.
2. The image lemmas by induction on fuel, in the style of `fg_len`.
3. `absF`/`absG` as computable functions on `List (List Bool)` with a soundness theorem (well-founded
   on the suffix length; the nested case uses `fg_len`), and a computable closure checker with a
   soundness theorem ("every word ending in an `S`-suffix stops, given the `C`-suffixes do").
   The certificates (Stage 1, Theorem A's six cases, Stages 4–5) are then single
   `decide +kernel` calls; neon's runs say they are small (at most 600 abstract suffixes wide).
4. The six identities and the `H` rules, each by unfolding `fg` on a concrete suffix with the
   prefix abstract and casing on the inner results (as `fg_tB`, `fg_g5` do).
5. O2: the mod-6 collapse of `X 00 1^r 00` (induction on `r` in steps of 6, using the `g_k`
   rules), the lexicographic-decrease lemma, the height bound (excursion theorem with
   certificates C1–C4 as `decide +kernel` over an abstract `T`), and termination by the binary
   value of the padded `U` under a fixed length bound. This is the larger half.
6. `decided : MachineDecidedBy (TM.ofCode 4 2 3757614821) (decider stops_all)` and the TSV row.

## AT2 in Lean (2026-12-29, second lane)

Notes from the formalization lane, appended as it goes.

**The kernel is the constraint** [ran]. `decide +kernel` evaluates at roughly 60k simple function
calls per second here (a plain `Nat` loop of 200k iterations: 3.2 s). neon's suffix abstraction,
ported to nearest-first lists (`scratchpad/at2lean/absnf.py`, identical to `prove_o2.abs_F`/`abs_G`
on 20,000 random patterns), makes 203k nested `abs_F(… 0 0 1)` calls over the whole O1 proof
without a memo and 36k distinct ones with a global memo; its first Stage 1 funnel alone
(`0^6 100111`, 22 steps, at most 109 patterns wide) has 4,545. In the kernel that funnel took
49 s with sets as lists of `Nat`-coded patterns and 28 s with sets as binary tries (prefix-closed
sets, so pruning is free), so the whole O1 proof by neon's closures would be ~20-40 CPU-minutes.
Two things cut it: closing each stage's patterns as one union instead of one closure per pattern
(Theorem A: 319 closures and 141k nested calls become one closure and 19k, 8.8k with a memo), and
a memo threaded through the computation (`fib` with a threaded association list evaluates in
linear time in the kernel, so the kernel does share). `Nat.log2` is not accelerated in the
kernel (a loop calling it ran for minutes), so codes avoid it. A set-at-a-time abstraction on
tries without neon's truncation blows up: the nested call `F(F(·))` makes the work grow like
`1.47^depth`.

**The 1-ending half is proved in Lean** [ran, 2026-12-29]. `stops_one : ∀ x, Stops (true :: x)`
(`lean/Decidability/M4N2/Counters/NestedAT2O1.lean`), axioms `[propext, Quot.sound]`. The pieces:

- `NestedAT2Word.lean`: `F`, `G` as total functions (`fg` with fuel `|w| + 1`, enough by
  `fg_total`; more fuel changes nothing, `fg_succ`), the six rules as `@[simp]` equations, `Res`
  as a monad, and `stops_tB`/`stops_g0` (a `T` or `G_0` at the near end does not change whether
  the orbit stops; the `G_0` clock is six visits, then the visit passes to the word behind it).
- `NestedAT2Abs.lean`: neon's abstraction on tries, `ab`, with soundness `ab_sound` (the claim
  `FC b p S`: every value of the map on a word starting with `p` is covered by `S`). The base
  images (`BF0` … `BG2`) are proved by one induction on the length (`base_all`), and Lemmas 1/2
  (`F` never writes `1^k 0 1` or `1^k 0001`) by another (`F_not_bad`). `closeT T k cur K` is the
  closure check, cutting every pattern to `T` cells after each step; `closeT_sound` turns `true`
  into "every word covered by `cur` stops, given `K`".
- Truncating the patterns of the closure itself (not only the nested ones, which neon already
  cuts to `|y| + 2`) is what makes the kernel affordable: Stage 1's first funnel drops from 37,784
  distinct abstraction calls to 5,280 at 23 cells (the core has 23), and from 27 s to 3.6 s in
  the kernel. A memo threaded through the abstraction does not pay here: the patterns are long
  (20-50 cells) and almost never repeat (37,784 distinct calls out of 44,910), and the trie
  lookups made the check slower (43 s against 27 s).
- With truncation every identity but one becomes a direct closure. `0^5 1 00 111` (Theorem C)
  closes on its own at 28 cells (69.6k calls), so Theorem A, Corollary B and the map `H` are not
  needed; Corollary B's `0^6 1 00 111 00 1 00 1` then closes in 3 steps, and Links 1-6 (including
  Link 6, from the pattern `1`) close in at most 9 steps each. Only `0^7 1` keeps its identity
  `F^2(X 0^7 1) = G^3(X) 000 1 00 111` (`id_g71`, proved by `simp` with the rules, `X` unknown):
  its direct closure costs 408k calls, more than all the others together. The image of `G^3`
  comes from the abstraction (`g3_sub`).
- The chain is 18 patterns (`NestedAT2O1Data.lean`); the checks sit in four modules
  (`NestedAT2O1Ca` … `Cd`) so Lake runs them in parallel: 108 CPU-s, 73 s wall on the M5 Max, the
  largest `0^5 1 00 111` at 73 s. The interpreter (`#eval`) runs all of them in under a second.

**The 0-ending half, and AT2 decided** [ran, 2026-12-29]. `NestedAT2.stops_all : ∀ w, Stops w`
(`NestedAT2O2.lean`) and `NestedAT2Decided.decided : MachineDecidedBy (TM.ofCode 4 2 3757614821)
NestedAT2Decided.decider`, axioms `[propext, Quot.sound]`; row in
`decidability/data/4x2-nested-proved.tsv`. `lake build NestedBatch` from scratch for the AT2
modules: 190 CPU-s, 76 s wall. The proof of the 0-ending half differs from neon's in two places,
both simplifications:

- **No lexicographic order.** neon's termination is `|U|` with ties broken by lexicographic
  order, after an excursion of height at most 4. Requiring instead that every excursion end
  strictly shorter (`|U'| < |U|`) still closes, with more splitting of `U`'s pattern: 83 patterns
  for class `(t - 3) mod 6 = 1` and 48 for `= 3` (3 for every other class), patterns of at most 20
  cells (`decidability/docket4x2/at2/lean_gen.py o2`, which also emits `NestedAT2O2Data.lean`;
  `lean_gen.py o1` recomputes the O1 chain). So the induction is on `|U|` alone, and the lemmas
  "`F` and `G` lower" are not needed. Every short word where the split stops (82 and 47 of them)
  halts at once: its class's word is `.stop`.
- **Excursions are followed in the kernel**, not case by case. `NestedAT2Big.lean` proves the
  big step for any `X` by evaluating the rules (`F(U 0^t) = X 00 1^(t-1) 00`; `00 1^r 00 → Z(r-2)
  T`; five visits take `Z(m+6)` to `Z(m) G_0 T`; the six bases), so the orbit of `U 0^t` stops if
  the class's word (`X 0^k` or `F(X) 0^k`) does (`stops_big`). `NestedAT2Exc.lean` follows sets
  of abstract states (class, height above the start, patterns of `U`) layer by layer with the
  suffix abstraction (`exc`), and `exc_sound` turns a `true` into "every word of the states stops,
  given every shorter `U` does". The two heavy classes take 40 s and 35 s in the kernel; the
  other six, the splits and the short words take 2 s together. neon's hand subcases (2a/2b/2c)
  and certificates C1-C4 are subsumed.

No gap in the paper proof showed up; the Lean proof uses its architecture (suffix abstraction,
truncation of nested results, the mod-6 collapse, the bounded excursion) and replaces the
pieces that were hard to formalize (Theorem A's identities, the map `H`, the lex order) by
kernel checks that turned out cheap once the closure's own patterns are truncated.
