# (4, 2): scans as data, ranked by weighted automata (calls lane, 2026-12-31)

Goal (a9, 2026-12-31): find what the hand proofs share, make it general, and see whether the
general form reaches any of the 23 open holes.

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing yet.

## 1. The shared skeleton [read]

Of the 76 hand proofs among the 259 closed holes, about 30 have the same shape: an inductive
relation on right words (a *scan*: start in a fixed state on the first cell with fixed cells to
its left, return when the head first crosses back), one `rfl` lemma per rule, a weighted cost
read from the far end with a credit table per (phase, input state, answer state), strong
induction on that cost, and then a hand induction on the left word. #17 (`Few6/F17`) is the
cleanest instance.

## 2. `Utmost.Calls` [lean]

`lean/Utmost/Calls.lean` (518 lines, axioms `[propext, Quot.sound]`):

- `Prog p n`: a scan's rules as a tree. `read f e` (first cell of the current word, or `e` if
  empty), `call pre ctx k next` (scan `pre ++ x` with `ctx` between the callee's `lam` and the
  caller's tape, continue by the phase with the answer as the current word), `ret q pre k`,
  `stop k`. The numbers are machine steps, used only by the link check.
- `Ev G pr x o`: the rules' meaning on words, no machine.
- `Auto` (states, transitions, weights read from the far end) and `Table` (`none` = that
  (phase, input state, answer state) never happens, `some d` = cost falls by at least `d`).
  `check A T strict G` walks the tree with automaton states for words. `bound`: every return
  respects the table. `total` (strict): every word has an outcome. With zero weights and
  `strict := false` it proves regular invariants (used for #17's parity).
- `Frame` (start state, `lam`, return state and `rho` by phase) and `link M F E G root`: every
  rule replayed by `Macro.microN` on symbolic configurations whose tails are the current word
  and the caller's left tape. `link_sound` / `settles_or_returns`: a return reaches
  `F.back q y l` for every `l`, a stop reaches `S` (a halt or a configuration of `E`).

## 3. #17 as data [lean]

`lean/Decidability/M4N2/Few6/F17/` is now this form (it replaced the hand proof on 2026-12-31;
same module path, `decider` and `decided`, so `4x2-few6-proved.tsv` and `Few6Batch` are
unchanged). The grammar is 5 definitions (about 15 lines), the old nine-state cost table is
reused verbatim, and three `decide +kernel` checks replace the old `Scan`, `Cost`'s six rule
checks and `Scan.bound`, `Rules`' seven step lemmas and `Scan.sound`, `Total.total`, and the two
parity inductions (`Scan.parity`, `Scan.b_even` become a four-state automaton with zero
weights). Left continuation and state dispatch are unchanged in substance.

| | lines | build |
|---|---|---|
| hand proof (before) | 533 in 5 files | 2.0 s |
| `Calls` form (now) | 340 in 2 files | 0.98 s (checks 0.55 s) |

[lean] `lake build Few6Batch`: `F17.decider` and `F17.decided` on `[propext, Quot.sound]`.
Before the swap, the new `machine` equalled the old by `rfl`, and the two `decided`
statements are identical. Negative controls: a step count off by one fails `linked`, one
credit lowered by one fails `ranked`.

## 4. Inferring grammars [ran]

`decidability/docket4x2/calls/infer.py SPEC S0 LAM [--mirror]` finds a grammar without reading
the machine by hand. Concrete runs on all words to length 8 plus random ones give `rho` for each
return phase (the common prefix of the returned cells). Symbolic execution then replays the scan
with the current word unread. A call is made when the head is back in `s0` with `lam` to its left
and the callee would need the unread word before it returns past the calling context (a short
probe decides this). Without that test, calls made as early as possible unroll forever: on #17
the D crossing re-enters a scan on `101y`. A call on the caller's own input becomes a `loop`
leaf, a continuation that cannot occur becomes `none`, and a run that walks off an explicit
empty right end becomes an `escape` leaf.

On #17 (B, `lam = 0`) it recovers the hand grammar, except that the second calls scan `01x`
with context `1` or `10` in place of `1x`. This variant is also valid, and #17's own automaton
ranks it (49 triples, 222 constraints).

`Prog` has no `none` constructor yet. Emitting inferred grammars as Lean needs one that `link`
accepts and `check` rejects.

## 5. Searching for the automaton [ran]

`infer.py`'s `rank` closes the set of possible (phase, input state, answer state) triples under
the rules, then solves the inequalities of `check` as a linear program (HiGHS), rationalizes the
solution and re-verifies it exactly in integers. Given #17's automaton, it ranks both #17
grammars. Searching over automata is the hard part. Window automata (state = the first k cells)
of widths 0–6 fail on #17, whose automaton is definite of depth 8; width 8 would have 511 states.
Failure at width k rules out every definite automaton of depth at most k. Such an automaton's
state is a function of the window's state, so its costs and tables are window costs and tables.
The only loss is the precision of the triple closure.

## 6. The open holes: every scan closes [ran]

`survey.py` runs the inference on each of the 23 holes in `4x2-holes-left.tsv`, in both
directions, for every start state and `lam ∈ {[], 0, 1, 00, 01, 10, 11}`. It ran on jobe,
8 processes at nice 15 for about 40 minutes, booked in NOW.md. `survey.tsv` lists the 382
closed grammars. Each hole has 12 to 21. 260 have only reads, calls, returns and stops; 118
also have `loop` or `escape` leaves. So the scan layer of every open hole can be inferred, and
its rules are data that `link` can check.

That layer was not what kept them open. The fork's reductions (#21, #38, #43, …) already prove
their scans by hand, and what remains is termination of the restart iteration.

## 7. Ranking the restarts fails [ran] [dead as tried]

`outer.py` encodes two fork reductions as `Prog` trees. One is #21's digit scan `Read` (two
digits, phases B and D; `Heavy/H21/Digits.lean`). The other is #38's (three digits, phases go,
high and low; `Narrow/N38/Digits.lean`). It then asks for a cost that falls by at least one on
every restart (B for #21, go for #38), with the other phases' bounds free, negative ones
included.

| | windows | windows × counters |
|---|---|---|
| #21 | 0–7 (255 states): none | k ≤ 3 × (mod 2, 3, 4; capped at 2, 3) of each digit: none |
| #38 | 0–4 (121 states): none | the same: none |

For #21 at width 0 the reason takes four lines. Write `x`, `y` for the digit weights and `d_B`,
`d_D` for the bounds.

- `D(XY s) = YX s` keeps the cost, so `d_D ≤ 0`.
- `B(Y s) = Y D(B(s))` needs `d_B + d_D ≥ d_B`, so `d_D ≥ 0`. Thus D returns keep the cost
  exactly.
- `Q(XX s) = Y Q(s)` needs `y ≤ 2x`.
- `B(Y s) = XXX D(s)` needs `3x + d_B ≤ y`. With the previous line this forces `x + d_B ≤ 0`,
  which contradicts `d_B ≥ 1`.

The emit rule turns one Y into three X's, the pass rule turns two X's into one Y, and no
finite-state weighting pays for both. Neither result proves that no automaton works; other
counters and non-definite automata in general are untried. Still, it fits `4x2-termination.md` (no additive potential for
#22). It also fits what closed holes on 2026-12-29 (#44, #40, #18): a reading of what the
machine computes, not a rank.

`h21probe.py` computes #21's digit `Read` as a function. Its longest B chains grow slowly: 1 at
3 digits, 2 at 5, 3 at 11, 4 at 14–16. So chain length alone sets no obstruction at these
sizes.

## 8. Extensions (2026-12-31, after the unification survey) [lean]

`4x2-unify.md` maps what else `Calls` would need. Four pieces are now in `Utmost/Calls.lean`,
and #17 still builds on them (`F17.decided` on `[propext, Quot.sound]`):

- **Signed credits.** `Table` entries are `Int`, and `ok` carries an `Int` budget. A
  non-strict `check` no longer constrains calls.
- **`Prog.jump pre k`.** A restart on `pre ++ x` with the same left tape, whose outcome is the
  caller's. `ok` checks that every callee bound `d1` gives a caller entry `d` with
  `d ≤ d1 + D − cost pre`. `link` checks that the machine reaches the frame's start on the
  new word.
- **`Auto.bonus`.** `total` now inducts on `cost + bonus (state of the whole word)`, and calls
  and jumps must lower that (`lower`).
- **`Prog.none`.** `link` accepts it, `check` rejects it, and `Ev` has no rule for it.

Porting #31 on these stopped at the frame. Its hand proof synchronizes at A on a 1 before a
word starting with 0, and at B on a 0 otherwise. After `I O` the caller enters the callee's run
in the middle, so no single `Frame` start lies on every call path of that decomposition. Either
several frames, or inlining those rules plus a product automaton, would carry it.

## 9. Several frames, #31, and the left continuation (2026-12-31) [lean]

**Several frames.**
- `Prog r p n` now has frame-indexed calls and jumps (`.call j …`, `.jump j …`).
- `Ev` takes a family `G : Fin r → Prog r p n`, and `link` takes frames `F : Fin r → Frame`.
- `Credits` holds, per frame, a table `T`, the input states the frame is entered on (`entry`),
  and an offset added to the measure (`off`).
- `ok` checks each callee's entry set. `check` walks each frame from its entry states only.
- A jump between frames needs `sameBack`: the same return states and `rho`.
- `total` and `bound` hold on words in a frame's entry set. #17 is `r = 1` and its entry set
  is everything.
- [ran] A two-frame #31 built on this on `[propext, Quot.sound]`:
  - frame 0 was B on the 0 of `0 g`; frame 1 was A on the 1 of `1 0 w`;
  - the entry sets were the words starting with 0 and with `10`;
  - the credit table was `Cost`'s, read through an automaton one cell late.
  `n31.py` models both versions' checks (in the `ok` walk only, not the machine: the Python
  doesn't count steps, and the first Lean `link` caught return step counts that were one too
  high, since a return's last left move is counted apart).

**#31 on one frame.** Writing the two frames showed a better start point. B on the 0 of
`0 g` writes a 1 and steps onto `g` in A, and every call path of #31 passes through that
point. So the frame is A on the first cell of `g` with `lam = [1]`, the two-frame
decomposition's synchronization points are gone, and so is the automaton read one cell late.
- `G` has three reads, two calls, one jump, seven returns and two stops.
- `ranked`: length, with a bonus of one on a leading 0 (the jump keeps the length), and answers
  one cell longer (`some (-1)`).
- `bounded`: the hand proof's `credit − 16`, verbatim. The six `*_check` lemmas and
  `Scan.bound`'s induction are gone, and so is the `Scan` relation with its `Size` and
  `scans`.
- The frontier descent now uses the bound of the whole scan of `1 0 w`, not the inner scan
  of `0 w`, so two bonus facts changed:
  - [ran] `c_bonus` holds for every colour of `0 w`, and `d_bonus` for every colour;
  - `c_bonus` fails for colours of words starting with 1, which a C return never has.
- [ran] `Narrow2Batch`: `N31.decided` on `[propext, Quot.sound]`; the files went from 557 to
  441 lines.

Frame-indexed Calls is sound and was exercised by the two-frame build, but no proof in the
tree uses `r > 1` now. The candidates in `4x2-unify.md` §4.1 (bouncers, H1, H6, #25, …) also
need the per-pass outer rank.

**The left continuation** (`Calls.settles_left`).
- A scan of frame `i` returns at `(F i).back q y l`, the head on the first cell of `l`.
- Crossing that cell is a program of the same kind, `X q b : Prog r p n`, run from
  `crossAt (F i) q b`, which is the return point with the cell under the head:
  - it stops;
  - it returns at another point one cell further left;
  - or it calls and jumps to scans.
- `crosses` checks every crossing with `link`, and `Prog.full` checks that no `none` is
  reachable.
- `settles_left` inducts on `l`. It needs the blank end as a hypothesis (`base`) and every
  scan's outcome (`total`).
- #31's `Left` structure and its `finish`/`zero`/`one` lemmas are now six table entries, one
  of them a jump (B on 0 is a scan again).
- #17's induction is eight entries. The C-on-0 entry is the same call-and-climb continuation
  as the scan rule `pairB`.
- [ran] `Few6Batch` and `Narrow2Batch` build. The base cases stay by hand: #17's parity retry
  at the blank end, #31's frontier.

## Where this leaves the lane

`Utmost.Calls` makes the scan layer mechanical: infer the grammar, check it against the machine
with `link`, and rank it with `check`. It shrank #17 by a third. Many of the 259 closed hand
proofs could be ported the same way, which is cleanup work for after closure. It does not close
any of the 23 open holes by itself. Their open part is the restart iteration, where additive
finite-state costs fail in every family tried here.
