# (4, 2): the seven crawlers by span bounds on halting runs (2026-12-29)

One lane. Targets: family 5 of `4x2-triage.md` (T1, T4, T5, T8, T17, T18, T27),
starting with T17 `1LA0LB_0LC---_0RA1RD_1LD0RC` and T18 `1LA0LB_0LC---_0RD0RA_1RC0RC`.
Earlier work: `4x2-crawlers.md` (readers, all dead) and `4x2-t18.md` (lex counters,
growth measured, §1–6). Marks: [ran], [hand], [read], [lean], [open], [dead]. Scratch
tools in the lane scratchpad (`crawlers2/`), the ones worth keeping copied under
`../docket4x2/crawlers2/` at the end.

The idea of this lane: `Crossing.machineDecidedBy_on` (and Span's counting) only look at
**halting** runs. A halting run never repeats a configuration, so a computable bound on
the span of halting runs alone decides the machine, and the closed set's runs, with all
their growth, drop out.

## Collatz watch

None met so far.

## Log

### 1. Overshoot of halting runs only [ran]

`crawlers2/over.c` (exhaustive: every start state, every word of length L, every head
position in the word, 20,000-step limit) and `crawlers2/overr.c` (random words, uniform
density, random state and head). Overshoot = cells visited beyond the initial interval
`[0, L-1]` on each side, over **halting** runs only:

| machine | left, exhaustive L ≤ 13–14 | left, random L = 30 / 200 (/1000) | right, exhaustive | right, random |
|---|---|---|---|---|
| T17 | 0 | 0 / 0 / 0 | ≤ 3 | 4 at L=50, 3 / 3 / 2 |
| T18 | 0 | 0 / 0 / 0 | ≤ 2 | 2 / 2 / 2 |
| T4 | ≤ 6 | 5 / 6 | ≤ 4 | 3 / 2 |
| T5 | ≤ 7 | 8 / 6 | ≤ 1 | 1 / 1 |
| T8 | ≤ 5 | 5 / 4 | ≤ 3 | 3 / 3 |
| T27 | 9, 9, 9, 11 (L = 10..13) | 13 / 12 | ≤ 4 | 4 / 3 |
| T1 | ≤ 7 | 6 / 6 | 14, 18, 18, 18 | 26 / 44 |

Against all runs, unbounded (cyclers, gliders). So on six of the seven the halting runs
stay within a constant of their word (T27's left perhaps slowly growing), and T1's right
end is the exception. T17 and T18 never step left of their word at all in a halting run.

**T17, left side, by hand.** The head first steps to the cell `k-1` left of everything it
has seen with all of `≤ k-1` blank, arriving by a left move: `A0` (→ A), `A1` (→ B),
`B0` (→ C) or `D0` (→ D). `A` on blanks with blanks left fills forever; `B` at `k-1`
goes `B0` to `C` at `k-2`, `C0` to `A` at `k-1`, then `A` fills forever; `D` on blanks
with blanks left writes 1s leftward forever (`D0 → 1LD`). `C` at `k-1` came from `B0`
at `k`, which wrote 0 at `k`; `C0 → 0RA` puts `A` at `k` on that 0, which fills and
steps to `k-1`, the case of `A`. So no halting run of T17 leaves its word on the left.

**T17, right side, first excursion, by hand.** At the first visit to `r+1` (`r` the right
end of everything seen), right moves are `C0 → 0RA`, `C1 → 1RD`, `D1 → 0RC`. `D` at
`r+1` with `c_r = 1` and blanks right is the glider escaping (three steps a cell, for
ever). `A` at `r+1` fills `r+1, r` and walks left from `r-1` with `1 1` behind it; `C`
at `r+1` goes to `A` at `r+2`, which fills `r+2, r+1, r` and walks left from `r-1` with
`1 1 1` behind it. So after the first right excursion of a run that halts, the right end
is a run of 2 or 3 ones with `A` walking left, the left part arbitrary.

### 2. The left side of T17 and T18 is a closed set; the right side grows [ran, hand]

**Fresh-cell families.** The first time a run steps left of every cell it has seen (and of
its word), the configuration is `q'` on a blank with only blanks to the left and `w` next
on the right, for a transition `(q, s) → (w, L, q')`, the rest of the right half arbitrary
(every such configuration is one step from a start). So "no halting run leaves its word on
the left" is exactly "every configuration of this regular family runs forever", which a
closed regular set (`Mitm`) containing the family certifies. `crawlers2/famcheck.py` asks
`utmost closed --search` for one per transition and checks that the found set marks the
class `(blank left, q', blank, any right class after w)`.

- T18: one set, left automaton 3 states (no `11` read yet, last symbol 0 or 1; or `11`
  seen), derived right side 6 states. In words: **a configuration of T18 whose left half
  contains no `11` and ends in 0 never halts**, whatever the state, head and right half
  (`B` on a 1 excepted); with the left half ending in 1, all but `A1`, `B1` and some `D0`.
  The A walk halts only at a `11` read from the right, and nothing T18 does left of the
  head creates one. Patterns in `crawlers2/T18.zl` (17 lines; `utmost rank --closed`
  accepts it, 3x4 sides, 56 of 96 classes).
- T17: the hand argument of §1, and the search finds 2-state left automata for all four
  left moves.
- Neither right side: the family halts (that is the right overshoot of §1).

**Survey over the 84 holes left** (`famsurvey.py`, one search per transition and side,
two random right halves, up to 8 states, 20 s each): 45 holes have one side whose fresh
family is closed, none has both. So on 45 holes halting runs provably never extend the tape
on one side, and what is left is the other side's overshoot in halting runs alone.
One-sided Margin on that other side (`margin.py`: margin words under visits from every
entering state) fails on all 45 (hundreds of words), as expected: the entering state is
adversarial there and the real ones come from the crawl.

**The right side of T17 and T18 is not a small constant.** Hill-climbing halting runs for
the right overshoot (`climb.c`): T18 3 (L = 30, 80, 150; three growth events of +1, each
`C3` at the rightmost 1), T17 4 at L = 30, 6 at L = 80 (three growth events of +2, each
`D2a` at the rightmost 1, at times 312, 522, 1946 of a 2,106-step run). Growth events
come in epochs: the crawl reaches the right end, grows it, and a long `A` walk takes the
zigzag back left. On T18 every second growth event seen (2-event halting runs, L = 40) has
the tail `1 0 1 0 0 1` just before it. So a proof of the right side is the conveyor theory
of `4x2-t18.md` §3 again, now on the right end and on halting runs only.

**Span with the left closed set as N** (`spann.py` with `T18.zl`): still infeasible, total
slack 1, all on `C1` stepping right off the rightmost 1 (the growth step). Plain `--sweep`
rank over `T18.zl`: 14 transitions left.

### 3. Bounding the right side: what was tried [ran, dead so far]

The tools are now in `../docket4x2/crawlers2/` (README there).

**Larger words.** Hill-climbing halting runs (`climb.c`, 200 restarts, 150 s each) gives a
right overshoot of T17 5, 6, 6 and T18 3, 3, 3 at L = 40, 120, 400. Random sampling of T18
(`exc.c`, 2M starts, random state and head): halting runs by number of growth events,
L = 20: 957,980 / 42,261 / 3,497 / 19 / 0 (for 0, 1, 2, 3, 4); L = 200: 1,369,465 / 4,834 /
485 / 4 / 0. So the conjecture is a constant: at most 3 cells past the word on T18, 6 on
T17, from any start. But between two growths the head goes deep into the word (largest
distance left of the growth point after growth 1: 19, 59, 81 at L = 20, 60, 200), so
what pays for a growth lies in the junk the sweep meets, as §2 of `4x2-crawlers.md` said.

**Growth levels** (`graded.py`). Classes: K cells on each side of the head and a flag
for "blank beyond". Z is the greatest closed set of classes that halts nowhere. Y_1 is the
set reached after a growth move (a right move with blank right half), closed under the
other moves outside Z; Y_{j+1} is built from the growth moves out of Y_j. If the growth moves
out of Y_b all land in Z, a halting run makes at most b growth moves, and the span bound
follows. **Pitfall, seen here:** a flag that turns to "anything" and never comes back
loses the growth moves made from it. A first version did that and "proved" a 1 to 5
level bound for all seven, T17's included, though hill-climbing exceeds it. With an exact
flag (popping a 1 from a nonblank beyond can leave it blank), T8 right gets 4 at K = 5 and
7, T17 left 0 (§1), and every other side of the seven finds no bound at K = 3, 5, 7.
Levels are a special case of `Span.lean` (unit weights, `g = b − level`), so this adds
nothing to the LP below. It is only a quicker test.

**Span with far-end windows.** `sides.py` now has `fK`, the first K cells read from the far
end (then frozen), so a class can see the far end of the tape while the head is away. On
T18 over `T18.zl`: `c/f3`..`c/f6`, `w3/f4`..`w5/f6` and `f3/f3`..`f3/f6.w2` are all
infeasible, the slack always on the growth step (one unit per copy of it). On T8, T4, T5
and T17 over their evtc sets, `w2.f3`, `w1.f4` and `w3.f3` on both sides are infeasible too.

**Counting fresh visits in the machine** (`mb.py`). Telling the fresh blank (0) from a
written blank (2), and carrying a counter that leads to a copy of M after the (b+1)-th
fresh visit (a halt before that loops), makes "a halting run makes at most b fresh visits"
the same as "M_b never halts from words over {1, 2}". A closed-set learner could then
find the levels with learned automata in place of windows. For T18, b = 3 gives a
(21, 3) machine, which `utmost closed` does not take (`Table` holds 16 cells). If a
learner over bigger tables existed, this would be the test to run, and the Lean side
would need a simulation lemma from M_b to M.

**Toward a hand theory of T18's right side.** Read right to left, the A sweep is a
transducer on tokens: `0 ↦ 1`, `1 0 1 ↦ 0 1 1` (A goes on past them), `1 1` halts,
`1 0 0` turns into C. So after a growth, the stretch the sweep passed is in `(1|110)*`
(left to right), then the `11` that the growth wrote. `cpass18.py` runs a C from the turn
`0 1 [0]` through `(1|110)^k 11` for k ≤ 9. Out of 1,023 stretches, 555 come back left of
the turn as C with no growth, 154 as A with none, and 11 + 14 + 6 + 3 with one or two growths.
The rest escape. What comes back then meets the junk again. A proof would follow the right
end's pattern across these returns and show that it can't return to a state that allows a
growth more than three times. That is the conveyor theory of `4x2-t18.md` §3, moved to the
right end.

**Collatz watch:** nothing Collatz-like in any of the seven.

## T1 by pairs of passes

**Decided in Lean.** On `---0LB_1LC1RD_1LA1LD_1RB0RB`, start B on 0 with
`01w` to the left, nearest cell first. A pass returns to the right in B with
`01F(w)` on the left, or halts. The rules below follow by composing the
returns with the fixed steps between them. A missing case halts, as does
any expression with a halting subcall.

```
F(1w)   = 11w
F(01)   = 0111
F(010w) = 0111w
F(011w) = 01 F(0w)
F(001w) = 01 F(F(w))
```

To prove all calls finish, keep the first two passes together. Write
`F(0w) = 01 Q(w)` and `F²(0w) = 01 H(w)`. The equations expand as follows.

| w | Q(w) | H(w) |
|---|---|---|
| 1 | 11 | 0111 |
| 10v | 11v | 01 Q(1v) |
| 11v | 01 Q(v) | 111 Q(v) |
| 010v | 01 H(v) | 111 H(v) |
| 011v | 111v | 0101 Q(v) |

Each call on the right is on a shorter argument. The table gives a first
result even when the second halts. Both results start with a bit and a 1.
Q adds at most two letters and H at most three. In particular a word
starting with 0 halts or reaches `0101 b1 u` in one or two passes with
`|u| + 1` strictly less than the original length.

At the blank right end, a return launches the next pass. Let
`W = 010101`, `V = 0111101`. Then `F(Ww) = Vw` and `F(Vw) = W F²(w)`.
Thus `(W|V)* 1 Σ*` admits passes forever. A finite derivation of halting
or reaching this language on w lifts to Ww, including if the second of a
pair of passes halts. This takes care of `b = 0` above. For `b = 1`, two
passes give `W F(0u)`, so lift the derivation for `0u` after its first
pass. These are precisely the two shorter arguments needed for induction.

A B on 0 with an arbitrary left word halts or returns with prefix 01.
A B on 1 and either D step right immediately. Induction on the remaining
right word and the initial steps of A and C give all starting configurations.

Checked by `lake build CrawlersBatch`, modules in
[`Crawlers/T1`](../../lean/Decidability/M4N2/Crawlers/T1/). The decider
and theorem use only `propext` and `Quot.sound`. On all 6,152 starts
through seven cells the decider agreed with 1,500-step simulation.
5,074 halted, the longest in 271 steps.

## T5 by four rightward scans

**Decided in Lean.** On `---0LB_1RC1RD_0RC1RB_1LA0LD` two escapes
are enough. C on a blank right half runs to the right forever. B on
1 with 101 on its left, nearest cell first, and blanks on the right
comes back after nine steps with 1011 in place of 101.

F scans the right word in B. Its returns are B with 01x waiting on
the right, written b(x), and D with 00x waiting, written d(x).
G starts in C with a 0 on the left. T starts in B with 10 on the
left. Both return with a bit tag and a word x. Tag 0 means A
with 10x waiting and tag 1 means B with 01x waiting. The tag is
exactly the bit prepended to x on crossing one more left-hand 1 in
these states. The auxiliary scan A starts at B on 1 with 101 on the
left and w on the right. It returns b(x), abbreviated to x below.

```
F(1)    = b(ε)               A(1w) = 000w
F(10w)  = b(w)               A(0w) = 1 A(w)
F(11w)  = d(w)
F(01w)  = b(11x) if F(w) = b(x), d(00x) if F(w) = d(x)
F(00w)  = b(ix)  if G(w) = (i,x)

T(w)    = (0,00x) if F(w) = d(x), (1,A(x)) if F(w) = b(x)
G(1w)   = T(w)
G(0w)   = (1,iy)  if G(w) = (1,x) and T(x) = (i,y)
```

A missing return means a halt or one of the escapes. To find the
certificate, first use the first two bits, distinguishing shorter
words, to bound the change in weight for each scan and return tag.
Charge each scan the weight of the input plus a bonus for the
scan and input color. Each recursive call must be strictly cheaper,
including the calls of A and T on a previous result. These are linear
constraints once the possible input and output colors have been
closed under the rules.

At the left end a B return with 01w waiting launches T(w). A return
(i,x) then gives the same problem on ix. Tracking eleven initial bits
with blank padding makes this return graph acyclic. Removing unnecessary
prefix tests, merging states while retaining acyclicity and combining
with the first two bits gives 49 states. Their heights are at most
eight. The two decreases handle different recursions, so one scan can
still increase the length of the right word.

[`Crawlers/T5/Check.lean`](../../lean/Decidability/M4N2/Crawlers/T5/Check.lean)
checks both arguments in the kernel. Induction on the remaining left
word gives all starts. `lake build CrawlersBatch` checked the proof and
executable with only `propext` and `Quot.sound`. All 6,152 starts through
seven cells agreed with a 1,500-step simulation. 2,344 halted, the
longest in 49 steps.

## T27 by two return languages

`1LB---_1RC1LD_0RD0RC_1LA0LB`, code 4125728319. Write both words
nearest cell first. F(w) starts in B on the first bit of w. Returns
C(x) and D(x) read the next right bit in C with x to the left, or
in D with 0x to the left. A pending U puts 01 to the right, V puts
111 there and L is the right word 11 followed by blanks.

```
F(0w)   = C(1w)          U C(x) = D(1x)     V C(x) = C(000x)
F(11w)  = U F(w)         U D(x) = V F(x)    V D(x) = D(111x)
F(100w) = V F(w)         F(101w) halts
```

On an empty right word D(x) starts F(x) with L pending. With L
pending, C(x) reaches D(00x) on a blank right word and D(x) starts
F(11x), again with L pending. Three exact drift identities suffice
for the stop test. At a blank right end D(00x) becomes D(0010x)
in 6 steps and D(111000x) becomes D(1110001x) in 21. At the left
end F(1111111101) repeats with one extra V in 77 steps.

Induct on the unexamined suffix e. A request to read e can have
nothing, 1 or 10 buffered. For a nonempty e those three requests
reduce to the induction hypothesis after consuming a bit. At the
actual end calculate the effect of implicit blanks. Use the same
two languages throughout, beginning with C(1e). Here x is arbitrary,
A is the prefix 1000000, B is eight ones followed by four zeros,
P is 1000 and H is 11000.

```
K = H* (1e | 11e | 111e | 000x | P x)
C = 1e | 0001e | 000000 K
D = (111)* (11e | 10001e | A K | 1111111101e | B K)
```

V preserves the languages immediately. For U the only work is on a
D return, when F scans the word again. Extra pairs of leading ones
each leave a U pending. The crucial case F(B x) reduces to T(x),
which is F(x) with UVUUV pending, innermost move last. T(H x)
reduces to T(x) with an extra UV outside. T on K ends the computation,
requests e or gives D on one of the following words.

```
A 000x       B 000x       111 A H^n P x
```

[`Orbit.lean`](../../lean/Decidability/M4N2/Crawlers/T27/Orbit.lean)
enlarges these families just enough to close them under U. They
are all solved with L pending. In particular at the right end
D(B H^(n+2) P x) with L pending reaches D(B H^n P y) with L
pending, where y = 11000010001x. The length of the tape can grow
even as this counter falls. The cases n = 0 and 1 reduce to the
other families. The same F calculation therefore proves both the
U rule and the right-end restart. Induction on the initial right
word now covers every start.

`lake build CrawlersBatch` checked the executable and proof using
only `propext` and `Quot.sound`. All 6,152 starts through seven cells
agreed with a 1,500-step simulation. 2,014 halted, the longest in
169 steps.

## T8 by three leftward scans

`---1LB_1RC1LD_1RD0RB_0LA0LB`, code 263756158.
[Lean proof](../../lean/Decidability/M4N2/Crawlers/T8/Decided.lean).

Read both words nearest first. Write B(w,r) for state B on the
first bit of w with r on the right, and use an implicit blank
when w is empty. The three scans start as follows.

```
F(w) = B(1w,r)    J(w) = B(w,01r)    P(w) = B(w,10101r)
```

A scan either halts, enters a known drift or returns to the first
bit of r. A return has tag b, c or d according as the state and
left word are B 0101x, C 10101x or D 110101x. P can only return b.
For instance F(1w) runs J(w). J(1w) runs F(w) with 01 pending.
A b return becomes b(01x), a d becomes b(0111x), and a c launches
P(x) with 00 pending. If P returns b(y), these zeros turn it
into d(y).

The [eight colors](../../lean/Decidability/M4N2/Crawlers/T8/Check.lean)
store the nearest three bits padded with blanks. Each new bit costs
one or two units depending on its value and the color behind it.
The first recursive call removes a nonempty prefix. The return
table gives a credit for each allowed combination of mode, tag and
input and output colors. If the credit is k, the output cost is
at most the input cost plus 3 minus k. At each nested call the
prefix cost plus the credit exceeds 3. Lean checks both the strict
decrease and the production of a valid return entry in every rule.

At a return, process one right bit. Only d on 1 can call a scan,
and that is P with two zeros pending. Thus the unread right word
strictly shortens. At the end d(x) advances to d(11x) in 18 steps.
At the other end J on the empty word pushes an extra zero behind
the pending 01 in five steps. The decider recognizes these two
infinite runs. Before the first scan, induction on the left word
and inspection of two right bits cover all remaining starts.

`lake build CrawlersBatch` checked the executable and proof using
only `propext` and `Quot.sound`. All 6,152 starts through seven cells
agreed with a 1,500-step simulation. 3,740 halted, the longest in
39 steps.
