# (4, 2): the last six of the narrow survey's "few visits" tier (2026-12-29)

The few6 lane. Targets from `4x2-narrow.md` and `../data/4x2-narrow-exempt.tsv`:

- #7 `---0LB_1LB0LC_1LA0RD_1RD1RC` (AT), kind 2 of `4x2-aside2.md`, `4x2-extend.md`;
- #17 `0LB---_1LC0RD_1RD0LD_1LA0RB` (T);
- #18 `---1LB_1RC0LB_0RB0LD_1LA1LD` and #19 `---1LB_1RC0LB_0RB0LD_1LA0LD` (AT), a pair
  differing at `D1`;
- #20 `---1LB_0RC1RD_1RB0LC_1LA0LD` (T);
- #21 `---0LB_1RC0LD_1RB0RB_0LA1LB` (AT), kind 3 of `4x2-aside2.md`.

Modules under `lean/Decidability/M4N2/Few6/`, batch root `lean/Few6Batch.lean`, rows in
`../data/4x2-few6-proved.tsv`. Scratch in the session scratchpad `few6/`.

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

(none met yet)

## Log

### 1. #17 decided by a weighted scan [lean, 2026-12-31]

For `0LB---_1LC0RD_1RD0LD_1LA0RB` (837043864) start a scan
`S(w)` in B on the first cell of w with a 0 immediately to its
left. On return past that 0, omit a fixed prefix of the right
word depending on the state.

| Phase | A | B | C | D |
|---|---|---|---|---|
| Omitted prefix | 10101 | 01 | 101 | 0101 |

**Rules.** Empty input escapes to the right in the evtc set.
`S(1)` returns `C(empty)` and `S(10v)` returns `C(v)`.
For `S(0w)` cross one extra 1 after the recursive call. For
`S(11w)` cross two zeros. The latter can launch a second scan.

| First return `S(w)` | `S(0w)` | `S(11w)` |
|---|---|---|
| A(x) | halt | C(0101x) |
| B(x) | B(1x) | use `S(1x)` |
| C(x) | D(x) | use `S(1x)` |
| D(x) | D(1x) | B(0101x) |

| Second return `S(1x)` | First was B | First was C |
|---|---|---|
| A(y) | halt | halt |
| B(y) | B(11y) | C(11y) |
| C(y) | D(1y) | A(1y) |
| D(y) | D(11y) | A(11y) |

**Cost.** The following automaton reads from the far end of w,
starting in state 0. Prepending 0 costs one. The cost of prepending
1 depends on the state.

| State | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| Next on 0 | 0 | 6 | 7 | 8 | 0 | 8 | 0 | 0 | 0 |
| Next on 1 | 1 | 2 | 2 | 2 | 2 | 2 | 3 | 4 | 5 |
| Cost of 1 | 1 | 1 | 1 | 2 | 2 | 1 | 0 | 0 | 1 |

The search began on the two blocks 1 and 01. Merging states of
a four-block window gave a five-state automaton. Keeping the
state before a leading 1 as well lets it read individual bits.
To fit weights, close triples (input state i, phase q, output
state j) under the scan rules. Give each allowed triple a lower
bound on `cost(w) - cost(x)` for a return `S(w) = q(x)`. The
linear constraints for a two-call rule add both lower bounds
and the cost of the initial 11, and subtract the costs of the
1 on the nested call and the ones prefixed to its output.
Require also `cost(1x) < cost(11w)` for a B or C return.

`F17/Scan.lean` states the scan rules as a `Utmost.Calls` grammar
and checks them in the kernel: `linked` replays every rule on the
machine, `ranked` the inequalities (a zero in the credit table
excludes a triple), and `paired` the parity facts below. The generic
`bound` and `total` then prove that every scan returns, halts or
reaches the closed set (see `4x2-calls.md`; the hand proof this
replaced had five files and 533 lines).

**Left continuation.** Induct on the remaining left word. On a
blank left half, A and D returns are in the closed set, and B
goes directly to C. From C with payload x the run starts `S(1x)`
with two extra ones on the left. Only a B return can get back
to C, with new payload `11y`. This requires an odd initial run of
ones in x and leaves an even one in `11y` (both facts follow by
induction on scan derivations). Thus there is at most one retry.
All four initial states reduce to these cases.

`cd lean && lake build Few6Batch` checks the decider and
`F17.decided` with only `propext` and `Quot.sound`.

### 2. #19 (M1) reduced to a two-letter recursion [lean, open]

`Few6/F19/` uses the left tape, nearest cell first. Start in B moving
left with two ones waiting on the right. A successful return across both
ones is in B with `01` followed by the answer on the left. Write F for
this operation. The other outcome is settlement (a halt or the known
infinite right scan). A D visit on `01w` enters precisely F(w).

**Pure words.** With X = 1, Y = 01, the rules of `Run.lean` are

```
F(X^(2n+1))      = XX Y^n
F(X^(2n+1) Y w)  = XX Y^n X w
F(X^(2n+2) Y w)  = XY F(Y^n X w)
F(Y X^(2n+1) Y w) = X Y^(n+2) F(w)
F(Y X^(2n) Y w)   = Y F(Y^(n+1) F(w))
```

Even powers of X (including the empty word) and `Y X^n` settle.
Settlement in a child settles the parent. Only the first rule adds a
cell directly, and the last rule can combine growth in both children.

**Reduction for all tapes.** `Tail.lean` inducts on the length of an
arbitrary raw suffix after a pure prefix. Extending a pure derivation
either leaves the suffix alone or uses its first cell. In the latter
case the induction hypothesis applies from then on, independently of
the length of the pure word. This gives `allPass` from totality on pure
words. To finish, consume right cells by induction, handling leftward
B and D scans with any number of extra zeros on the right. On reaching
the blank right end, B and C run forever. `decided_of_total` takes just
the totality assumption.

**Passing operations through blocks.** Put J(w) = F(Yw), V(w) = Y F(w).
A plan is a finite list of these operations in execution order. Call
a word safe if every plan on it has a derivation. Then Y preserves
safety by `J(Yw) = V(V(w))` and `V(Yw) = Y J(w)`. Totality is equivalent
to safety of every word beginning in X (`starts_iff`).

Writing T = XYY, a plan on `Y^k T w`, k positive, preserves a positive
run of Y followed by T, and passes a computable plan to w unless it
settles. In detail, `J(Y^k T w) = Y^h(k) T p(k)(w)`, also for k zero.
Here h starts 0,1,1 and is 2 thereafter. The plans p start [J], [V],
with `p(k+2) = p(k) ++ p(h(k))`. The two-child rule proves this by
induction. V follows by removing the first Y and replacing it on exit.
For k = 1 the block `YT` passes J as V and V as J. This works through
any number of copies (`trains`).

**Growth.** The 36-cell D example in [`4x2-nested.md`](4x2-nested.md)
§4 gives an F input of weight 34 returning weight 39. Insert 2n+1
copies of YT between the leading Y of J and this input. The swaps
turn J into V, giving five cells of growth for every n. Use the
resulting call as the first child of the two-child rule with exponent
zero. `longer` and `largerCall` certify in the machine that the parent
has 47+14n cells and reaches a second child of 50+14n cells for every
right suffix. This defeats induction on length alone. It leaves open
whether the growth of a single successful call is bounded.

`cd lean && lake build Few6Batch` checks the reduction, block lemmas and
growth witnesses. #19 remains off the proved list.

### 3. #20 (M2) decided by a two-state cost [lean, 2027-01-01]

`---1LB_0RC1RD_1RB0LC_1LA0LD` (252720831), in
[`Few6/F20/`](../../lean/Decidability/M4N2/Few6/F20/).
The right visits in [`4x2-tcounters.md`](4x2-tcounters.md) have
a nested call that can grow even on a long chain. Scanning left
instead gives a rank for every call and a second rank for restarts
at the right boundary. The growth conjectures in [`4x2-growth.md`](4x2-growth.md)
are independent of this proof.

**The scan.** Read the left word nearest first, including the cell
under the head. X prepends 1, Y prepends 01, E = YXY and L = XXXY.
Start in D. The modes f, j and h have respectively ε, 01 and 1
pending before the unexamined right half. A return past the pending
bits in C, B or D leaves 01v, 101v or 1101v respectively on the
left. Write C(v), B(v) and D(v) for these returns.

On ε, 0 and 00w, f halts. On Y alone and Y0w it returns C(X)
and C(Xw) respectively, in nine steps. The remaining rules first
run f(w), then use the indicated column. The D column gives
another call whose result is the result of the whole rule.

| Request | C(v) | B(v) | D(v) |
| --- | --- | --- | --- |
| f(Xw) | B(v) | C(Yv) | f(Ev) |
| f(YXw) | C(XYv) | D(Yv) | j(Ev) |
| j(w) | D(v) | C(XYv) | h(Ev) |
| h(w) | C(Xv) | D(v) | f(Lv) |

For example, the first two rules leave 0 and 001 pending for the
first call. When it returns in D, the scanned 0 and 1101v on its
left already form Ev. `Tape.lean` checks each row on the machine.

**The cost.** The color of w is the parity of its initial run of
ones. Start at cost zero on ε. Prepending X costs 2 on even w
and 3 on odd w. Prepending Y costs 5 on even w and 0 on odd w.
An unpaired 0 costs nothing. Mode j adds 3 on even w and 2 on
odd w. Mode h adds 4 and 2. Mode f is free.

`Cost.lean` gives 36 lower bounds for the difference between the
request cost and the cost of the payload v, indexed by mode, return
state and the two colors. `Rules.lean` checks both that every call
costs strictly less than the parent and that combining the bounds
of the calls gives the bound for the parent. `Total.lean` then
proves termination by strong induction on the request cost.

**The wall.** A return D(x) onto the blank right end starts f(Ex).
If this returns D(y), the difference between the cost of Ex and
that of y is at least 10 for even y and 5 for odd y. Prepending E
costs 7 on even x and 2 on odd x. Give x an extra 3 for even parity
and the resulting cost falls by at least 1 in all four cases.
B and C run right forever on blanks. With more data on the right,
induct on that data. C can first move left across a run of ones,
leaving zeros, which B and C both cross to the right.

`F20.decider` and `F20.decided` use only `propext` and `Quot.sound`.
Direct simulation to 1,200 steps agreed on all 14,344 starts
through eight cells, of which 8,154 halted. Starting in B on
00 followed by the 142-cell counterexample to the length argument
in `4x2-tcounters.md` §7.3 with blank left, the decider reports
halting and the machine takes 9,247 steps.
