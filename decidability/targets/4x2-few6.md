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

`F17/Cost.lean` checks the resulting inequalities in the kernel.
A zero in the credit table excludes a triple. Induction on
derivations proves the bounds. Induction on cost then proves
that every scan returns, halts or reaches the closed set.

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
