# (4, 2): #40 and #62 by an excursion reading, the way #44 went (heavy-counter lane, 2026-12-29)

#40 `1LB---_0LC1LC_1RD0LA_0RC0RD` (code 4,108,644,056; frontier left, so reflected
`1RB---_0RC1RC_1LD0RA_0LC0LD` with the frontier right) and #62 `0LB---_1LC0RD_0LD1LA_0RB1RB`
(code 836,986,310; frontier right). Template: `lean/Decidability/M4N2/Heavy/H44.lean`
(`4x2-steppot.md` §8.3-8.4). Scratch scripts in the session scratchpad, copied to
`../docket4x2/heavycounter/` when they matter.

## Collatz watch

Nothing yet.

## 1. #40: the excursion as a token recursion [ran, hand]

Reflected table `1RB---_0RC1RC_1LD0RA_0LC0LD` (frontier right, heavy left). A right move enters
`A`, `B`, `C`; a left move enters `C` (from `D` on 0) and `D` (from `C` on 0, `D` on 1), so an
excursion comes back in `C` or `D`, and one that comes back in `C` leaves a 0 on its first cell.

**Per cell** (heavy3's recursion, checked against the TM on all words to 13 cells, every entry
state): `E_A(1u)` halts, `E_A(0u) = Q1(E_B(u))`, `E_B(xu) = Qx(E_C(u))`, `E_C(0u) = (D, 1u)`,
`E_C(1u) = Q0(E_A(u))`; `Q0(C, w) = (D, 1w)`, `Q0(D, w) = (C, 0w)`, `Q1(D, w) = (D, 0w)`,
`Q1(C, w) = Q0(E_A(w))`. At most two sub-excursions per cell is a local fact here: a cell is
re-entered only after a `C` return onto a 1, which `C` turns into a 0 before sending `A` on.

**By blocks.** Write `G = E_A`. Unfolding a few cells (all exact against the TM):
- `G(1u)` halts; `G(0000u) = (C, 0001u)` (the blank: `G(ε) = (C, 0001)`);
- `G(0001u) = Q0(G(011u))` (one cell further on), `G(010u) = (D, 001u)`;
- `G(001u)`: `G(u) = (D, d)` gives `(D, 010d)`, `G(u) = (C, 0z)` gives `(C, 0001z)`;
- `G(011u)`: `G(u) = (C, c)` gives `(D, 001c)`; `G(u) = (D, d)` runs `G(0d)` (one cell back), and
  `(C, w)` there gives `(D, 01w)`, `(D, w)` runs `G(0w)` and gives `Q0` of it.
So the only calls on something other than a suffix of the word are `G(0·d)` on a D-result `d`:
the orbit of the tail. Steps per excursion are linear in the word (at most 335 at 16 cells), and
the output can be 2.3 times as long as the input (`(011)^k`), so no length measure.

**Token states** over a tail `r`: `τ3 = 0001r`, `τ2 = 001r`, `τ1 = 01r` (r starting with 0),
`τ10 = 011r`, `τ0 = 1r` (halts), `τε = r`. With `d, d', d''` D-results and `c, w, z` C-results of
successive excursions of the tail (each next one on `c` itself or on `0·d`):
- `τ3 r`: `(C, c)` → `(C, τ3 c)`; `(D, d), (C, w)` → `(C, τ2 w)`; `(D, d), (D, d'), (C, z)` →
  `(C, τ1 z)`; three D's → `(D, τ0 (0d''))`.
- `τ2 r`: `(D, d)` → `(D, τ1 (0d))`; `(C, c)` → `(C, τ3 c.tail)`.
- `τ1 y` → `(D, τ2 y.tail)` at once.
- `τ10 r`: `(C, c)` → `(D, τ2 c)`; `(D, d), (C, w)` → `(D, τ1 w)`; `(D, d), (D, d'), (C, z)` →
  `(D, τ0 z)`; three D's → `(C, 0d'')`.
After an excursion of the token word the next one is on its result (`C` or `D`), on the result's
tail (`C`: what a later `0001`-shaped parent does) or on `0·` result (`D`). Every such word is
again a token state over an orbit word of the tail, using at most 3 tail excursions per step, so
**the orbit of a word is defined for every length once its tail's is**, and induction on the
word's length leaves only the blank, whose orbit stays in `{τ3, τ2}*` over the blank, all `C`,
one tail step per step: induction on the number of steps, as #44's `orbit_blank`.

### 1.x In Lean [built]

`lean/Decidability/M4N2/Heavy/H40.lean`, in `HeavyBatch`: `H40.decided :
MachineDecidedBy (TM.ofCode 4 2 4108644056) H40.decider`, axioms `[propext, Quot.sound]`,
`code_eq : machine.reflect.code = 4108644056`. Row in `decidability/data/4x2-heavy-proved.tsv`.

The proof is the plan above, with two adjustments found while writing it:
- `Orb N x` carries the choice of continuation (after a `C`-return with `0 v`: `0 v` or `v`;
  after a `D`-return with `d`: `d` or `0 d`), which is exactly what a parent block can hand to `A`
  next. With it the four block lemmas (`tokens`) go through jointly by induction on `N`, at
  budget `3 N` on the tail; no lemma needs the parent's context.
- The blank needs its own orbit (`OC`, all returns in `C`), since it is its own tail; there the
  blocks `0 0 0 1`, `0 0 1` use one tail excursion per excursion.
`orbit` is strong induction on the length, splitting on the first four cells by `hd0`; `out_A`
is `Orb 1`, and `out_B`, `out_C` follow by the one-cell rules. The compiled decider agrees with
a direct simulation of the original table on all 1,800 configurations with at most 3 cells
each side (526 halt).


## 2. #62: `0LB---_1LC0RD_0LD1LA_0RB1RB`, frontier R [decided in §2.2]

Scripts in the lane's scratch (`r62.py` the recursion, `depth*.py` counts by depth, `clos.py`,
`rle.py`, `lang.py` the blank's closure); summarized here.

**Recursion.** `A`: 0 → 0LB, 1 halts. `B`: 0 → 1LC, 1 → 0RD. `C`: 0 → 0LD, 1 → 1LA. `D`: 0 → 0RB,
1 → 1RB. A right move enters `B` or `D`; an excursion at cell `p` is a run of sub-excursions at
`p + 1` on the evolving tail. Checked against the TM on every word up to 12 cells, both entries
(16,382 cases, 0 mismatches).

**Exit shapes (structural, no induction).** The exit is fixed by the state at `p`: `A` on 0
exits `B` writing 0, `B` on 0 exits `C` writing 1, `C` on 0 exits `D` writing 0, `C` on 1 exits
`A` writing 1. So a return in `B` or `D` leaves a 0 on its first cell, in `A` or `C` a 1, and
`E_B` on a `0…` word is immediate, `(C, 1 u)`. Then:
- `E_B` never exits `A` (its cell holds 0 from the first step on, or it is immediate).
- `E_D(0 u)` exits `C` or `D` only (the cell stays 0 until the exit).
- `E_D(1 u)` exits `A` or `D` only.
- **No excursion halts on any word**: `A` reaches a cell only by a `D`-sub's return, and a
  `D`-sub runs only after `B` on 1 wrote a 0.
- The chains at one cell, with `·` an immediate `E_B` on a `0…` word: `B0`: none. `B1`: `D`-sub
  → `A`: exit `B`; → `C`: exit `D`; → `D`: `·`, exit `D`. `D0`: `B`-sub → `B`: exit `C`; → `C`:
  exit `D`; → `D`: `·`, exit `D`. `D1`: `B`-sub → `C`: exit `A`; → `D`: `·`, exit `A`; → `B`:
  `D`-sub on the `0…` result → `C`: exit `D`; → `D`: `·`, exit `D`. At most three sub-excursions,
  at most two that recurse.

**So every word but the blank is easy**: `Orb (3 N) u → Orb N (y :: u)` (an orbit carrying the
exit shapes, with the `B`-component on `0…` words forced to `(C, 1 u)`), and strong induction on
the length reduces everything to the blank's own orbit, `Orb N []` for all `N`, with arbitrary
entries. That is the whole difficulty.

**The blank [ran].** Unlike #44's (a binary counter: `N` excursions on `000` use `⌊N/2⌋` of the
tail) and #40's (one tail excursion per excursion on all-`C` blocks), #62's blank orbit spreads:
- `N` top-level excursions reach depth about `2.5 N`; the per-depth maximum count rises to about
  `2.4 N` around depth `N` and then falls by one per cell.
- Counting only excursions that recurse (not `B` on `0…`), the maximum at depth 1 is `N - 1`, but
  per entry sequence the count can rise with depth by up to about `N / 3` (e.g. `BDDBBBBBBBBB`),
  so no count, weighted by entry type, decreases from one cell to the next.
- The closure of the blank (52 words to 14 cells, 124 to 22, all with isolated 0s) has the shape
  `P · (0 111)^k 0 11`: a train of `0111` blocks ending in `011`, behind a prefix `P` of runs
  (`[0] 1^a`, `[0] 1^a 0 1^b`, with `b` in 4, 5, 6, 7, 9, 10, 13, …, and `4`-runs). `E_D` on the
  train itself is a traversal that shifts it one cell deeper: `E_D(T_k) = (C, 1 T_k)`, by
  induction on `k` through one `E_D` call per block (`E_D(0111 r)` calls `E_B(111 r)`,
  `E_D(11 r)`, `E_B(1 r)`, `E_D(r)`, the last returning `(C, 1 r)`). Long leading runs turn into
  several new blocks at once (`1^13 T_8 → 0 11 0 1111 0 1111 T_10`), so the train grows at its
  deep end by up to 2 blocks per top-level excursion.
A sufficient condition for #62 is a closed language of prefixes in
front of the train with a law for each (prefix, entry), as heavy4 did for #21's families. Not
attempted in the first pass. See §2.2 for the proof.

Collatz watch for #62: nothing Collatz-like; the blank's orbit is linear (depth about `2.5 N`).

### 2.1 Why the blank resists a count, and what a proof needs [ran]

- **No local measure decreases with depth.** An LP over every entry sequence up to 10 for a
  weighting of excursions by type (entry state and the next 1, 2 or 3 symbols) that strictly
  drops from each depth to the next is infeasible for all three widths. The reason is the
  train: a traversal `E_D(T_k) = (C, 1 T_k)` passes every cell of it once, so counts are flat
  along the train and fall only at its end. There termination is the train's finiteness
  (induction on `k`, the block law `E_D(0111 r) = (C, 1011 v)` when `E_D(r) = (C, v)`), not a
  count.
- **The reduction is not progress by itself.** The real runs need excursions only into regions
  that started blank (`hret` beyond the tape's right end), so "every word, given the blank's
  orbit" (the one-cell lemma above) is equivalent in content to the open claim. Not worth a
  Lean module on its own.
- **The prefix side is a transduction.** One excursion on `1^a T_6` turns the run into mixed
  runs by what looks like residue classes of `a` (`a = 12`, `B`: `0 1^5 0 1^7 0 111 T_6`;
  `a = 13`, `B`: `0 11 0 1111 0 1111 0 111 0 111 T_6`; `a = 18`, `B`: `0 1111 0 1111 0 1^9 0 111
  0 111 T_6`), consistent with the precision lane's `1^n` reading (`4x2-precision.md`, linear by
  `n mod 8`, about `2.6 n` cells out).

**The earlier plan for #62.** The blank's orbit described exactly: the run laws `E_X(1^a r)`,
`E_X(0 1^a r)` in front of the train (by residue of `a`, as H44's `ones_law` did for #44), the
train's traversal laws, and the closure of the prefix language they generate, with each law
checked to send the language into itself. The walkers also need a small variant of
`reaches_left_walk`: #62 lacks `LowCell.Cond`, and with the side-L certificate from `steppot/emit.py`
(base 2, weight 27 on a 1, kappa `[-67, -34, -31, -16]`, `Valid` by `decide`) the natural closed
set is `B`, `C` on a blank and `D` on a blank followed by a 0, all with a blank left half
(`Mitm.ofTables 4 2 2 2 [0, 1, 1, 1] [0, 1, 0, 1] 4912`, the right class remembering the first
symbol). `D` on a blank with `1 …` to its right is not a walker, but no left move produces it
(`C` on 0 writes the 0 that `D` then reads), so the variant's `hwalk` would carry the symbol
the entering move wrote.

### 2.2. #62 decided by a language with two repeated blocks [Lean]

`Decidability.M4N2.Heavy.H62.decided` decides code 836,986,310 from
every state on any finite tape. The modules are under
`lean/Decidability/M4N2/Heavy/H62/`. Build with `lake build HeavyBatch`
in `lean/`. The theorem and the executable decider use only `propext`
and `Quot.sound`.

**One recursion.** In `Scan.lean`, write `F(w) = q x` for the excursion
entering in D and returning one cell left in q, leaving `1x` if q is
A or C and `0x` if q is D. B on 0 returns with that 0 changed to a 1.
B on `1w` leaves `01x` if `F(w) = q x`. The rules of F are
proved on actual configurations by `F.sound` in `Tape.lean`.

| Input | Condition | Result |
|---|---|---|
| empty, 0, 1 | | D 1, D 1, A 1 respectively |
| `00w`, `10w` | | D `1w`, A `1w` respectively |
| `01w` | `F(w) = A x` | C `01x` |
| `01w` | `F(w) = C x` or `D x` | D `11x` |
| `11w` | `F(w) = C x` or `D x` | A `11x` |
| `11w` | `F(w) = A x`, `F(01x) = q y` | D `1y` |

If S is stable under both excursions, then whenever `w` belongs to S
and its D excursion leaves `0x`, a B excursion takes that to `1x` in S.
Thus in every case the stripped result x can be used as `1x` in S.
This gives `Stable.more`, stability of the words `iw` with `w` in S and
i arbitrary. In particular the nested call on `01x` in the last row
is allowed because `01x` is the output of B on `1w`. Induction on
length now needs only a stable language containing the empty word.

**Closing the blank.** Let `T(n) = (0111)^n 011`, `L = 01111`,
`Z(0) = ε`, `Z(7) = 0 1^7`, `Z(13) = 0 1^13`. The key laws in
`Blocks.lean` are `F(T(n)) = C T(n)` and

```
F(111 L^(k+1)       T(n)) = D 1 L^k     Z(7)  T(n)
F(111 L^(k+1) Z(7)  T(n)) = D 1 L^k     Z(13) T(n+1)
F(111 L^(k+1) Z(13) T(n)) = D 1 L^(k+4)       T(n+2).
```

All three follow from the same induction. If `F(111z) = D y`, then
`F(111 L z) = D 10111 y` by the last rule, since `F(1 L z) = A 11111 z`
and `F(11111 z) = A 11 y`. The three bases `end0`, `end7`, `end13`
are finite derivations using the train law.

`Orbit.lean` contains 11 individual words, 284 families `p T(n)`, and
51 families `p L^(k+3) Z(j) T(n)`. From the empty word, repeatedly
take each return, generalize the trailing train and any sequence of
at least three L blocks just before one of the three endings, and add
the family to the work list. Split a parameter into zero and successor
if needed to apply a law or exhibit membership of a return. This gives
397 cases for both entries together. Every one has a proof term with
the remaining parameters universally quantified. The language can
overestimate the words reachable from the blank.

To regenerate the module from the repository root, run
`python3 decidability/docket4x2/heavy5/h62.py`. The generator is outside
the proof. Lean checks the derivations, both membership proofs and
exhaustiveness of the cases.

**Going left.** `Decided.lean` inducts directly on the unexamined left
word. D entered from the right has a 0 next to it on the right, which
suffices for the closed set from §2.1. B on 1 replaces it with 0 and
runs D on the right word. This returns by the language argument and
the newly written 0 is easy to cross. Initial D with unrestricted
right word is itself just a D excursion. As a separate check, on all
6,152 choices of state, head and words of lengths 1 to 7, the decider
agreed with a plain 400-step run (2,463 halts, longest halt 72 steps).
