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

