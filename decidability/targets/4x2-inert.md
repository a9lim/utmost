# (4, 2): inert parts in the `hE` recursive counters, after H6s (2026-12-29)

The inert lane. H6's sibling closed (`4x2-h6s.md`) once a prefix in `(0 | 1 1)*` turned out
inert: it rides through every derivation of the recursion and comes out as another inert word,
and with it stripped the recursion has 12 classes plus one family. The question here is whether
the other recursive counters of the `hE` group have an inert part that makes them finite-state:
M4 `0LA1LB_1RC0LA_1RB0RD_0RB---` (`4x2-m4.md`), M2 `---1LB_0RC1RD_1RB0LC_1LA0LD`
(`4x2-tcounters.md`, `4x2-growth.md`), M1 `---1LB_1RC0LB_0RB0LD_1LA0LD` (`4x2-scounters.md`).

Marks: [ran], [hand], [read], [lean], [open], [dead]. Probes in
`/private/tmp/claude-501/s/108434598446/scratchpad/inert/` (copied to `../docket4x2/inert/` at
the end).

## Collatz watch

Nothing Collatz-like so far.

## M4

### 1. The H6s shape does not transfer directly: the recursions are mirror images [hand]

In H6s the recursion `F` folds over its argument **near end first** and a turn re-calls `F` on
the accumulated state, `F (U ++ [y])`: the callee re-reads the *oldest* processed part (`U`'s
near end) first, and that part is the inert one.

M4's `A` is the other way round: `A(c w)` is computed from `A(w)` (a fold from the **far** end),
and the re-calls `A(1u)` (after `C`) and `A(u)` (after `D`) re-read the *newest* output `u` from
its near end. In the frame picture (`4x2-m4.md` §5) a call's march is near-to-far, and its
"state" at each frame is the tail below the frame, which the frame's sub-call rewrites; what is
re-read is the deep part, and the deep part is where growth happens. So the H6s candidate for an
inert part (the part a re-read sees first) is the near end of `u`, and the H6s argument for why
it would be inert (it is the oldest, already reduced part) does not hold.

### 2. No transparent near prefix but `0^n` [ran]

`transp.py`, `transp2.py`: a near prefix `P` is transparent if `A(P X) = (q', P' u)` whenever
`A(X) = (q, u)` (the deep part of the output is exactly `A(X)`'s). Over every `X` to 12 cells,
only `P = 0^n` qualifies (`A(0w) = psi A(w)`, a state permutation and one written cell). Allowing
5% failures, no `P` of up to 11 cells other than `0^n` passes over `X` to 9 cells. In particular
the shapes the brief suggests fail: `1^(2j) 0 0` (the start of every `C`-continuation's tail)
pushes `j` levels whose climb back re-calls on `A`'s output (`A(1^(2j) 0 0 Y) = Theta^j psi^2 A(Y)`
with `Theta(C, u) = psi A(1u)`, `Theta(D, u) = psi^2 A(u)`), and `1^(2j+1) 0 0` is a wall only for
`j <= 3` (`A(1^9 0 0 Y)` digs into `Y`, as `4x2-m4.md` §6 found).

### 3. No middle segment is invisible to the state [ran]

`mid.py`: no segment `M` of up to 6 cells has `state A(P M W) = state A(P W)` on even 98% of
`P` to 4 cells and `W` to 7 cells.

### 4. The state is not finite-state in the tail [ran]

`mn.py`, `mn2.py` (Myhill-Nerode counts with contexts to 6-7 cells): suffix classes by the state
of `A(x w)` grow 1, 1, 2, 4, 8, 16, 32, 58, 105, 181, 291, 449, 685, 1022, 1434 for `|w| = 0..14`;
prefix classes by growth grow 1, 2, 4, 7, 11, 14, 18, 26, 38, 59, 89 to 10 cells. Neither levels
off. In H6s the same count on raw states would also grow (the inert prefix carries arbitrary
counts); what matters is the count after stripping, and §2-3 find nothing to strip.

**Calibration on H6s** [ran] (`mnh6s.py`, the same count on `docket4x2/h6s/gm.py`'s `F` over
letters `0..2`, observable the dangling unit): prefix classes 1, 3, 7, 9, 10 at 0-4 letters,
already at the size of `4x2-h6s.md` §2's 22-state automaton once its inert prefix is stripped.
M4's prefix count by state (`mn2.py pre 8 13 s`) is 1, 2, 4, 7, 11, 16, 24, 37, 58, 92, 147,
235, 378, 605 at 0-13 cells, growing about 1.6x a cell. If an inert language as regular as
`(0 | 1 1)*` and a finite core decided the state, this count would level off at the core's size.

One-parameter families do level off: `u^n v` for random short `u`, `v` (`famsearch.py`, 300
families, `n < 50`) and `1^a 0 0 1`, `1^a 0 0 1 1`, `1^a 0 0 1^a` (`fam1.py`, `a < 90`) are all
eventually periodic, with transients of up to about 20 (`1^a 0 0 1`: 18 distinct classes, then
period 2 from `a = 18`). So the state may well be regular, but with thresholds near 20 cells and
hundreds of classes or more, nothing like a 12-class table.

### 5. M4 in block form: one recursion on tails [hand, ran]

Writing a result as `(B, k, R)` or `(C, k, R)` for the output `1^k 0 0 1 R` (`k` even for `B`,
odd for `C`) and `(D, R)` for `0 1 R`, M4's recursion is (`alg.py`; equal to
`docket4x2/m4/rec.py` on every word to 16 cells, gliders included):

    A(e) = E      A(0w) = psi A(w)      A(1w) = H(w)
    H(e) = (D, e) H(0w) = (D, w)        H(1w) = Theta(A(w))
    psi(B,k,R) = (C,k+1,R)   psi(C,k,R) = (B,k+1,R)   psi(D,R) = (B,0,R)
    Theta(B,k,R) = (D, 1^k 0 0 1 R)
    Theta(D,R)   = psi^3 H(R)
    Theta(C,k,R) = psi Theta^((k+1)/2) psi^2 H(R)

(`H(w)` is `A(1w)`; `Theta` is what a `1 1` frame does with its sub-call's result.) What it
shows:

- **Every re-read is `H` on the tail `R` of an earlier result**, and tails are suffixes of the
  input with blocks `B(k) = 1^k 0 0 1` put in front (only `Theta(B, ...)` builds them). The
  re-read starts at the tail's near end, at a block just written.
- **Short even blocks are walls, long ones are not.** `H(B(2j) R) = Theta^j (D, 0 1 R)`, which
  for `j = 0..3` is `(D, 01R)`, `(B, 2, 1R)`, `(D, B(2) 1 R)`, `(C, 5, 11R)`: `R` is passed
  through unread. At `j = 4` it is `psi Theta^3 psi^2 Theta(H(R))`, which reads `R`. Odd blocks
  never are: `H(B(2j+1) R) = Theta^(j+1) psi^2 H(R)`. This is `4x2-m4.md` §6's "stops at 9"
  in closed form.
- So the only things passed through unread are tails behind walls, and a wall is consumed as
  soon as anything puts a 1 in front of it (`1 B(k) = B(k+1)` flips its parity). That is the
  opposite of H6s's inert prefix, which comes out of every derivation as another inert word.

### 6. The stretch above the train is not inert either [hand, ran]

While a call is pending, its cells read `0^d 1 0` (`d` = frame minus start: skipped zeros, `C`
steps and `D` steps all leave zeros, the frame's 1, and the cell it zeroed before its
sub-call), and its return state is `rho(d)`: `D` if `d = 0`, `B` if odd, `C` if even. A return
`B` to a level pops it and passes its letter up; `C` or `D` apply `psi` to its letter and start
a new sub-call on the tail. So the near region is a stack word over `{B, C, D}` that is never
re-read, and the tail below the deepest frame is the only part anything reads twice.

`popup.py` (every word of 10 to 18 cells): between consecutive far-end hits, control climbs up
to 7 levels, and the highest frame that continues is anywhere from 2 to 18 cells above the far
end, the whole word at 18 cells (e.g. `110111101111111101`, 7 levels). So the next train event
is sent from arbitrarily high in the stack, and no window of pending frames over the far region
sees all of what it reacts to. [dead, as an inert part]
