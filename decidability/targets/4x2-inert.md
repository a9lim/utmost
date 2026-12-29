# (4, 2): inert parts in the `hE` recursive counters, after H6s (2026-12-29)

The inert lane. H6's sibling closed (`4x2-h6s.md`) once a prefix in `(0 | 1 1)*` turned out
inert: it rides through every derivation of the recursion and comes out as another inert word,
and with it stripped the recursion has 12 classes plus one family. The question here is whether
the other recursive counters of the `hE` group have an inert part that makes them finite-state:
M4 `0LA1LB_1RC0LA_1RB0RD_0RB---` (`4x2-m4.md`), M2 `---1LB_0RC1RD_1RB0LC_1LA0LD`
(`4x2-tcounters.md`, `4x2-growth.md`), M1 `---1LB_1RC0LB_0RB0LD_1LA0LD` (`4x2-scounters.md`).

Marks: [ran], [hand], [read], [lean], [open], [dead]. Probes in `../docket4x2/inert/` (Python,
seconds each; `a4.py`, `m2.py`, `m1.py` are the three recursions, memoised, run in a thread with
a big stack).

## Where it stands

No closure. None of the three is finite-state modulo an inert part in H6s's sense, and the
reasons differ:

- **M4** has no inert part at all: the only transparent near words are `0^n` (§2), the only
  unread far parts are tails behind short even blocks that the next `1` in front unblocks (§5),
  and the stack of pending frames above the far end is never re-read but sends the next train
  event from anywhere in it (§6). Its return state has 605 prefix classes by 13 cells, growing
  1.6x a cell, against 10 for H6s (§4). §5 is a cleaner form of the recursion, one function
  `H` on tails with blocks `1^k 0 0 1`, checked to 16 cells.
- **M2** has a large inert language (every `0 1^k 0` token and products of them, the sea
  among them) and a syntactic type, so stripping is easy; what stays infinite is escape (§8),
  i.e. which parses run off the far end, the open question of `4x2-growth.md` §5-6.
- **M1** is like M4: only `1^n` is transparent, classes grow (§9).

For the narrow exemption `B:[0]10.*` that ranks M4 (`4x2-narrow-exempt.tsv`): every far-end hit
of a left visit is that configuration (a frame's cell above it is always 0: skipped, zeroed by a
`C` or `D` step, zeroed by the parent frame before the sub-call, or the visit's turning cell),
so its `hE` is "finitely many hits", the same obligation as the frontier exemption's, as the
h6s lane found for its `C:.*1011[0]`.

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

The far end is the other candidate (it is what a re-read reaches last, the oldest part in the
fold from the far end). `farsuf.py`: the 511 far suffixes of up to 9 cells fall into 357 classes
by the state of `A(W S)` over near words `W` to 8 cells and 454 over `W` to 12; the merges left
(`1 ~ 100011011`, `101 ~ 101101101`, ...) keep splitting as `W` grows, so they are suffixes the
short `W` don't reach, not an inert far language.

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

Merging escape and glider into one terminal outcome changes nothing (`mn3.py`: prefix 605 at 13
cells, suffix 1,053 at 14 with 6-cell contexts), so the classes are in `B / C / D` themselves.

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

`popup.py` (every word of 10 to 21 cells): between consecutive far-end hits, control climbs up
to 7 levels at 18 cells and 8 at 21, and the highest frame that continues is anywhere from 2
cells above the far end to the whole word (18 at 18 cells, 21 at 21; e.g.
`01111111101111111101`, 8 levels). So the next train event
is sent from arbitrarily high in the stack, and no window of pending frames over the far region
sees all of what it reacts to. [dead, as an inert part]

### 7. What blocks M4 [hand]

H6s worked because (i) the recursion re-reads its state from the oldest end and that end is
inert, and (ii) with it stripped the callee's result is one of 12 classes. M4 has neither: its
re-reads start at the newest block, the only transparent near words are `0^n` (§2), the only
unread far parts are tails behind walls that the next `1` turns into non-walls (§5), the stack
above is never re-read but the far end's next event comes from anywhere in it (§6), and the
visit's return state has hundreds of Myhill-Nerode classes by 13 cells, growing 1.6x a cell
(§4). Bounded growth (`4x2-m4.md` §2) may still make the state regular, with thresholds near
20 cells (§4), but the table that would carry it is not small, and the depth does not sit in
any part one can strip.

## M2

`m2.py` (the recursion of `4x2-tcounters.md` §7.2, `docket4x2/tcounters/m2F.py` on strings).

### 8. Plenty of transparent prefixes, a trivial type, and the classes in escape [ran]

- **Transparent prefixes** (`transpm2.py`): `F(P x) = (tau(P), pi(P) ++ F(x).word)` on all 1,509
  non-escaping tails to 11 cells, with the type `tau(P)` fixed by `P`, for every token
  `0 1^k 0` and 19 more words to 8 cells (`00100`, `001010`, `010010`, `0000100`, ...), closed
  under concatenation. The sea `(0 1 0)^n` is one of them. So M2, unlike M4, has an inert
  language, and a large one.
- **The type is syntactic** (`m2type.py`): on every word to 20 cells that doesn't escape
  (875,708), `F(x)` is `A` iff `x` starts with an even number of `0 0` tokens before its first
  `0 1^k 0` token or leaf. (Tokens and leaves give `A`, and `F(0 0 x)` has the other type from
  `F(x)`.) So whether a `0 0` nests is read off the word; the parent never needs more of the
  callee than this, and escape.
- **Escape is not finite-state** (`mnm2.py`): suffix classes of the outcome `A / D / E` are
  1, 1, 2, 4, 8, 15, 25, 42, 65, 99, 141, 190, 241, 306, 362, 420 at 0-15 cells (about +58 a
  cell), prefix classes 1, 1, 2, 3, 4, 6, 11, 14, 20, 23, 34, 45, 57, 72 at 0-13. Since the type
  is syntactic, all of that is escape. Leaving out every word with a sea of two units
  (`0100100`) gives 415 at 15 cells (`mnm2b.py`): the sea is inert, and it is not what carries
  the classes.

So stripping the inert part leaves the nested recursion `O(0 0 x) = 0 0 O(strip10 O(x))` (for
`x` of type `A`; `O` the output word) with tokens passed through, and the question a class table
would have to answer finitely is which parses run off the far end, which is §5-§6 of
`4x2-growth.md` again (C3, C3'). Escape ends the visit, so a termination proof can treat it as
"done"; what it can't do is skip the nest arguments' structure, and those are outputs, which
the transparency only passes through.

## M1

`m1.py` (the arithmetic of `4x2-nested.md` §1, memoised, with a repeat check).

### 9. Only `1^n` is transparent, and the classes grow [ran]

- `transpm1.py`: the only near prefixes `P` of up to 7 cells with `D(P x)` ending in `D(x)` over
  every word to 11 cells are `1^n` (`D(2x + 1) = phi D(x)`), as `0^n` for M4.
- `mnm1.py`: classes of the `D` visit's outcome (halt, or the parity of what it leaves, which is
  the return state) are 1, 1, 2, 4, 7, 10, 14, 22, 34, 49, 68, 97, 121, 154, 203, 248 by suffix
  (0-15 cells) and 1, 1, 2, 4, 6, 10, 15, 19, 24, 30, 38, 49, 59, 70, 82 by prefix (0-14).
  Slower than M4, still climbing.
- Families level off fast (`famm1.py`, `fam2m1.py`): 200 random `u^n v` (`n < 40`, contexts to
  6 cells) are all eventually periodic with transients of at most 8, and the two-parameter
  `1^a 0^b 1`, `0^a 1^b 0 1`, `(1 0)^a 0^b 1` (`a, b < 16`) give 7, 12 and 4 classes. So the
  classes come from how blocks combine, not from a counter carried in one block (H6s's
  `2 0^k`), and nothing here is a single parametrized family to tabulate.
