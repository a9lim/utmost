# #18, #19, #33: wall lemmas over the words with no `00` (heavy8 lane, 2026-12-29)

The three holes of `4x2-steppot.md` §8.5 and §9 whose excursions read the region as a
lazy-Fibonacci numeral. All three have their frontier on the left; the tools reflect them
(`../docket4x2/fib/fx.py`), so the region is right of the wall (cell 0) and an excursion starts on
cell 1.

| hole | table | reflected |
|---|---|---|
| #18 | `---1LB_1RC0LB_0RB0LD_1LA1LD` | `---1RB_1LC0RB_0LB0RD_1RA1RD` |
| #19 | `---1LB_1RC0LB_0RB0LD_1LA0LD` | `---1RB_1LC0RB_0LB0RD_1RA0RD` |
| #33 | `---1LB_1LA1LC_1RD0LC_0RC0LA` | `---1RB_1RA1RC_1LD0RC_0LC0RA` |

Tools: `../docket4x2/fib/` (`fx.py` the library, `span.py`, `trace.py`, `rec18.py`).

## 1. First readings [ran, hand]

- **The counter is lazy Fibonacci.** Weights `1, 2, 3, 5, 8, …` on cells `1, 2, 3, …`; the words
  with no `00` (up to trailing blanks) are exactly the lazy representations, one per number. On
  #18 and #19 `E_B` (on #33 `E_C`) is the successor: `1^k 0 v ↦ alt_k 1 v`, the swept 1s coming
  back alternating (`…0101 0`, the cell next to the new 1 a 0). From blank the region runs
  through every number in order. Every other excursion that comes back also raises the value.
- **The exit state is the result's first cell** (#18, #19: exits are `B0 → 1LC` and `C0 → 0LB`, so
  `C` leaves a 1 behind and `B` a 0). That makes #18's excursions a recursion on lists with no
  flag (`rec18.py`, exact against the machine on every no-`00` word to 14 cells, all three entry
  states):
  - `inc(0v) = 1v`, `inc(1v) = (¬h) :: u` for `u = inc(v)`, `h` its head (`E_B`);
  - `E_A(0v)` halts, `E_A(1v) = G(inc v)`;
  - `E_D(0v) = G(E_A v)`, `E_D(1v) = G(E_D v)`;
  - `G(u) = (¬h') :: u'` with `u' = inc(u)` (`= 1 :: tail u`) when `u` starts with 0 and
    `u' = E_D(u)` when it starts with 1.
  The one call that no length measure takes is `E_D(u)` on a result `u` starting with 1.
- **"Grows by at most 2" breaks at 16 cells** on #18: `E_D(0101101111101011) =
  1011101111011010101` (3 cells longer). On #33 the growth is 5 already at 12-13 cells and the
  overshoot 13 at 14 cells (`span.py 33 14`). Every exit word to 16 (#18) and 14 (#19, #33) cells
  has no `00`.
- Steps per excursion are linear in the word (#18: at most 247-265 at 16 cells).

## 2. #18: every excursion, on every word, halts or comes back [hand, ran]

Found by neon (gaslamp consult, 2026-12-29) and re-derived case by case here. The recursion of §1
holds on **every** binary word (`00` allowed: `rec.py`, all 24,573 excursions to 12 cells, also
for #19 and #33), and so does termination, so the Lean can take H44's route
(`Heavy/Wall.lean`, `hret_of_exc`) with no region language.

Unrolled: `E_D(1^k x) = G^k(E_D x)` for `x` starting with a 0, and `E_D(1^k 0 1^{k2} x2) =
G^{k+2}(inc(1^{k2-1} x2))` (`E_D(1^k 0 0 …)` and `E_D(1^k)` halt). `G^m(0t) = 0 1^m t`, and
`inc(1^{2j} x) = (10)^j 1 x'`, `inc(1^{2j+1} x) = 0 (10)^j 1 x'` (`x'` the cells after `x`'s 0).

- **Case 1, `k2` even** (`2j+2`): `E_D = 0 1^{k+2} (10)^j 1 x2'`, no call. Same length, or one
  more when `x2` is blank.
- **Case 2, `k2` odd** (`2j+1`): `z0 = (10)^j 1 x2'` is shorter than the word by `m = k+2`;
  `E_D = G^{m-1}(flip y1)` with `y1 = E_D(z0)`. Blank `x2'`: `z0 = (10)^j 1`, which halts
  (**Lemma 0**: `E_D(1^c 0 (10)^j 1)` halts, by induction on `j`).

**A(N)**: for a word `w = 1^k x` (`k ≥ 1`) of at most `N` cells, `E_D(w)` halts or returns `r`
with `|r| ≤ |w| + 2` and `r` either `1011110…` or `0 1^a x1` (`a ≥ 3`, `x1` blank or starting
with a 0) with (`a = 3` → `x1 = 011110…`) and (`x1` blank → `|r| ≤ |w| + 1`); moreover
(`r` starts with 0 and `|r| = |w| + 2`) → `r = 0 1^{k+2} 011110…`, and (`w = 1010…`, `r` starts
with 0) → `r = 0111011110…`. With `m ≥ 3` the chain `G^{m-1}(flip y1)` collapses:

- `y1 = 1011110 S`: `r = 0 1^m 011110 S`.
- `y1 = 0 1^a x1`, `a` even: a fixed-prefix loop, `G^i(1 :: y1) = 1011110 1^{i-1} (10)^{(a-4)/2}
  1 x1'`, no further call: `r = 1011110 1^{m-2} …`.
- `a = 3`: `1 :: y1 = K ++ W`, `K = 10111011110`, which halts (B).
- `a ≥ 5` odd: `E_D(1 0 1^a x1) = G^3(z1)`, `z1 = (10)^{(a-1)/2} 1 x1'` (starting `1010`,
  shorter than `w`); whatever `E_D(z1)` does, the chain reaches `E_D(K ++ S)` and halts.

**B**: `E_D(K ++ S)` halts for every `S`. It unrolls to `v = E_D(10101 ++ S) = G^3(11 ++ S)`;
`v` halts, or is `0111011110 S'` (halts by B on the shorter `S'`), or is `1011110 T` with
`E_D(K ++ S)` halting if `E_D(K ++ T)` does, `|T| ≤ |S|`. When `|T| = |S|`, `E_D(11 ++ S)` grew by
2, so it is `0 1^{c+4} 011110 W` with `c` the leading 1s of `S`, even, and `T = 1 (10)^{c/2} 1^5 0
W`: `c = 0` gives `1^6 0…`, `c ≥ 4` gives `11010…`, `c = 2` gives `Hh ++ W` with `Hh =
110111110`. And `E_D(10101 ++ Hh ++ W)` is `1011110 ++ Hh ++ T(W)` whenever `E_D(10101 ++ W) =
1011110 ++ T(W)`, and halts otherwise. So with `S = Hh^i ++ S0` (`S0` not starting with `Hh`),
`4|S0| + rank(S0)` falls (rank 3: `c` 0 or odd; 2: `c ≥ 4` even; 1: `c = 2`), which closes B at
each length without counting steps (neon's version inducts on the derivation).

A and B go together by strong induction on length (B at `|S| + 6 = N` uses A below `N`; A uses B
below). Checked (`chk18.py`): A's claims on every word starting with 1 to 19 cells (58,879
returning calls) and B for every `S` to 15 cells. `E_A(1v) = G(inc v)` and `E_D(0v) = G(E_A v)`
then end too.

**In Lean** [proved, built]: `lean/Decidability/M4N2/Heavy/H18.lean`, `H18.decided :
MachineDecidedBy (TM.ofCode 4 2 262871386) H18.decider` in `HeavyBatch`, axioms `propext`,
`Quot.sound`; row in `../data/4x2-heavy-proved.tsv`. Two things the formalization changed:

- A's clause for a blank `x1` is `|r| ≤ |w|`, or `|r| = |w| + 1` with `w = 1^k 011` (case 1 with
  `x2` blank). The weaker `|r| ≤ |w| + 1` misses a case of B: `E_D(11 S0) = 0 1^{2q+4}` with
  `S0 = 1^{2q-1} 011` gives `T = 1 (10)^q 1`, as long as `S0`. The measure still falls there
  (rank 3 to rank 1), but only the stronger clause says so.
- B runs over `S = Hh^i ++ S0` with `S0.take 9 ≠ Hh`, by induction on a bound for
  `4|S0| + rank S0`, rank 1 / 2 / 3 for a lead of 2 / even ≥ 4 / otherwise. One lemma
  (`outc`) reads `E_D(10101 W)` off the chain on `11 W`: bad (it, or `0111011110 S1` with
  `K ++ S1` halting), or `1011110 T` with `T` shorter than `W`, or as long with a lower rank or
  starting with `Hh`. Exact-list check of both (`../docket4x2/fib/exact18.py`): every word to 20 cells.
  Python's `trim` hides the first point, since lengths in Lean count trailing blanks.

Neon also notes a Fibonacci conservation law: with cell weights `F_{p+1}` and head terms
`h_B(p) = w_{p+1}`, `h_C = w_p`, `h_A = w_{p+2}`, `h_D = 2 w_{p-1}`, five of the seven
transitions keep `V + h` fixed and only `D0`, `D1` add value. Halting excursions can still run
far past the word (a 66-cell word reaching 9 cells past it).

## 3. #19 and #33: not by #18's argument [neon, checked]

Neon's second consult (thread `fib18`, 2026-12-29), its witnesses spot-checked here on `rec.py`
and `h19.py` (#19's `z46` returns at 51 cells from 46, the stated output; #33's
`EA(w43)` is 52 cells from 43, as stated; #33's pump `EA(P_A U) = Q_A U`,
`EA(P_B U) = Q_B U` holds on five suffixes):

- **#19**: `H(1^{2m} 0 1 v) = 0 1 H(1 1 (01)^{m-1} H(inc v))` is a nested recursion, and the
  outer argument is longer than `z` on returning calls (`+1` at 41 and 46 cells) and halting
  ones (`+3`). Growth `|H z| - |z|` reaches 5 by 46 cells. No `00`-free prefix of 13 cells or
  fewer kills every word, and linear `k`-gram measures fail on long words. Lemma 0 carries over
  (`H((10)^j 1)` halts). Neon's guess, unverified: an induction over `H` unrolled twice, tracking
  `(01)^p` prefixes, rather than raw length.
- **#33**: everything breaks at once. Growth reaches 9 (43 cells), a returning call two levels
  down is longer than the word, and steps grow at least quadratically (7,266 steps on a 59-cell
  word). An exact period-2 pump inside `G^m` adds `11` every two `G`s
  (`G^{2t}(1 Q_B U) = 1 Q_B 1^{2t} U`), so the chain does not collapse the way #18's does.
- Both keep a strict step potential with ratio 1/3 on bounded tapes (no cycling), and a
  Fibonacci conservation law (#19: only `D0` adds value, `D1` removes; #33: `B0`, `B1` add).
  On #19 `H` is no simple function of the lazy-Fibonacci value: returns are sparse (17 of the 70
  smallest words starting with 1), and both grow and add value. Nothing seen looks
  Collatz-like: the pumps and conveyors are exact block identities, not an arithmetic map with
  mixing.
