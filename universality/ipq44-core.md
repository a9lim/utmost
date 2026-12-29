# IPQ44's open core: universal, decidable, or Collatz-hard?

Started 2026-12-28. Lane: settle (or narrow) whether the integrating parity
queue that every register-driven `(4, 4)` table runs
([`4x4-design.md`](4x4-design.md) section 2) is universal or has a decidable
halting problem. Background and the decided part: [`4x4-3x5.md`](4x4-3x5.md)
sections 0 to 6. Scripts: [`scripts/ipq44/`](scripts/ipq44/) (and the older
[`scripts/lab44/`](scripts/lab44/)).

Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

    IPQ44 = 1LB1LA2LB3LA_2RC2LB1LA3LD_0LA1RC2RC3RC_---3RC3RC3LD
    push    q <- T q ++ tok pi,  pi = parity q,  tok 0 = [0, 1], tok 1 = [1]
    delete  q <- q.tail, halt on []
    program: any cyclic word over {P, D} of length 2^K

## Summary (end of lane)

No cell moves, and the register route at `(4, 4)` now looks like a dead end
for universality, held open only by a Collatz-type barrier on the
decidability side. In order:

1. **An exact restatement (sections 1, 2) [ran].** A queue of length `n` at
   phase `phi` is, up to cells that never affect anything, the word `w` of
   the reads its next `n` commands will make: every word occurs, each for
   exactly `2^(deletes in the window)` queues, and the future depends on
   `(phi, n, w)` alone. After those `n` commands the length is exactly
   `3p - |w|` (`p` pushes in the window), no halt happens inside a window,
   and a halt is a window with no push. So the system is a self-describing
   tag system whose turnover map `n -> 3 p(phi, n) - |w|` multiplies the
   length by about `(3 - mu) P / 2^K`, `mu` the window's read density: a
   Collatz-shaped map, with the window playing the role of the digits.
2. **No mechanism for universality (sections 3, 5) [ran].** Determined
   windows are binomial, nearly uncorrelated from one turnover to the next,
   with no missing 12-factors and normal run lengths, and one flipped read
   changes half the next window (0.48 to 0.53) for all 26 programs tried,
   random and block-structured. The cause is structural: a read fixes the
   next particle's depth to within one, so a flip dislocates the whole
   younger part of the queue against the older. A defect on a fixed point,
   a two-pattern window and four 2-automatic windows all turn random in one
   turnover, and so do balanced `01 <-> 10` swaps, which keep the length
   (section 6). The cells a window doesn't see are erased in one turnover,
   so they can't hold state either. A compile would need windows that the next window transforms
   in a controlled way, and none exist outside the periodic ones.
3. **The periodic windows are solved (section 4) [ran].** Each pattern has
   a rational fixed series and its persistence is a finite residue check
   (`rigid.py`). That accounts for the long fixed points (period 217 for
   `PPPDDDDD`) and for the all-ones rays (every program fixes
   `1/(1+z+z^2)`, which reads `[n = 1 mod 3]`). At length 16 no growing
   pattern persists and no draining pattern runs all the way down in any
   program; at length 32 (sampled) the same, apart from the all-ones ray
   of programs whose push gaps are all `1 mod 3`. A broken pattern turns
   random rather than into another pattern, so there is no exact
   residue-class map hiding in them (no Collatz-like machine in the
   project's strict sense, which `(4, 4)`, a `C` cell, would not need
   anyway). A periodic motif can't grow under any program at all: proved
   here by hand for all-zero reads, and in general by a degree argument and
   an exhaustive motif search from the second read (section 6).
4. **Decidability reduces to two "no exceptional orbit" statements [hand,
   open].** A bounded orbit halts or cycles, so: a draining program
   (`2.5 P < 2^K`) is decided by simulation if no orbit is unbounded, and a
   growing one by a finite list plus its periodic rays if no aperiodic
   window halts beyond some length. Both say a pseudo-random multiplicative
   walk has no orbit that keeps beating its drift, which is the shape of
   the open Collatz questions; nothing here proves either, and the hash
   behaviour of point 2 leaves no handle for an identity or potential.
   Under the random model both hold (the first free window buys an
   excursion of about `n (2P - D) / 2^K`, after which every determined
   window costs its own improbability).

So: universality very unlikely (no signal survives a turnover; a second
read from Gemini, given all of this, put it at 85/15 against), decidability
likely but behind a Collatz-type barrier. The system is a linear filter
clocked by its own output, the construction stream ciphers use to look
random, which is why nothing structured survives in it. The fat halting sets are fat
because a draining program's chaotic run lands on a short halt with
positive probability, not because of any ray (none at length 16), and the
flat residuals seen earlier were invisible cells (section 5).

## Log

### 1. The read as a function of the history [ran]

From the particle form (`4x4-3x5.md` 1c, 3), with `h_0, h_1, ...` the reads
so far, newest first, and `n` the length when the push reads:

    pi = #{k >= 0 : m_k >= 0 and (k + h_k) & m_k = 0}  mod 2,
    m_k = n - 1 - 3k + (h_0 + ... + h_(k-1))

(particle `k` is the one made `k` pushes ago; `m_k` its depth, `k + h_k`
its clock; `m_k` falls by 2 or 3 per step, so the live ones are a prefix).
Checked against the list form from the empty queue, 400 random programs of
length 2 to 32, 12 periods (`scripts/ipq44/sim.py`). The program only
enters through `n`.

### 2. A queue is a word of future reads [ran]

Two exact facts (`scripts/ipq44/turnover.py`, and an exhaustive check over
every queue of length up to 11 on 200 random programs and phases):

- **Seeds.** At phase `phi`, the initial cell at front index `i` is a
  particle `(i, 0)`, lit at command `k` (`t` pushes before it) iff
  `(i - k) & t = 0` and alive iff `i >= k`. So the read of the push at
  command `k` contains `q_k` with coefficient 1 and otherwise only cells
  behind it: the map from queues to the word `w` of reads of the pushes
  among the next `n` commands is triangular with unit diagonal. **Every
  word `w` is the window of exactly `2^(deletes in the window)` queues, and
  the whole future depends only on `(phi, n, w)`.** The other cells (the
  ones at delete positions) are invisible: they never change a read.
- **Turnover.** From any command `s` with length `n_s`, the length at
  command `s + n_s` is `3p - |w|`, `p` the number of pushes in the window
  and `|w|` its number of 1-reads (each push adds `2 - pi`, each delete
  takes one, and `n_s = p + d`). No halt can happen inside a window (the
  length falls at most one per command), so the chain of turnovers
  `s_(i+1) = s_i + n_(s_i)` from the start passes through every halt, and a
  halt is a window with no push followed by a delete.

So IPQ44's system is a self-describing tag system: the state is a queue of
future reads, a push consumes the front read and the queue's far end grows
by `3 - pi` commands whose reads are fixed by the formula of section 1 (a
global Pascal sum over the window), and per turnover

    n_(i+1) = 3 p(phi_i, n_i) - |w_i|,   p(phi, n) = n P / 2^K + O(1).

That is a Collatz-shaped map: the length is multiplied each turnover by
about `(3 - mu_i) P / 2^K`, `mu_i` the window's read density, and random
reads (`mu = 1/2`) make `log n` a random walk with drift
`log(2.5 P / 2^K)`. The draining end (`2.5 P < 2^K`) contracts by a factor
per turnover and reaches short lengths in `O(log n)` turnovers, which is
the linear drain of `4x4-3x5.md` 2 seen per turnover. The first window is
free (any `w`), so a queue of length `n` can always grow by about
`n (2P - D) / 2^K` in its first turnover (greedy all-zero seeds,
`greedy.py`: `n/8` for `P = 6, D = 10`); what is in question is the later
windows, which are determined.

### 3. One defect scrambles the next window; nothing structured survives [ran]

Probes of whether anything could carry a signal (`defect.py`, `mixed.py`,
`autowin.py`, `chain.py`, seconds each):

- **Random windows stay random.** A chain from an all-zero seed of length
  2000 under `DDDDDDDPDPDPDPPP`: after the free first window every window
  reads like coin flips (`mu` 0.47 to 0.53 while `p` is in the hundreds),
  and `n` contracts by about 0.94 a turnover, the `2.5 P / 2^K` of a random
  read.
- **One flipped read on a fixed point.** `PPPDDDDD`'s fixed point at
  `n = 304` (window `(100)^38`): flipping any one of its 114 reads (front,
  middle, back) makes the next window differ from the background in 44 to 55
  places, i.e. random. The reason is structural: a read decides the next
  particle's depth to within one, so a flipped read moves every later
  particle one row relative to every earlier one, and every later read sums
  over both groups. A defect is a dislocation of the whole younger part of
  the queue, not a local object, so there are no gliders on a periodic
  background.
- **Two patterns.** `(100)^a (010)^b` at `n = 302`: the next window is
  `100` with one phase slip (a localized defect), and the one after is
  periodic up to the slip and random behind it.
- **Automatic windows** (Thue-Morse, period doubling, Fibonacci, a
  Sierpinski row) of 1,123 and 1,221 reads: 10-factor counts 11 to 28 in
  the seed, 591 to 803 in the next window, the same as a random seed. So no
  2-automatic family is closed either.

### 4. Periodic windows: all of them analysed exactly [ran]

The only configurations with a predictable future that turned up are the
periodic ones, and those are finite-state. For a program with `P` pushes
and a pattern `rho` (one read per push, repeated every period), the period
map in back coordinates is `W -> A + z^e W / (1+z)^P`, `e = 3P - |rho|`,
with a unique fixed series `S_rho = A (1+z)^P / ((1+z)^P + z^e)`. A queue
`trunc(S_rho, n)` follows `rho` while at each push `i` the coefficient
`[z^(len-1)] S_i / (1+z)` equals `rho_i`; the length moves by
`g = 2P - |rho| - D` a period, so the conditions are periodic in the period
count, and whether `rho` persists for ever (`g >= 0`) or all the way down
(`g < 0`, a halting ray) is a finite check (`rigid.py`, exact, with the
order of `z` modulo the reduced denominators; `rigid_survey.py`, a probe
over 600 periods and 200 to 400 start lengths).

- `PPPDDDDD`, balanced: period 217, 28 good residues for each of `100`,
  `010`, `001`, as in `4x4-3x5.md` 6a. No growing or draining pattern
  persists.
- `(PD)^12 P D^7`, all ones: period 3, `n = 1 mod 3`, the ray of
  `4x4-3x5.md` 6c. (Every program fixes `S_1 = 1/(1+z+z^2)` under reads of
  1; its read at length `n` is `[n = 1 mod 3]`, so the all-ones ray exists
  exactly when every gap between pushes is `1 mod 3` deletes.)
- **Every program of length 16** (504 classes with 6 pushes, 715 with 7):
  no growing pattern persists (3,528 and 70,785 patterns tested) and no
  draining pattern persists down (21,168 and 5,720). Balanced patterns
  persist in 7,458 of 7,560 and 10,895 of 15,015 (long fixed points are
  everywhere, and unstable, `4x4-3x5.md` 4).

So at length 16 the 47 fat halting sets contain no ray: they are fat
because a draining program's chaotic run lands, with positive probability,
on one of its short halting configurations.

### 5. The window map is a hash, for every program tried [ran]

`randomness.py`, `avalanche.py` (a minute in all):

- **Densities.** Over 210 to 280 determined windows each (chains from
  random seeds of length 400 to 600, under `DDDDDDDPDPDPDPPP`, `PPDDPDDD`
  and `(PD)^12 P D^7`), the z-score of `|w|` against `Binomial(p, 1/2)` has
  mean 0.01, 0.17, -0.04 and standard deviation 1.08, 0.90, 1.03; the
  lag-1 correlation of consecutive window densities is -0.05, -0.15, -0.03.
  Coin flips, slightly anti-correlated.
- **Avalanche.** One flipped read of a random window changes 0.476 to
  0.528 of the next window, for 18 random programs of length 16, 32 and 64
  across the open range and 8 block-structured ones (`P^6 D^10`,
  `P^12 D^20`, `(PDD)^9 PDDDD`, `(PPDDD)^6 PD`, ...), windows of 240
  commands.

So the turnover map behaves like a random function of the window for
every program, structured or not: there is no program under which windows
carry data that the next window transforms in a controlled way, which is
what a compile of a known system would need. The only exceptions are the
periodic windows of section 4, whose futures are finite-state.

- **Length 32, sampled** (`rigid32.py`, a probe over 120 periods and 60
  start lengths): no growing pattern persists in 301 random programs with
  11 pushes or 16 with 12 (4,784 patterns), and no draining pattern
  persists down in 201 with 15 pushes, 11 with 14, or 6 random ones with
  13 (16,660 patterns in all); the control `(PD)^12 P D^7` shows its
  all-ones ray (`n = 1 mod 3`). Periodic rays need special programs, and
  periodic divergence turned up nowhere.
- **No local constraint in determined windows** (`runs.py`, `runs2.py`):
  no 12-factor is missing from 75,000 to 85,000 determined reads, and the
  tail of the longest run of zeros per window matches random words of the
  same lengths (600 windows: runs of 12 or more in 7 determined, 4 random).
  So nothing like "no long run of 0 reads" is there to bound growth.

- **The flat residuals of `4x4-3x5.md` 6 are the invisible cells.** Under
  `DDDDDDDPDPDPDPPP` at phase 0 a queue of length 13 has 3 visible cells
  (the pushes at commands 7, 9, 11; 5 at length 15), so membership in the
  halting set depends on 3 to 5 bits and the length, whatever the other
  cells hold, which is why it "does not depend on the first six cells" and
  why the residual counts stayed flat. It is not evidence of a regular
  halting set; in window coordinates the fat sets look like preimages of a
  hash.

### 6. A second read (Gemini, thread `ipq44-core`) and what was re-checked

Given sections 1 to 5 as a brief, `neon` pushed on both halves and leaned
about 85/15 against universality (up from 60/40 before this lane). Its
points, with what was re-run here:

- **Invisible cells are erased in one turnover [ran here].** Every initial
  cell sits at back-degree at least `n'` after the window, so all `2^d`
  queues with the same window give the *same* queue after it (5,843
  windows on 150 random programs, no exception). So `(phi, n, w)` fixes not
  only the future reads but the next queue itself.
- **Balanced defects [ran here; idea from Gemini].** Swapping an adjacent
  `01 <-> 10` keeps `|w|` and `n'`, so it avoids the dislocation of a single
  flip, and the difference of the two series is exactly `z/(1+z)^2`,
  independent of the background; inside a push block it is unlit while its
  clock is a binary submask of a constant, so with Lucas-friendly block
  lengths it can pass unseen. It still does not make a glider: either it
  dies unread (an exact zero) or it avalanches at its first lit read. Here:
  on `PPPDDDDD`'s fixed point (20 swaps) the next window changed in 0.36 to
  0.57 of its reads, none zero; on `DDDDDDDPDPDPDPPP` and `P^12 D^20` (30
  each) median 0.45 and 0.43, with 1 and 2 exact zeros. Gemini saw the same
  split on seven `K = 8, 9` power-of-two block programs (`P^96 D^160`,
  `(P^16 D^24)^6 P^16`, `P^64 D^64 P^32 D^96`, ...), single-flip avalanche
  0.46 to 0.51 there.
- **No growing periodic motif, for any program [read; the `0^m` case
  re-derived here by hand].** For a motif `rho` of `m` reads with any
  deletes between pushes, `U_i = S_i/(1+z)` is purely periodic of period
  `L` with `U_i[L-1] = U_i[L-2] = 0`, which walls off upward crossings of
  multiples of `L`; a growing motif exists iff a greedy walk from `[]`
  climbs past `L`. For `0^m` (`U = 1110100`, reads 0 only at `n = 4, 6, 0
  mod 7`): from a push height in `{4, 6, 7}` a 0-push lands on `6, 8, 9`,
  and reaching height 11 needs a push from 9 or 10, which read 1, so the
  all-zero motif can never grow, under any program. Gemini's exhaustive
  check of all motifs with `m <= 8` (8 with `L > 2^17` skipped) and 1,800+
  random longer ones found no climbing motif, which matches the surveys of
  section 4. Draining rays meet no such wall (deletes jump down), and exist
  when `L` divides the drop.
- **The entropy horizon [ran here in part].** A seed of `p` reads can buy
  low-density windows for about `1 / (1 - H(mu_b))` turnovers (12 for
  `P = 6, D = 10`; 84 when `P / 2^K = 0.39`), and exhaustive seeds do reach
  determined windows with no 1 at all (`second.py` here at `n` 20 to 34;
  Gemini: `|w'| = 0` and 529 seeds growing on both turnovers 2 and 3 at
  `n = 40`). So no bound on one determined window, and no potential over a
  short horizon, can exclude divergence: a proof would have to span more
  than that many turnovers or find a global algebraic obstruction.
- **No drift-neutral program:** `2.5 P = 2^K` has no integer solution, so
  every program drains or grows under random reads.
- **Literature [read, as Gemini reported it].** No precedent for this
  exact system. Closest: clock-controlled and self-shrinking LFSRs
  (Coppersmith, Krawczyk and Mansour, CRYPTO 1993; Meier and Staffelbach,
  EUROCRYPT 1994; Fuster-Sabater and de la Guia-Martinez,
  <https://arxiv.org/abs/1005.2280>), where a linear core with
  data-dependent clocking is exactly what makes a stream cipher look
  random; meta-automatic sequences (Campbell and Cloitre,
  <https://arxiv.org/abs/2602.23395>); De Mol, "Tag systems and
  Collatz-like functions", TCS 390 (2008). The stream-cipher analogy fits
  section 5: the system is a linear filter (Pascal mod 2) clocked by its
  own output, and its hash behaviour is the designed property of that
  class of generators.

