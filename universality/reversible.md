# `(7, 3)` and `(3, 7)` from reversible computation: working notes

Started 2026-12-28, one of four universality lanes (the others: binary tag
systems, machines that don't shuttle, one-edit neighbourhoods of the
near-miss tables). Inputs: [`after-14x2.md`](after-14x2.md),
[`strict-chase.md`](strict-chase.md), [`strict-device.md`](strict-device.md),
[`7x3-variants.md`](7x3-variants.md), [`v37b-mean.md`](v37b-mean.md),
[`13x2.md`](13x2.md) section 7.

The question: the injective systems with a 20 + halt table at `(7, 3)` or
`(3, 7)` (`N1`, `M1`, `N0`, `M0`, `D37`, `V37a`, `V37b`) never forget. Is
that the signature of a reversible universal source (Bennett, Morita) that
compiles into one of them, with halting carried through?

Scripts: [`scripts/reversible/`](scripts/reversible/). Marks: **[ran]**,
**[hand]**, **[open]**, **[dead]**.

## 0. Log

- (start) Read the notes above. Framing in section 1.
- (first probes) Section 2: garbage that passes a carry. A first scan said
  none exists; it only tried shift sets containing the shift 0 of the least
  rotation of each program, and the rescan over every pair finds it in `N1`
  and `M0`, never in `N0`.

## 1. What reversibility buys, and what the weight asks of it **[hand]**

The objection of [`13x2.md`](13x2.md) 7.2 is that the `(13, 2)` proof's
`Device` needs a many-to-one cell rule, and these systems are injective.
Bennett's answer is garbage: a reversible machine computes a many-to-one
function by writing what it would forget somewhere it never reads again. In
a queue system the place is the queue itself. A packet's emission splits
into the packet it hands on and garbage, and only the whole emission has to
determine what was read. So injectivity is no obstacle in itself, as long
as there is somewhere for the garbage to go.

The weight of [`7x3-variants.md`](7x3-variants.md) section 9 says where it
goes and how much there is. In `N1` a read at run `k` changes
`|q| + #1(q)` by `3k − 2` whatever the bit, so every stretch of the queue
at least one period long gains weight `3σ − 2P > 0` per period it covers,
the same for every placement of the data. Three consequences, by hand:

- **Garbage grows geometrically, and everywhere.** It can't be gathered at
  one end: every cell's emission is a contiguous block in place, so the
  garbage a packet emits sits between its own successor and its right
  neighbour's. Any layout of packets above the threshold has the packets
  separated by garbage whose length grows by a fixed factor a pass.
- **The light cone shrinks.** Each cell has exactly one parent, so the
  descendants of a cell are a contiguous block for ever and two blocks
  never merge. With geometric growth, a cell of generation `g` depends on
  a bounded number of cells of generation 0 through its ancestry; the only
  other dependence is the *carry*, the output position mod `P` (section 1
  of `7x3-variants.md`: the phase is a residue of the count of markers to
  the left), which runs left to right through everything and wraps from the
  end of one generation to the start of the next. This is section 10's
  "no interaction at range" for every layout, not only the balanced ones:
  a local, CA-like source (Morita's RPCAs) can't be hosted above the
  threshold, and below it the systems decide themselves.
- **So the carry is the only channel, and it has to cross the garbage.** A
  universal construction on `N1`, `N0` or `M0` has the shape of the parity
  queue (a sequential sweep with a residue as its state), and the garbage
  between two packets is a word, growing without bound, that is read at
  whatever shift the carry from its left gives it, pass after pass. If the
  carry takes two values there, the garbage has to survive every sequence
  of the two shifts, and should pass the carry on unchanged.

`V37b` at mean exactly 2 is the exception: its size map is parabolic
(`7x3-variants.md` section 5), the queue grows linearly, and a balanced,
CA-like layout is not ruled out by weight. Mean 2 is runnable there
(`4P = 2^e`).

## 2. Garbage that passes a carry **[ran]**

Script: [`scripts/reversible/eternal.py`](scripts/reversible/eternal.py)
(`scan_pairs`; `garbage.py` holds the emission helpers).

For a program `ks` and a pair of shifts `E = {a, b}`, a seed `G` is
*transparent garbage* if every word reached from `G` by any sequence of
shifts from `E` (all `2^depth` of them) does not halt, does not vanish,
and the final words are at least twice as long as `G`; *strict* if also
every such word's emission length mod `P` is the same at both shifts, so
the carry leaves it changed by a constant only. Scan: every program up to
`P = 7` with runs `≤ 3`, a dead run, no smaller period and mean above the
threshold, every pair of shifts, seeds up to length 8, depth 7.

First pass (growth test: shortest final word at least `2|G|`):

| system | programs | with transparent garbage | strict |
|---|---:|---:|---:|
| `N1` | 2,699 | 148 | 146 |
| `N0` | 2,756 | 0 | 0 |
| `M0` | 2,236 | 2 | 2 |

Most of those `N1` hits were oscillations (`1 ↔ 01` on a run of one passes
"twice as long" from a seed of length 1). With the growth test raised to
`max(4|G|, 24)` after 8 passes (`rescan_pairs.py`, seeds up to length 7):

| system | with transparent garbage | strict |
|---|---:|---:|
| `N1` | 19 | 8 |
| `N0` | 0 | 0 |
| `M0` | 2 | 2 |

Every `N1` hit has one dead run, seed `0`, and `P = 5` or `7`: for example
`0 1 2 1 2` (mean 6/5, the doubling point) with `E = {1, 3}`, where every one
of the `2^10` shift sequences survives and the word doubles each pass, and
`0 2 2 2 2 2 2` with `E = {1, 3}` (length 25,515 after 9 passes on every
sequence; the zeros avoid phase 0 at both shifts). The `M0` hits are
`0 2 1 1 2 2` with `E = {1, 4}` (seed `0`) and `{2, 5}` (seed `10`), both
`P/2` apart. `N0` lets a carry through growing garbage nowhere in range.

Dead end on the way **[dead, method]**: a first scan (`garbage.py`, chunk
families; `eternal.py` `scan_growing` and `one_switch`) took `E = {0, d}`
for the least rotation only, found nothing, and suggested a "phase lock".
`phaselock.py` then showed single switches being survived, and the
sequence listing for `0 1 2 1 2` showed `{1, 3}` surviving everything while
`0` is entered only after `1 3`. Shift sets have to range over all pairs.

## 3. The carry needs a coset, so `P` composite **[hand, ran]**

A packet's emission is placed at the carry, which the packets to its left
set in the same pass, so the packet doesn't know it (it knows only its own
read shift, last pass's carry). If it can add `δ ≠ 0` to the carry and
the carry it meets can be any value of a set `E`, the garbage downstream
meets `E ∪ (E + δ)`. Along a row of packets the sets grow, and what garbage
has to tolerate is a union of cosets of the subgroup `H` generated by the
packets' `δ`. A garbage word with a zero halts at some shift when the shift
ranges over all of `Z_P` (one dead run is enough), so `H` is proper, and:

- **`P` prime: no packet can change the carry, so packets don't talk.**
  Every `N1` hit of section 2 is at `P = 5` or `7` with a set like `{1, 3}`,
  which is no coset; garbage that tolerates it tolerates no packet that
  moves the carry. On such programs the carry at the garbage is fixed and
  the rows of packets are trees.
- **`P` composite: `E = a + H`, `H = (P/h)Z_P`.** For `h = 2` the carry's
  deviation is one bit and every packet adds its bit mod 2, the prefix
  parity of the parity queue, carried here by the output position.
  Garbage also has to pass the coset structure on: its emission lengths at
  the shifts of `E` must agree mod `P/h`.

`coset.py` scans exactly this (every proper `H`, every coset, seeds up to
length 7, all `|E|^8` sequences, the growth test of section 2):

| system | `P = 4` | `P = 6` |
|---|---:|---:|
| `N1` | 0 / 39 | 0 / 522 |
| `N0` | 0 / 39 | 0 / 541 |
| `M0` | 0 / 27 | 2 / 432 |

(hits / programs, runs `≤ 3`.) The `M0` hits are `0 2 1 1 2 2` with the
cosets `{1, 4}` and `{2, 5}` of `{0, 3}`: a real carry bit through growing
garbage. Its command string would be `P + σ = 14` long, not a power of two,
so the `(7, 3)` register can't run it as it stands.

## 4. Every coset hit is an exact vacuum, and those means don't fit the register **[ran, hand]**

`coset.py` on jobe (5 processes, nice 12; seeds up to length 7, depth 8,
the growth test of section 2), runs `≤ 3` unless noted:

| system | `P = 8` | `P = 9` | `P = 10` | `P = 12`, runs `≤ 2` |
|---|---:|---:|---:|---:|
| `N1` | 0 / 7,200 | 0 / 26,436 | 128 / 98,145, all `σ = 12` | 0 / 39,090 |
| `M0` | 0 / 6,241 | 4 / 23,498, all `σ = 12` | 120 / 88,132, all `σ = 18` | 19 / 18,707, all `σ = 16` |
| `N0` | 0 / 7,291 | 0 / 26,858 | 0 / 98,587 | 7 / 42,795, all `σ = 16` |

(The `M0` hits at `P = 9` use cosets of order 3, `{1, 4, 7}`: the carry is a
trit.) Every hit grows by exactly a whole factor at every shift of its
coset (lengths `5, 10, 20, …, 2560` for `N1` on `0 0 1 2 1 2 0 1 2 3` with
`{1, 6}`), and the ones looked at settle into a periodic word: `M0` on `0 2 1 1 2 2` goes to
`(101)^∞` (zeros on phases 0 and 3, the dead run and its half-period
image), doubling; `N1` on `0 1 2 1 2` to `(10101)^∞`, doubling. An exact
`r`-fold copy pins the mean. Over a stretch of `P` reads with `z` zeros
(`N1`: emission `2σ − z` cells, `σ − z` zeros; `M0`: `2σ − P + z` cells,
`σ − P + z` zeros; `N0`: `σ + P − z` cells, `P − z` zeros), "`r` times the
cells and `r` times the zeros" gives

| system | mean | command string `P + σ` | `r = 2` | `r = 3` |
|---|---|---|---|---|
| `N1` | `r(r+1)/(2r+1)` | `P(r² + 3r + 1)/(2r + 1)` | 6/5 | 12/7 |
| `M0` | `r²/(2r − 1)` | `P(r² + 2r − 1)/(2r − 1)` | 4/3 | 9/5 |
| `N0` | `r²/(r + 1)` | `P(r² + r + 1)/(r + 1)` | 4/3 | 9/4 |

and the hits are exactly at these means (`N1` 6/5 at `P = 10`; `M0` 4/3 at
`P = 6, 9, 12`, 9/5 at `P = 10`; `N0` 4/3 at `P = 12`), and nowhere else in
range. The numerator and denominator of each length
are coprime (`4(r² + 3r + 1) = (2r + 1)(2r + 5) − 1`, and likewise), so
the command string is a power of two only if the numerator is: `r² + 3r + 1`
and `r² + r + 1` are odd and above 1, and `r² + 2r − 1 = (r + 1)² − 2` is a
power of two only at `r = 1`. `r = 1` is the stationary weight of
`7x3-variants.md` section 9, where the systems are finite. So **no
exact vacuum of `N1`, `N0` or `M0` that reproduces itself a whole number of
times can be run by the `(7, 3)` register**, whose command string is `2^e`
long (`8x3.md`).

What this does and doesn't settle. It rules out, for the four `(7, 3)`
tables, a packet construction whose garbage is an exact integer-ratio
vacuum and doesn't know the carry it meets. It leaves garbage that grows at
a ratio that isn't a whole number (`N1` has rational zero densities only
where `4μ² + 1` is a square, `μ = (u − 1/u)/4`, e.g. `u = 7/2`, `μ = 45/56`,
not scanned), garbage that isn't periodic, and protocols in which a region
can predict the carry it will be read at (a region does survive one change
of shift in one direction, `phaselock.py`). None of those has turned up in
the scans, and the scans reach every program up to `P = 10`.

## 5. `V37b` passes the same test, at a mean the register can run **[ran, hand]**

`V37b` in group form: a group `s^a t` at entry `q` emits `t^(q − a) s`, and
a group's phase is the count of `t` before it. An exact `r`-fold vacuum of
groups (`B` groups with `S_B` letters `s` give `rB` groups with `r S_B`)
needs `μ = r + 1/r`, and the `(3, 7)` command string (`1^(q+1) 0` a run) is
`σ + 2P = P(r + 1)²/r` long: a power of two at `r = 1` (mean 2, `4P`) and at
`r = 3` (mean 10/3, `P = 3·2^k`), `r = 7` (mean 50/7, `P = 7·2^k`), and so
on. So unlike the `(7, 3)` systems, `V37b` has vacuum means its register
can run, with `P` composite from `P = 6`.

`v37b_coset.py`: section 3's scan in group form. A region is a word ending
in `t`; the trailing `s` of its emission (the spill into the next group)
go round to its front, which is exact for a periodic vacuum and assumes the
packet on its left spills what the region would. Seeds up to length 6,
depth 7:

| `P` | `σ` | mean | `σ + 2P` | programs (entries `≤ 7`) | coset hits |
|---|---|---|---|---:|---:|
| 6 | 15 | 5/2 (`r = 2`) | 27 | 721 | 15 |
| 6 | 20 | 10/3 (`r = 3`) | 32 | 2,974 | 381 |

Examples at `P = 6, σ = 20`: `1 3 3 1 6 6`, `1 4 4 2 4 5`, `2 2 4 4 4 4`
with cosets `{2, 5}`, `{1, 4}`, `{0, 2, 4}`.

Unlike the `(7, 3)` systems, `V37b` has coset hits at means that are not
whole-factor means: at `P = 6` (seeds up to 5), `σ = 13` none, then
`σ = 14, 16, 17, 18, 19, 21, 22` give 5, 16, 13, 124, 33, 330, 290. Its
garbage grows by exact factors on some programs (`t` counts `3, 9, 27, …,
19683` on `1 3 3 1 6 6`) and is not periodic (a substitution-like word of
mostly `a ∈ {0, 1}`). More points the register can run: `P = 4, σ = 24`
(mean 6, `σ + 2P = 32`): 240 hits over 184 programs; `P = 12, σ = 40`
(mean 10/3, 64), 240 random programs: one with hits (`1 2 6 5 4 2 1 3 5 5 2
4`, cosets `{1, 7}`, `{3, 9}`, `{4, 10}`). The difference is the halt:
`V37b` halts on an inequality (`a > q`), so a word of small `a` is safe
wherever the entries are large, while the `(7, 3)` systems halt on a
placement (a marker on a dead run) that a shift moves. So the `(3, 7)` table `V37b`
can carry a carry bit through growing garbage on programs it can run, which
is the first thing a packet construction needs and the thing the `(7, 3)`
systems lack.
