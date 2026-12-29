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
- Sections 3 and 4: the carry needs a coset; the coset hits at `(7, 3)` are
  exact vacua at means the register can't run.
- Section 5: `V37b` passes the coset test at register lengths, but the first
  version of its region model was a pass off (the counts it gave are
  withdrawn there). Under the exact model the hits that pass are, all but a
  few, programs with every entry `≥ 2`, where the test passes for a trivial
  reason, an immortal sector (section 6).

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
packets' `δ`. For the `(7, 3)` systems a garbage word with a zero halts at some shift
when the shift ranges over all of `Z_P` (one dead run is enough), so `H`
is proper (checked: with `H = Z_P` included, no hit for `N1`, `M0`, `N0` at
`P = 2` to `10`, runs `≤ 3`, and `P = 12`, runs `≤ 2`; `COSET_WHOLE_ONLY=1`
in `coset.py`, seconds on the Mac **[ran]**), and:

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

`coset.py` scans exactly this (every `H`, every coset, seeds up to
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

## 5. `V37b`: the test passes at register lengths **[ran, hand]**

`V37b` in group form: a group `s^a t` at entry `q` emits `t^(q − a) s`, and
a group's phase is the count of `t` before it. An exact `r`-fold vacuum of
groups (`B` groups with `S_B` letters `s` give `rB` groups with `r S_B`)
needs `μ = r + 1/r`, and the `(3, 7)` command string (`1^(q+1) 0` a run) is
`σ + 2P = P(r + 1)²/r` long: a power of two at `r = 1` (mean 2, `4P`) and at
`r = 3` (mean 10/3, `P = 3·2^k`), `r = 7` (mean 50/7, `P = 7·2^k`), and so
on. So unlike the `(7, 3)` systems, `V37b` has vacuum means its register
can run, from `P = 3` (`2 4 4`, command string `1110 111110 111110`, 16).

`v37b_coset.py`: section 3's scan in group form, `H = Z_P` included, with
two conditions added: the region's group count mod `P/h` never changes along
any descendant (so a row of such regions stays in its coset), and the
region runs exactly as a queue of one region does (its emission's trailing
`s` stay at its end and join the first group of the pass after next;
compared with the letter-level queue of `v37b_wire.run` on 380 random
cases, no disagreement). The first version of this section moved those `s`
to the front of the emission, a pass early, and its counts (381 hits at
`P = 6, σ = 20`, 240 at `P = 4, σ = 24`, hits at most means) were artifacts
of that **[dead, method]**. Exact model, seeds up to 6 letters, depth 7:

| `P` | `σ` | mean | `σ + 2P` | programs | hits | growth of the garbage |
|---|---|---|---|---:|---:|---|
| 3 | 7 … 26 | | 16 at `σ = 10` | entries `≤ 12` | 1, 2, 3, 5, 7, 9, 12, 15 (`σ = 7 … 14`), 22, 27, 30, 30, 22 (`σ = 16 … 26`, even), all `H = Z_3` | |
| 6 | 14 | 7/3 | 26 | 1,470 | 1 | about 1.77 a pass |
| 6 | 15 | 5/2 (`r = 2`) | 27 | 1,791 | 2 | exactly 2 |
| 6 | 16 | 8/3 | 28 | 2,100 | 1 | |
| 6 | 18 | 3 | 30 | 2,649 | 0 | |
| 6 | 20 | 10/3 (`r = 3`) | 32 | 2,974 | 22 | exactly 3 |
| 6 | 21 | 7/2 | 33 | 3,024 | 0 | |
| 6 | 22 | 11/3 | 34 | 2,974 | 15 | about 3.37 |
| 4 | 24 | 6 | 32 | 364 (entries `≤ 12`) | 0 | |
| 12 | 40 | 10/3 | 64 | 400 random | 0 | |

(`P = 6` rows: proper `H` only, entries `≤ 7`.) Examples at `P = 6, σ = 20`:
`2 4 4 3 3 4` and `2 4 2 4 4 4` with `ssst` (cosets `{2, 5}`, `{1, 4}`),
`1 3 6 2 2 6` with `sst`. Non-integer growth exists (`2 2 7 2 4 5`, `σ = 22`,
`t` counts `5, 20, 71, 242, 818, …`, ratio 3.37), so `V37b` has the
loophole section 4 left open for `(7, 3)`, though not at a register length
in this range. The garbage tolerates its neighbours: with the spill from the
left drawn at random from `{0, 1, 2, 3}` each pass, `ssst` on `2 4 4 3 3 4`
and `2 4 2 4 4 4` survives 200 of 200 runs of 9 passes
(`v37b_coset.check_spill`).

Why `V37b` differs from the `(7, 3)` systems: it halts on an inequality
(`a > q`), so a word of small `a` is safe wherever the entries are large,
while the `(7, 3)` systems halt on a placement (a marker on a dead run)
that a shift moves. Section 6 is what that costs.

## 6. Packets on `V37b`, and the immortal sector **[ran, hand]**

Scripts: `v37b_packets.py` (one program), `v37b_census.py` (every hit of a
scan), `v37b_rows.py` (rows of safe packets at the letter level),
`v37b_wire.py` (a writer, garbage, a probe), `v37b_zeros.py` (programs
`0 b 0 b' 0 b''`). A packet is *safe* if it passes `check`; a *writer pair*
is two safe packets with the same group count whose emitted `t` counts
differ by a nonzero element of `H` at every shift alike; a *reader* is a
safe packet whose emission differs between two shifts.

**What turned up [ran].**

- On the `P = 3` hits every safe packet is a reader and there are writer
  pairs: `2 4 4` has 38 safe packets up to three groups (entries `≤ 4`) and
  271 writer pairs; `2 2 3`, `2 3 3`, `2 2 6` likewise.
- The `P = 6` hits `0 b 0 b' 0 b''` with coset `{1, 3, 5}` (five at
  `σ = 20`, register 32: `0 4 0 4 0 12`, `0 4 0 6 0 10`, `0 4 0 8 0 8`,
  `0 4 0 10 0 6`, `0 6 0 6 0 8`) are the `P = 3` program `b/2 b'/2 b''/2`
  on doubled groups **[hand]**: a pair `(a, 0)` read on `b` emits
  `t^(b − a) s s`, which is `a/2` read on `b/2` with `s s` for one `s`. The
  census agrees exactly (`0 4 0 8 0 8`: 38 safe, 271 writer pairs, as `2 4 4`).
- At the letter level (`v37b_rows.py`, true spill between packets), on
  `0 4 0 8 0 8`: rows of 2 to 8 safe packets started in the coset survive 8
  passes 150 times of 150; the same rows started off the coset halt 150 of
  150; random rows in the coset halt 138 of 150. So the coset is real in the
  full dynamics, and the carry is a working phase signal.
- The 22 hits at `P = 6, σ = 20` (entries `≤ 7`) have no writer pair among
  three-group packets (entries `≤ 5`): on `2 4 4 3 3 4` and `2 4 2 4 4 4`
  every safe packet is transparent (the same `δ` at both shifts, and the
  same `Σ a` on all of them, a vacuum again), and the seven with an entry
  `1` (`1 3 6 2 2 6`, `1 5 4 2 4 4`, …) have at most 3 safe packets. The
  writers found are on the `P = 3` programs with every entry `≥ 2` and
  their doubled forms.

**Why: the immortal sector [hand].** Say every entry is `≥ 2`.

1. Words whose groups all have `a ≤ 1` stay so, at every phase: `a < q`, so
   each group emits at least one `t`, and a `t` of the emission has at most
   the one `s` that closed the block before it. Nothing in this sector ever
   halts, and its garbage passes every coset test.
2. Call a group with `a ≥ 2` an excitation. After the first pass, a group
   has `a = 1 + L`, `L` the number of blocks right before it that emitted
   `s` alone, and such a block needs `a = q ≥ 2`, an excitation. Disjoint
   runs give distinct groups, so the number of excitations never grows, nor
   does their mass `Σ (a − 1)`.
3. A lone excitation has `a = 2` and stays so: it survives on `q = 2`,
   is absorbed on `q ≥ 3`, never halts. A halt needs `a > q ≥ 2`, so two
   excitations merging: from `n` excitations, at most `n − 1` halting-capable
   events ever.

Random words, 40 passes (`v37b_wire.run`): `2 4 4`, `2 3 5`, `3 3 4` halt
after the first pass in 2, 1 and 0 of about 200 runs that got past it; with
an entry `0` or `1` (`1 4 5`, `0 5 5`, `1 3 3 1 6 6`) in 59, 83 and 73.

So on the programs where the coset test passes richly, the medium is
immortal and the halt is a collision of finitely many particles. The
medium itself is a growing substitution with a full carry (a group `a ≤ 1`
read on `q` becomes the block `1 0^(q − a − 1)` of `a` values; a 1 shortens
the block and shifts every phase after it), which is the `β`-form of
`strict-chase.md` section 4. A universal construction there would have to
compute in the medium and halt by a collision, a shape no proof of the
project's has.

**Open.**

- Programs with an entry `0` or `1` and garbage that passes, beyond
  `P = 6`: the halt is live there and the census found no writer in range
  (three-group packets). Registers 64 at `P = 6` (`σ = 52`), `P = 8`
  (`σ = 48`), `P = 12` (`σ = 40`) are the next places; the `P = 12`
  sample was 400 programs with entries `≤ 7`.
- The medium of the immortal sector as a computer: a lagged prefix-sum
  system over `Z_P` on a word that triples (`r = 3`). Whether it is
  universal as a non-halting system, and whether two excitations can be
  steered to merge exactly when a computation ends.
- The non-integer growth of `σ = 22` at `P = 6` (ratio 3.37) at a register
  length.
