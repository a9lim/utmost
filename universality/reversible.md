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

| system | programs | with transparent garbage | strict |
|---|---:|---:|---:|
| `N1` | 2,699 | 148 | 146 |
| `N0` | 2,756 | 0 | 0 |
| `M0` | 2,236 | 2 | 2 |

So `N0` never lets a carry through growing garbage in this range, and
`N1` does on about one program in twenty. Examples: `N1` on
`0 1 2 1 2` (mean 6/5, the doubling point) with `E = {1, 3}`, seed `0` or
`101`: every one of the `2^10` shift sequences survives and the word grows;
`N1` on `0 0 1 0 3 1` with `E = {2, 5}` (`d = 3 = P/2`); `M0` on
`0 2 1 1 2 2` with `E = {1, 4}` and `{2, 5}` (again `d = P/2`).

Dead end on the way **[dead, method]**: a first scan (`garbage.py`, chunk
families; `eternal.py` `scan_growing` and `one_switch`) took `E = {0, d}`
for the least rotation only, found nothing, and suggested a "phase lock".
`phaselock.py` then showed single switches being survived, and the
sequence listing for `0 1 2 1 2` showed `{1, 3}` surviving everything while
`0` is entered only after `1 3`. Shift sets have to range over all pairs.

Why `d = P/2` matters: with `P` even and the two carries `P/2` apart, the
carry's deviation from nominal is one bit, and every packet adds its bit to
it mod 2. That is the prefix parity of the parity queue, carried here by the
output position.
