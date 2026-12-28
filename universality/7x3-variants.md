# `(7, 3)` and `(3, 7)` from the systems side: working notes

Started 2026-12-28, one of four lanes. Inputs: [`after-14x2.md`](after-14x2.md),
[`strict-chase.md`](strict-chase.md), [`strict-device.md`](strict-device.md),
[`13x2.md`](13x2.md) sections 6 and 7. The question: is one of the systems
that the 20-instruction + halt tables at these cells run universal, or is a
small edit of one of those tables a known universal system?

Marks as in those notes: **[ran]**, **[hand]**, **[open]**, **[dead]**.

## 0. Log

- (start) Read the notes above and the esolangs Genera Tag page.

## 1. One form for the four normalizing tables **[hand]**

Every bit read at a run `k` emits a *base* word, and the *marker* bit emits
one `0` more in front of it:

| table | base at `k` | marker | halts on |
|---|---|---|---|
| `N0` | `1^k` | `1` | marker at `k = 0` |
| `M1` | `1^k` | `0` | marker at `k = 0` |
| `N1` | `1 (0 1)^(k-1)` | `1` | non-marker at `k = 0` |
| `M0` | `1 (0 1)^(k-1)` | `0` | non-marker at `k = 0` |

(For the grill base the marker at `k = 0` emits `0 · 1(01)^(-1)`, the empty
word.) So the output of a pass is the program text written out (in unary or
as grills), with a `0` put in front of the text of each run that read a
marker. The data is only where those `0`s go.

**The phase is a residue of a count.** In `N1`, bit `n` of the stream
emits at stream position `L0 + 2F(n) − Z(n)`, with `F` the prefix sum of the
runs and `Z(n)` the number of zeros before bit `n`. So the next pass reads
the emission of bit `n` at a program offset that depends on `Z(n) mod P`;
its parity is the parity of the zeros so far, the quantity the parity queue
writes into its token types. `N1` keeps it as a phase and forgets nothing.

## 2. Bench **[ran]**

[`scripts/7x3var/systems.py`](scripts/7x3var/systems.py): the four
normalizing systems run by runs, in the form of section 1, checked against
`strict.py`'s `Norm` (the reference the tables were run against) on 166,719
runs, every queue equal. [`scripts/7x3var/v37b.py`](scripts/7x3var/v37b.py):
`V37b` at the command level (its gate table) and in *group form*, checked
on 3,000 random programs and queues (498 to the limit, 2,307 halts, all
equal).

## 3. `V37b` in group form **[ran]**

Read the queue as groups `s^a t`. A run of `j` ones takes one group and
appends `t^(q − a) s`, `q = j − 1`; `a > q` is the halt. So every `t` takes
one program entry and every `s` takes one `1` from the run of the next `t`.
(This is the form of strict-chase section 4 read the other way round: the
output's `t`-runs between `s` are `q − a`, the next input's `s`-runs between
`t` are its `a`.) Call `α` the `s`-runs between `t`s and `β` the `t`-runs
between `s`s of a word; then a pass is

    α'  =  T(q − α),        T = α ∘ β⁻¹ (the conjugate composition),

injective because both steps are. In marks: every input position `i`
produces one mark at `Q(i) − (marks before i)`, `Q` the prefix sum of `q`;
coinciding marks are the carries. The vacuum `q ≡ 2`, `α ≡ 1` is a fixed
point, with holes (`α = 0`) moving right a place a pass and doubles
(`α = 2`) standing still, as strict-chase section 7 found in block form.

## 4. How much survives a dead entry **[ran]**

Random programs with at least one dead entry (`k = 0`), random words, 40
passes: `N0`, `N1`, `M0` halt in 1,199 of 1,200, 1,199 and 1,200 trials;
`M1` in 1,185 (the rest outgrow the cap). `V37b`, whose halt is an
inequality (`a > q`), not a placement, halts in about 85 to 92 percent and
the rest run on or grow. So the three placement-halting systems are rigid
and `V37b` is not.

All words of length up to 14 on 24 small programs, 7 passes: `N0`, `N1`,
`M0` keep at most 9 survivors per length, and the survivors of `N1` on
`(0, 1, 1)` are the stationary memory of strict-chase section 8 (units
`ST`, `TS` on `(1, 1, 0)*`, which swap every pass).

**Growth with a dead entry exists, but as trees.** Over every program of
period 2 to 6 with entries up to 3 and a dead entry (1,364 up to rotation),
words of length up to 10 that survive 8 passes and triple: 24 programs for
`N1`, 26 for `N0`, 28 for `M0`. On `N1` with `(2, 1, 2, 0, 1)` the survivors
of each length grow like `2^(L/2.7)` (64 of length 16), so there is room
for data. But the run looks like this: from the second pass the queue
doubles and its start phase stays put, every period-wide chunk has two
zeros and a `1` on the dead entry, and every chunk emits `2·6 − 2 = 10`
bits, two chunks. A layout in which every packet has the same width and
emits a whole number of packets has no interaction: each packet's
descendants depend on that packet alone, a finite tree automaton, so
halting there is decidable. Interaction needs packets of different widths
whose displacements close again (a chunk with three zeros next to one with
one: `9 + 11 = 20` bits, the middle chunk straddling two emissions), the
"displacement the cell to its left left open" of the `(13, 2)` proof.
