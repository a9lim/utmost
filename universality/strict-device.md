# Strict Grill Tag as a host for the `(13, 2)` proof

Started 2026-12-27, from [`13x2.md`](13x2.md) section 7. Strict Grill Tag
runs on `SF` at `(7, 3)` and `SG37` at `(3, 7)`, both 20 instructions and a
halt ([`after-14x2.md`](after-14x2.md) 2.2 and 3.2). It is the one halting
system at those cells that forgets, so the one on which the proof upstream
(packets, probes, a `Device`) is not ruled out from the start. This note is
the attempt to build what a `Device` asks for on it.

Scripts: [`scripts/strictdev/`](scripts/strictdev/). Marks: **[ran]**,
**[hand]**, **[open]**, **[dead]**.

## 1. The pass in number form **[ran]**

Script: [`scripts/strictdev/numform.py`](scripts/strictdev/numform.py).

A program is a cyclic list of runs `k` (the count of command-0 before each
command-1). A number `a` is the bits `(1 0)^a 0`. Reading `a` at run `p`
takes the *window* `p … p+2a`: it appends `k[p], k[p+2], …, k[p+2a−2]`
(its even offsets) and needs `k = 0` at `p+1, p+3, …, p+2a−1` and at `p+2a`
(its odd offsets and its end); then `p += 2a+1`. This number form agrees
with the bit form `Strict` of `scripts/after-14x2/strict.py` (which agrees
with `SF` and `SG37`) number by number on 3,000 random programs.

Call an entry with `k ≥ 1` *live*. Every live entry the queue passes over
has to sit on an even offset of some window, or the machine halts. So each
pass writes every live entry it passes, in program order; the data decides
only how many zeros come between them.

**The gap law.** Take two consecutive live entries at `x < y`, written by
windows `u ≤ v` (indices in the queue), with `N = v − u − 1` whole numbers
between those windows (`N = −1` when `u = v`). The number of zeros written
between them is

    (y − x − 3 − N) / 2,

and the parity of `y − x − 3 − N` is forced: odd is the halt. Checked on
213 consecutive pairs in random programs.

**The index law.** Summing the gap law telescopes. The `j`-th live number
written in a pass lands at output index

    I'_j = (x_j − σ_j) / 2 + C,

with `x_j` its program position, `σ_j` the queue index of the window that
wrote it, and `C` one constant for the pass. Checked on 297 passes.

What follows, by hand:

- **Contraction.** A window's start is fixed by the indices of the numbers
  before it, and its index next pass is half of something minus its index
  now. A change of `δ` in where a window sits becomes `−δ/2` next pass,
  unless it moves a live entry into a different window. Small
  displacements die out; what lasts is *which* window covers which live
  entry. Data here is discrete, held in attractors, not in lengths.
- **No growth means decidable.** Each number `a` writes exactly `a`
  numbers. If the queue covers a bounded number of program cycles, the
  indices stay in a bounded range, the states are finite, and the run is
  eventually periodic. A universal program has to grow the queue, which is
  what the growth trains upstream are for.
- **Same shape as the parity queue.** Every live entry fires on every pass,
  as every group of the parity queue writes one token. A packet that
  covers exactly one cycle writes exactly one packet. A displacement that
  moves no live entry into another window changes no gap, so a plain
  packet passes a displacement on and writes itself (`steady`). A packet
  longer than a cycle pushes everything behind it along, and enough of
  them add a cycle, which adds a packet (`grow`). An odd displacement in
  front of a live entry is the halt (`stop`, which is easier here than
  upstream).

## 2. No packet holds a bit **[ran, hand]**

Script: [`scripts/strictdev/fixed.py`](scripts/strictdev/fixed.py). A
packet that covers one cycle exactly is the cycle's live values in order
with runs of zeros, so a cycle with two packets that each write themselves
would hold a bit. A packet can write itself only if the cycle has length
`3 ×` the sum of its live values (count of numbers in = sum of values out).
Every such program with at most three live entries, values up to 4 and
cycle up to 27 has at most one self-writing packet. Section 3 is the
reason, and it covers every program.

## 3. Strict Grill Tag forgets everything but three numbers **[hand, ran]**

Script: [`scripts/strictdev/converge.py`](scripts/strictdev/converge.py).

**Halving.** Fix the program and the pointer `p`. Let `q` and `q̃` be two
queues with the same live values in the same order and the same count of
numbers. Let `i_m` and `ĩ_m` be the queue indices of their `m`-th live
number, and `D = max |i_m − ĩ_m|`. If neither halts, the generations they
write again agree in live values and count, and their difference is
`D' ≤ D/2`.

*Proof.* Both queues have the same length `T` (twice the value sum plus
the count), so they cover the same stretch `[p, p+T)` and write the same
live entries `x_1 < x_2 < …`. Window `m`, the `m`-th live number of the
queue, starts at `s_m = p + i_m + 2Λ_m`, where `Λ_m` is the sum of the
values in front of it; zeros write nothing. So window `m` writes the output
indices `Λ_m … Λ_m + ℓ_m − 1`. If it writes `x_j` (at the even offset
`x_j − s_m`), that lands at `i'_j = Λ_m + (x_j − s_m)/2 = (x_j − p − i_m)/2`.
Hence `m` is the bucket of `i'_j` (the `m` with `Λ_m ≤ i'_j < Λ_{m+1}`), and
`i_{bucket(i'_j)} = x_j − p − 2 i'_j`. Take `j` with `i'_j − ĩ'_j = D' > 0`
(otherwise swap the names). Then `m = bucket(i'_j) ≥ m̃ = bucket(ĩ'_j)`,
and `ĩ_m̃ − i_m = 2D'`. Since the indices increase, `i_m ≥ i_m̃`, so
`ĩ_m̃ − i_m̃ ≥ 2D'`, and `D ≥ 2D'`. ∎

Read with `q̃` the generation that `q` writes, the same argument gives
section 2's result: at most one packet per cycle writes itself.

**The three numbers.** Each number `a` writes `a` numbers, and the values
written are the live entries passed over. So a generation's pointer, length
and value sum `(p, T, V)` go to `(p + T, 2W + V, W)`, with `W` the sum of
the live entries in `[p, p+T)`, whatever the queue holds. Two queues with
the same `(p, T, V)` write queues with the same live values and count after
one generation, and are then the same queue within `⌈log2(D+1)⌉` more
generations, unless one of them halts.

Checked: the rule for `(p, T, V)` on 48,847 generations of random runs.
On 1,571 twins (a queue and a copy with its zeros placed anew), 1,239
became one queue and in 332 only one twin halted; the difference at least
halved on every generation. On the growing program `3 0 3 0 3 0 0`, 798
twins of queues of 100 or more numbers all became one. On `0 0 0 5 0 0 0 3
0 0`, every twin of 120 halted: only one placement of the zeros is
feasible there.

What this rules out:

- **A `Device`, or any construction that keeps a word in the queue.** Take
  a row of packets holding letters `x_1 … x_r`, and the row with the same
  letters permuted. Each packet's length and value sum are the same in
  both, so they have the same `(p, T, V)`, and within about `log2` of
  their length they are the same queue. The order of the letters does not
  survive. So strict Grill Tag cannot carry the `(13, 2)` proof, or any
  proof of that architecture.
- **What is left.** Whatever strict Grill Tag computes lives in `(p mod P,
  T, V)`, under `W_{t+1} =` the live sum of a window of length
  `2 W_t + W_{t−1}`. That is one linear recurrence (slope `2K/P`, with `K`
  the live sum per cycle) plus a bounded correction that depends on
  residues mod `P`. A universality proof would have to be a Collatz-type
  construction with a single slope, and I know of none for that shape
  **[speculation]**. It is cramped in practice: of 141,729 random programs
  with `3K > P` (the queue grows), 2 ran 30 generations without halting.

Where the halving comes from: a number writes every other entry of its
window, so the place a window starts enters the next generation divided
by two. The parity queue reads a residue of a count (a parity), which
keeps a difference of one cell as a difference of one token, generation
after generation.

## 4. `Y37` merges too **[ran]**

Script: [`scripts/strictdev/y37.py`](scripts/strictdev/y37.py). Twins with
the same program, pointer and gate, and queues of the same length and the
same count of `t`, with the letters placed anew. Of 1,162 pairs in which
neither halted first, 1,159 became one queue (the other 3 outgrew the
cap); the control `SG37` merged 482 of 482. Not proved for `Y37`, but it
behaves like strict Grill Tag.

## 5. Where this leaves `(7, 3)` and `(3, 7)`

Every system with a halting table found at the two cells sits at one of
two extremes ([`13x2.md`](13x2.md) 7.2 and sections 3 and 4 here):

- `N1`, `M1`, `N0`, `M0`, `D37`, `V37a`, `V37b` never forget: every run is
  injective;
- strict Grill Tag (`SF`, `SG37`) forgets all but three numbers, and `Y37`
  looks the same.

The parity queue sits between the two. It forgets inside a group, keeping
only a parity, and it keeps the word of token types. A halting system that
could carry the `(13, 2)` proof needs a read that is a residue of a count,
not a halved count, and none of the tables found has one.

What is still open there **[open]**:

- a universality proof for one of the injective systems from a reversible
  source (reversible Turing machines or reversible two-counter machines),
  which would be a new construction;
- a halting table on a layout other than those of `FOLD` and `X37` whose
  system reads a parity (`13x2.md` 6.7).
