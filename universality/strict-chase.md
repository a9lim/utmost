# Chasing `(3, 7)` and `(7, 3)`: working notes

Started 2026-12-27, after [`after-14x2.md`](after-14x2.md). That note ends
with tables that have a halt at both cells and systems nobody has proved
universal. This file is the log of the attempt to close that. Tags as there:
**[ran]**, **[hand]**, **[open]**.

The tables and their test are in
[`scripts/after-14x2/strict.py`](scripts/after-14x2/strict.py).

## 1. What each system is, in one form

Every one of the seven tables runs a cyclic list of runs `k` against a queue
of bits, one run a bit. Write the queue as a list of numbers. Then each
system is the same sentence with two choices in it: how a number is written
as bits, and which bit starts a new number. A bit that does not start a
number adds the run to the number at the end of the queue.

| system | number `a` | starts a number | the number started at run `k` | the other bit | halts |
|---|---|---|---|---|---|
| `N0` | `0 1^a` | `1` | `k` | `0` adds `k` | on a `1` at `k = 0` |
| `M1` | `0 1^a` | `0` | `k` | `1` adds `k` | on a `0` at `k = 0` |
| `N1` | `1 (0 1)^a` | `0` | `k − 1` | `1` adds `k` | on a `0` at `k = 0` |
| `M0` | `1 (0 1)^a` | `1` | `k − 1` | `0` adds `k` | on a `1` at `k = 0` |
| Grill Tag, spaced | `(1 0)^a 0` | `1` | `k` | `0` does nothing | on the empty queue |
| strict Grill Tag (`SF`, `SG37`) | `(1 0)^a 0` | `1` | `k` | `0` does nothing | on a `0` at `k ≥ 1` |

**[hand]**, from the table of systems in `after-14x2.md`, section 3.2; the
`N1` row is the one checked there on 12,912 numbers.

Read number by number, with `p` the pointer:

- `N0`: `a` adds `k[p]` to the last number, then appends `k[p+1], …, k[p+a]`
  (each must be `≥ 1`); `p += a + 1`.
- `N1`: `a` adds `k[p]` to the last number, then appends
  `k[j] + k[j+1] − 1` for `j = p+1, p+3, …, p+2a−1` (`k[j] ≥ 1`);
  `p += 2a + 1`.
- `M0`: `a` appends `k[j] + k[j+1] − 1` for `j = p, p+2, …, p+2a−2` and then
  `k[p+2a] − 1` (the runs at even offsets `≥ 1`); `p += 2a + 1`. No number
  ever touches another, and no number ever goes away: `a` leaves `a + 1`.
- `M1`: `a` becomes the one number `k[p] + … + k[p+a]`; `p += a + 1`. The
  count of numbers never changes, which is why it looked weak: each number is
  sent to a function of itself of one slope.
- strict Grill Tag: `a` appends `k[p], k[p+2], …, k[p+2a−2]`, and the runs at
  `p+1, p+3, …, p+2a−1` and at `p+2a` must all be `0`; `p += 2a + 1`.

So `N0`, `N1` and `M0` are *merge systems*: every run of the program goes
into the queue each time the pointer passes it, and all the data decides is
where one number ends and the next begins. `N0` is the plainest of them: its
output is `1^k[0] 1^k[1] 1^k[2] …` with a `0` put in front of `1^k[q]`
exactly when the bit read at step `q` was a `1`.

## 2. Strict Grill Tag: every live run fires on every pass **[hand]**

A run `k ≥ 1` can only be passed by the `1` of a cell `1 0`: a `0` there is
the halt, whether it is a cell `0` or the second half of a `1 0`. So while
the system runs, each live run appends its grill once for every time the
pointer goes round, in the order of the program, whatever the data is.

What the data can still decide is how many cells `1 0` fall on runs `0`
between two live runs: each of those appends a lone `0`. Call the queue a
list of items `(v, w)`: a block of `v` cells `1 0`, then `w ≥ 1` cells `0`.
The blocks are the program's live runs in order, for ever. The `w` are the
data. If live runs `x` and `x'` are `g` apart and the items that end between
them have `0`-stretches of total length `W`, the item made at `x` gets

    w' = (g − W) / 2.

Two consequences.

- **No selection by skipping.** The translation from Genera Tag
  (`lean/Utmost/GeneraToGrill`) finds the entry of a symbol by walking zeros
  over the entries of the others. Here that is the halt. It is not a detail
  of that translation: no strict program can leave a live run unused.
- **The live runs must be hit on the right parity.** A block samples every
  second run, so each stretch of zeros in the data has a length whose parity
  the program fixes.

The data is then a word over the possible `w`, with the pointer as a state
that every item moves. That is the shape of a universal system, and the map
is piecewise linear with a halving in it. I have no construction. **[open]**

`N1` with no leak is worse: if every `0` is read at a run `≥ 1` and every `1`
adds nothing (run `0`), the bit read at step `q` is fixed by the program
alone, so nothing is computed. Anything `N1` computes goes through the adds.

## 3. The empty queue **[ran]**

The raw tables on an empty queue or a queue of one bit, registers `1`, `01`,
`1101`: `N1`, `M1`, `N0`, `M0` never halt on the empty queue (each of them
appends on the blank), `SF` and `SG37` do or do not depending on the
register. So for all of them the halt has to come from the system, and a
translation has to keep the queue from running empty before it.

## 4. `(3, 7)`: the four entries at the gate **[ran for the tables, hand for the systems]**

The layout of the `(3, 8)` without `W` has four entries at the gate: command
0 or 1 against a gate that is closed (`S`) or open (`T`). `G37` and `X37` use
all four. Giving one to the halt and choosing what the other three do gives a
small family. With `R0` appending `t` at the blank and `R1` appending `s`:

| table | closed, 0 | closed, 1 | open, 0 | open, 1 | what a run does |
|---|---|---|---|---|---|
| `SG37` | halt | dequeue | append `t`, stay | append `s`, close | strict Grill Tag |
| `Y37` | append `t`, stay | dequeue | halt | append `s`, close | `s` at run `n` appends `t^n`; `t` needs an empty run, then appends `s t^n'` |
| `D37` | append `t`, stay | dequeue | append `s`, close | halt | `s` at `k` appends `t^k`; `t` at `k ≥ 1` appends `s t^(k-1)` |
| `V37a` | halt | dequeue | append `t`, close | append `s`, stay | `s^a t` at a run of `j` ones appends `s^(j-1-a) t` |
| `V37b` | halt | dequeue | append `s`, close | append `t`, stay | `s^a t` at a run of `j` ones appends `t^(j-1-a) s` |

    D37   0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB3RB3RC_3LA2RC1RB5RC6RC5RA---
    V37a  0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB---3RB_3LA2RC1RB5RC6RC5RA4RC
    V37b  0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB---3RC_3LA2RC1RB5RC6RC5RA4RB
    Y37   0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB3RB---_3LA2RC1RB5RC6RC5RA3RC   (not run yet)

`D37`, `V37a` and `V37b` each agree with a command-by-command reference on
3,000 random command strings and words, the queue compared at every turn of
the register and the halt by command and entry, and each reads 21 of its 21
entries (`D37`: 2,060 to the halt, 836 to the limit of 150 commands, 104 to
an empty queue; `V37a`: 2,242 / 617 / 141; `V37b`: 2,225 / 568 / 207).

**`D37` is weak.** Both cells append the same number of cells at a run `k`,
and every cell takes one run. So where each cell of the queue will be read
is fixed before anything is read: the bit a cell holds is the complement of
one earlier bit or a constant, no two bits ever meet, and the only thing the
data decides is whether a `t` arrives at an empty run.

**`V37a` is weak.** The count of `t` never changes; each number of `s`
between two `t` is sent to `j − 1 −` itself.

**`V37b` is neither**, and it is the one table here with no rule about where
a cell may land. In `V37b` the command `1` that appends at an open gate is
also the command that dequeues at a closed one, so an `s` in the queue uses
up one `1` of the run it meets. Write the program as runs of ones,
`1^j1 0 1^j2 0 …`, and the queue as blocks `t^m s`. Then, with `q = j − 1`:

- a block of `m ≥ 1` at run `r`, with `z` empty blocks just before it,
  appends the blocks `q[r] − 1 − z, q[r+1], …, q[r+m−1]`, and the pointer
  moves on by `m`;
- an empty block (`m = 0`) only counts into the next `z`;
- the halt is `q[r] − 1 − z < 0`.

So a number copies a window of the program as long as itself, the first
entry of the window is cut by one more than the number of zeros before the
number, and zeros cost nothing. Three things follow that no other table here
has. A number can be *killed*: it leaves a zero if the entry it starts on is
exactly one more than its zeros. A long number copies a stretch of program
intact. And nothing has to be in step with anything: the only way to halt is
to subtract too much.

What it shares with the others: every entry of the program still goes into
the queue each time the pointer passes it, as it is or cut. The data is the
set of places where numbers start.

## 5. The gate family at `(3, 7)` is closed **[hand]**

Section 4 lists five tables. This is the argument that there are no others of
interest on this layout. One of the four gate entries is the halt and one is
the dequeue. Each of the other two can append `s` or `t` and leave the gate
closed or open (four actions), or set the gate without appending (two). Going
through the cases, a system that appends both letters, reaches the dequeue
again and does not only shrink is one of these, up to the names of the
letters and commands:

- **halt at closed/0, dequeue at closed/1; open gate: one command appends and
  stays, the other appends the other letter and closes.** If the letter that
  stays is the one that opened the gate: `V37b` when its command is the
  dequeue's, strict Grill Tag (`SG37`) when it is the other. If it is the
  other letter: `V37a` and its strict form, which conserve the count of `t`.
- **the closed gate appends and stays or dequeues; the open gate appends and
  closes or halts**: `D37` when the open gate's command is the append's
  (both letters emit the same number of cells), `Y37` when it is the
  dequeue's (the open letter must meet an empty run).
- the same with the closed gate opening as it appends: one number in, one
  number out (`t^a s` at a run `j` gives `t^(j-1-a) s`), or cells in pairs of
  fixed place.

So three systems are left on this layout: `V37b`, strict Grill Tag and `Y37`.
In `Y37` and strict Grill Tag a letter has to land on an empty run or the
machine halts; `V37b` has no such rule.

## 6. One family **[hand]**

In every table of this note and of `after-14x2.md` 3.2 a cell of the queue
takes one entry of the program, and what the entry emits is the same for
both letters but for one cell:

| system | one letter at `k` | the other at `k` |
|---|---|---|
| bit queue | `1^k` | `(0 1)^k` |
| `N1` | `(0 1)^k` | `1 (0 1)^(k-1)` |
| `M0` | `1 (0 1)^(k-1)` | `(0 1)^k` |
| `N0` | `0 1^k` | `1^k` |
| `M1` | `1^k` | `0 1^k` |
| `V37b` | `1 0^(q-1)` | `1 0^(q-2)` |
| `D37` | `T^k` | `S T^(k-1)` |

The bit queue is the only row where the two lengths differ by more than one
cell, and `D37` the only one where they do not differ. `V37b` is written
here in its third form, the unary one: a cell is the number `a` of `s` in
front of a `t`, the program entry is `q = j − 1` for a run of `j` ones, and
`a` at `q` emits a group of `q − a` cells, a `1` and then zeros (an empty
group adds one to the next group's first cell). The forms of section 4 are
the same system read as groups (a number `m` covers `m` entries and emits
one number an entry) and as cells.

## 7. The size of the queue is not data **[hand]**

Because the lengths differ by one cell, the size of what a stretch of queue
emits is fixed by the stretch of program it covers, less a count of one
letter.

- `V37b`, with `W` numbers of sum `S` in the queue and entries of mean `c`:
  `(W, S) ↦ (S, cS − W)`. Stationary only at `c = 2` with `S = W`, where
  the growth is linear (`S − W` is kept, and added to `S` each pass). The
  queue doubles each pass at `c = 5/2` with `S = 2W`.
- `N1`, with digits `S = 1`, `T = 0 1` in numbers `s, t` and runs of mean
  `k`: `(s, t) ↦ (t, k(s + 2t) − t)`. Stationary at `k = 2/3` with
  `s = t` (the other eigenvalue is `−2/3`); doubling at `k = 6/5` with
  `t = 2s`.

Consequences. (a) Nothing can be chosen by deleting the rest: every entry of
the program goes into the queue each pass, reduced by one where a number
starts and whole elsewhere, and the total of the reductions is the count of
numbers. A lookup that jumps over the entries it does not want emits them.
(b) What a block of the queue *is*, then, is a stretch of program text with
a pattern of reductions, and the only thing a symbol can be is the pattern.
(c) For `V37b` at `c = 2`, in coordinates `x` (place) and `u` (count of
unreduced entries before it), a cell moves by `(x, u) ↦ (x + u, u + C(x + u))`,
`C` the running sum of `q − 2`: a shear with a kick from the program. On
entries all `2` a queue of ones is fixed, a `2` moves right one place a pass,
a `0` stays, `0 … 2` is a fixed pair and `2 0` a moving one, and two zeros
side by side halt.

## 8. `N1` as a ruler, and the regime it shares with the bit queue **[hand]**

Digits `S` (one run) and `T` (two runs). A run `k` emits `T^k`, or
`S T^(k-1)` if a `T` starts on it, and halts if a `T` starts on a run `0`.
So the queue is a ruler laid along the program, `T` a step of two that marks
where it starts, `S` a step of one that marks nothing, and the next ruler is
the program text with an `S` for a `T` at each mark. The marks of a stretch
of `T` fall on every other run; each `S` moves them to the other parity.

With every run `0` or `1` this is the bit queue as well, on programs where a
`0` is only read at a run of one append:

    1 at 1 ↦ 0 1      0 at 1 ↦ 1      1 at 0 ↦ nothing      0 at 0 halts

On the program `(1, 1, 0)*` the units `S T` and `T S`, three runs each, turn
into each other every pass, so any string of them is kept: a tape of bits.
A triple `(0, 1, 1)` keeps `S T` and halts on `T S`; `(1, 0, 1)` turns `T S`
into `S T` and halts on `S T`; `(1, 1, 1)` makes five runs' worth of either;
`(1, 0, 0)` makes one run's worth of `T S` and halts on `S T`. A unit that
emits more or less than three runs' worth moves every unit after it to
another place in the triples, which is the only way one unit acts on
another. Whether this regime is universal is **[open]**.

## 9. The target is Genera Tag **[hand, open]**

- The word queue cannot be the source. A bit `1` at a site `w` emits fewer
  cells than a bit `0` by the number of zeros in `w`; here the two letters
  differ by one cell at most, whatever the block that stands for a bit.
- Genera Tag (`lean/Utmost/GeneraTag.lean`) has the right shape: every
  symbol is replaced each generation, the length doubles whatever the data,
  and one bit of position runs along the word. `N1` is in fact a Genera Tag
  system in ais523's general sense (esolangs.org, "Genera Tag": any modulus,
  a width for each symbol): modulus the length of the program, two symbols
  `S` and `T` of widths 1 and 2, productions `S` at `x` to `T^k[x]` and `T`
  at `x` to `S T^(k[x] + k[x+1] − 1)`. The question for `(7, 3)` is whether
  two symbols with productions of that form can do what `k` symbols with
  free productions of length two do.
- What a translation has to look like, from section 7: a block for each
  symbol, all blocks the same stretch of program text, a symbol being a
  pattern of reductions; reading the block of `a` at the phase `p` must lay
  the patterns of the two symbols of `prod a p` on the two halves of what it
  covers.
- Tried by hand, each stopped by the thing named:
  1. one defect in a sea (`V37b`, queue of twos on entries `3, 2`): a defect
     at place `i` of a block goes to place `2i + 1` of the pair of blocks.
     One child gets it and the other gets none, so the number of symbols
     that mean anything never grows;
  2. a jump to a window that holds the production: the windows jumped over
     are emitted too (7a);
  3. blocks that kill the windows not chosen: a kill of an entry `v` costs
     `v − 1` zeros in front of the number that lands on it, and the block
     comes out longer than the text it was read from;
  4. a symbol as a count of zeros in front of one number: the count becomes
     a jump, the jump one dip in a row of numbers, and the dip moves every
     later mark by the same amount. That gives the tests `a ≥ j` and
     `a < j` on marks and one free lookup at the last mark, not a lookup
     for each of two children.

Read since: `haskallcurry/UTMs` gained a `(13, 2)` on 2026-12-27, whose
parity queue is the first system of the kind of section 6 with a proof.
[`13x2.md`](13x2.md) section 6 puts it on the two layouts here: pop and push
fit in 21 entries at both cells, and the halt does not.
