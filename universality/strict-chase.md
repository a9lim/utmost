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
