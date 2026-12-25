# Designing below the frontier: attempts and where each one breaks

Working notes on finding a standard universal machine in `(2,17)`, `(3,8)`,
`(4,5)`, `(5,4)`, `(8,3)` or `(14,2)`. **No candidate machine exists yet.**
Each section gives the mechanism an attempt tried to save, the redesign, and
the exact point where it broke. Tables and encodings of the frontier machines
are in [`baselines.md`](baselines.md); `M3N9.lean` has the stage invariants of
`(3,9)`.

Status words: **proved** (kernel), **run** (a simulation was run, and which),
**hand** (traced or argued by hand, not run), **guess**.

## 1. What every frontier machine spends its instructions on

All seven tables do the same three jobs per simulated step, and none has a
dead entry (read from the tables, hand):

1. **Index.** A shuttle between the front of the data and a pointer in the
   program. Each unit of the first symbol's unary code moves the pointer one
   marker to the left.
2. **Copy.** A shuttle between the pointer and the right end of the data. Each
   token of the selected production appends one cell. Two kinds of cell must be
   appended (a unit and a separator), and the two kinds cost very different
   amounts: in `(4,6)` the unit costs the four entries of a flip shuttle and
   the separator costs seven.
3. **Restore.** A sweep back to the data front that undoes the marks, and has
   to know where the data front is.

Budget of `(4,6)` by job (hand): index 6 (the whole `A` row), unit shuttle 4,
separator 7, dispatch 2, restore 3, halt 1. Budget of Schroeder's `(5,5)`:
index 7, print 8 (two-cell tokens `gd`, `Xd`), restore 5, with the fifth
symbol `d` and the fifth state `E` both belonging to restore.

Two ways of knowing where the data front is account for the split between the
families:

- **By letter** (Rogozhin, Kudlek–Rogozhin). The data separator is a letter
  that never occurs in the program, so "the first `c`" is the data front. This
  costs symbols: three letters in three forms is `(3,9)`.
- **By parity** (Neary–Woods, Schroeder). Program and data share their
  delimiter, the program is laid out in even runs, and the restoring sweep
  alternates between two states, so that the first delimiter read in the odd
  state is the data's. This costs a state, and in the small-symbol machines a
  second one.

## 2. Attempts on single cells

### 2.1 `(2,17)` from `(2,18)`: dropping `b3` (hand; one trace run)

`b3` is written by one instruction, `A/b2 → b3 L B`, and in state `B` it
behaves as `b1>` does. Its job: at the end of a production (`b b`), the
machine has turned the left `b` into `b2`, and `b3` is the memory that it must
go back once more to restore it.

Redesign: replace `A/b2 → b3 L B` by `A/b2 → b1> L B` and delete the `b3`
column. Stage 2 still works; the leftmost cell of the production is left as
`b2` instead of `b` and toggles between the two on later uses.

Where it breaks: stage 1 of a *later* symbol whose code is longer walks over
that stale `b2` in state `A`, and `A/b2` is the entry that leaves stage 1. The
count is cut short and the tape is corrupted. Padding each production with a
guard `b` does not help: the stale mark moves one cell and then eats the guard
(hand trace of three cycles). The stale mark could only be tolerated if no
symbol's count ever passed a production that had been used, which no tag
system with more than one live production satisfies.

Run: one cycle of the unmodified `(2,18)` on `[[1,0],[0]]`, word `[0,1,0]`,
with a scratch tracer, to read off the stage forms. The variant itself was
traced by hand only.

### 2.2 `(5,4)`: a clean-program design, 17 instructions for index and print (hand)

What it tries to save: Schroeder's restore (five entries, the symbol `d`, the
state `E`). His tokens are two cells, `gd` and `Xd`; printing cleans them to
`bb` and `Xb`, and restore has to put the `d`s back, which is what the
alternation `C/E` and the parity are for.

Redesign: tokens of one cell that restore themselves. Symbols `b`, `X`
(clean), `g`, `c` (marked; `c` blank). The program at rest is clean.

```
A (index, left)   A/g=bLA  A/c=XLA  A/b=bLA (pass)       A/X=cRB (turn at an untouched delimiter)
B (right, +b)     B/b=gRB  B/X=cRB  B/c=bLC (append b)   B/g=gRE (data front)
C (left, clean)   C/g=bLC  C/c=XLC  C/b=gRB (print b)    C/X=cRD (print X)
D (right, +X)     D/b=gRD  D/X=cRD  D/c=XLC (append X)   D/g free
E (data front)    E/b=gLA (consume a unit)  E/X=gRB (end of code)   E/g, E/c free
```

`C` going left cleans whatever is marked and treats the first clean cell as a
token; the trip to the right end marks the corridor and `C` cleans it again on
the way back, including the token cell. So a token leaves no trace and nothing
needs restoring. Seventeen entries, three free, so the budget for everything
else is two instructions and the halt.

Where it breaks, two things with two instructions:

- **No stop.** `C` uses all four of its entries, so it runs through every
  clean cell to its left: the output for address `n` is everything left of the
  `n`-th delimiter. (That turns out not to be fatal for universality, see
  section 3.) But `C` then runs off the left end, because the blank is `c` and
  `C/c` cleans and passes it. A stop built from a look-ahead (`g X`) is erased
  by the index sweeps, which clean `g`.
- **No way back to the data front.** After the last token everything is clean
  and the data front is not marked by anything a sweep can see. Tried and
  rejected, all by hand: a boundary `g` (cleaned by `C`); a one-cell hole `c`
  (filled by the first print); launching `B` from the stop (addresses become
  relative to the stop and move left for ever, so the computation is finite);
  parity travel (needs four instructions); consuming tokens left to right (two
  more instructions).

Not run. The 17-entry core has not been simulated.

### 2.3 `(4,5)` (hand)

The same design without `E` has no free state to stand at the data front, and
using `d` as the resting unit brings back a uniform restore and with it the
boundary problem. Dropping `E` from Schroeder's table leaves 18 instructions
and one spare entry; dropping `d` likewise. `d` and `E` are the two halves of
one mechanism (pair restoration with parity), and neither half works alone.

Flip-shuttle designs in five symbols: printing a separator needs a carry state
(three entries and a dispatch) and a token symbol that the unit shuttle does
not pass; telling the data's separator from the program's then needs a sixth
symbol, which is Rogozhin's `(4,6)` again.

### 2.4 `(3,8)` (hand)

Each of the nine symbols of `(3,9)` has three distinct entries, all used.
Merging `1` with `1→`, or `c` with `c→`, which state `B` already treats alike,
fails in `A` and `C`, where the two move in opposite directions (and `C/1→` is
the halting entry). No class of tag systems was found under which one symbol's
three entries all become unreachable.

## 3. What a machine can stop doing: nested productions

This is the part that cuts across cells. It is a change to the intermediate
system, not to any one table.

### 3.1 The observation

Every frontier machine finds the *start* of a production by counting, and
finds its *end* by a stop pattern in the program (`b 1 b` in `(3,9)`, a `δδ`
pair in `(9,3)`, the stop delimiter in Schroeder's). After the stop comes the
restore sweep and its search for the data front. The stop, the restore and the
search are per-production overhead.

A machine does not need a stop per production if the system it simulates has
**nested productions**: the output for address `n` is everything from the
`n`-th marker to one fixed end of the program. Two forms:

- **suffix form**: the copy runs on from the pointer to the far (left) end of
  the program. One stop for the whole program.
- **prefix form**: the copy runs from the pointer back towards the data, over
  the cells the index has just marked, unmarking them as it goes. It ends at
  the data-side end of the program, next to the data front, with nothing left
  to restore.

### 3.2 The system (hand)

A program is a finite row of cells of three kinds: marker `M`, unit token `U`,
separator token `S`. A state is a queue of numbers and an open tail `z`. One
step removes the first number `n`, cuts the program at the `n`-th marker, and
appends the `U`/`S` tokens between the cut and the fixed end, in the order the
head meets them: `U` adds one to the tail, `S` closes the tail as a new number
and sets `z := 0`. A number larger than the number of markers halts.

Write `t` for the number of `U`s between the fixed end and the first `S`,
`c_1, c_2, …` for the numbers of `U`s between consecutive `S`s, `j(n)` for the
number of `S`s on the output side of the cut and `α(n)` for the number of
`U`s between the cut and the nearest of them. Then (prefix form):

    n with j(n) = j ≥ 1:   append  z + α(n),  c_{j−1}, …, c_1;   then z := t
    n with j(n) = 0:       z := z + α(n)                (a pulse of weight α(n))

So every number puts out one number of its own choosing, `z + α(n)`, followed
by constants that all higher classes share. The constants are harmless
because, as addresses, they can be made to fall where `j = 0`: they are then
pulses, or nulls of weight 0. What reaches the next number in the queue is the
total weight `W_j` of the constants below class `j`, which is any
nondecreasing function of the class.

### 3.3 Why it is universal (hand; to be run)

Read the queue as a row of cells, each followed by the pulses it put out one
round earlier. If cell symbols are numbered `t + A(X) + Y`, where `X` is the
cell's own state, `A(X)` a multiple of `B` and `0 ≤ Y < B` the weight it
received, then one round is

    X_i' = φ(X_i, Y_i),      Y_i' = μ(X_{i−1} of one round earlier)

for an arbitrary `φ` (through `α`) and an arbitrary `μ` (order the states by
`μ`; `W` only has to be monotone in that order). That is a one-way cellular
automaton with an arbitrary local rule, seen in skewed time. A one-way
automaton whose row drifts one cell to the right every second step simulates a
Turing machine directly, one machine step per two rounds; the topmost classes
can carry one real constant, which is how the row grows at its right end. The
halting number is `α` larger than the marker count.

Tail addition is doing the same job as in Schroeder's queue (his "pulses" and
"carriers"); the difference is that his productions are arbitrary and
addressed absolutely, and here they are nested, which is what the machine
gets to exploit. Markers that are separate from tokens are essential: if every
marker is also an `S` token, or every unit is also a marker, the argument
fails (the constants become real symbols, or `α` is forced to be `n` minus a
constant), and I could not find another one.

### 3.4 What it buys, cell by cell (hand)

- **Three symbols, prefix form.** Index as in `(9,3)` (`u1`, `u2`, `u3`), then
  an executor: `L` scans left over the marked zone to the first `c`; `T`
  sweeps fillers `b → c` to the right (this is the whole restore) and on `δ`
  hands to `T2`, which looks one cell ahead; `Pu` and `Ps` carry a unit or a
  separator to the right end. Eight states. It is one function short: the
  patterns `T/b`, `T2/b` (`δ b`) and `T2/δ` (`δδ`) have to supply a no-op
  marker, print-unit, print-separator *and* the stop at the data front, and
  the data front itself looks like `δ b`. A third look-ahead state gives nine
  states and about 23 instructions, which is the frontier's state count again.
  The consumed symbol's delimiter is the other cost: it must be erased, or the
  history grows words that the index counts.
- **Four symbols.** The same architecture needs eight states; the frontier is
  six. Nested productions do not pay for the states that separate index from
  executor here.
- **`(5,4)` clean-program design** (2.2) is a suffix-form machine. Section 3
  removes the objection that its productions are nested, but not the missing
  stop at the left end or the way back to the data front.
- **Flip machines** (`(3,9)`, `(2,18)`): a flip shuttle's zone only grows to
  the left, so the suffix form is the natural one: drop the per-production
  header and let the copy run to the left wall. Whether that frees a symbol in
  `(3,9)` has not been worked out.
