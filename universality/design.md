# Designing below the frontier: attempts and where each one breaks

Working notes on finding a standard universal machine in `(2,17)`, `(3,8)`,
`(4,5)`, `(5,4)`, `(8,3)` or `(14,2)`. **No candidate machine exists yet.**
Each section gives the mechanism an attempt tried to save, the redesign, and
the exact point where it broke. Section 3 is the one result that is more than
a failure: an intermediate system with nested productions, universal by a
direct reduction from Turing machines that is in `src/universal/nested.rs`
with tests, which lets a machine stop looking for the end of a production. Tables and encodings of the frontier machines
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

Run ([`scripts/design/core54.py`](scripts/design/core54.py), a 60-line
interpreter started in `E` on the first cell of the queue). With the program
`b^{u_K} X … X b^{u_1} X b^{u_0}`, delimiters numbered from the right, and the
unfinished end of the queue holding `z` cells, one cycle on the address
`n < K` appends `z + 1 + u_n`, then `u_{n+1}, …, u_{K-1}` as closed numbers,
and leaves `u_K` unfinished; the program is intact and the history is a run of
`b`. Four cases agree with that cell for cell (two programs, addresses 1, 2
and 3). In every case `C` then walks off the left end, as said above.

Section 3 does not rescue it either, for a reason that can be read off the
table: the nested system needs markers that print nothing, and here the cell
`A` counts (`X`) is the cell `C` prints. A cell that `A` counts and `C` passes
would have to be `X` when `A` arrives and `c` when `C` does, and the only
sweeps between the two (`B`, `D`) treat every `X` alike.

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

### 3.1 Restricting the class frees nothing; changing the system does

Running only on the image of the Cocke–Minsky translation does not free an
entry of any frontier table. The image has productions of one to four
symbols, an alphabet that grows with the source machine, and a word that
never gets short; none of the machines has an entry that exists for longer
productions or for short words, and every entry is used inside one ordinary
cycle (hand, from the tables and from the stage invariants of `M3N9.lean`).
`(3,9)` already leans on the class: it fails on one-symbol words, and its
proof uses `neverShort`. What the image offers a *redesigned* machine is
slack in the system, not in the table:

- every second symbol of a word is never read, so it can be any symbol the
  machine finds convenient (this is where Rogozhin's class `T2` for `(4,6)`
  would come from);
- unused symbols can be added, so the unary codes can be given any residues
  (parity comes free);
- the system need not be a tag system at all. The rest of this section is
  what that buys.

### 3.2 The observation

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

### 3.3 The system

A program is a finite row of cells of three kinds: marker `M`, unit token `U`,
separator token `S`. A state is a queue of numbers and an open tail `z`. One
step removes the first number `n`, cuts the program at the `n`-th marker, and
appends the `U`/`S` tokens between the cut and the data end, in the order a
head walking back to the data meets them: `U` adds one to the tail, `S` closes
the tail as a new number and sets `z := 0`. A number larger than the number of
markers halts. (This is the prefix form; the suffix form is its mirror image.)

Write `t` for the number of `U`s below the first `S`, `c_1, c_2, …` for the
numbers of `U`s between consecutive `S`s, `j(n)` for the number of `S`s below
the cut and `α(n)` for the number of `U`s between the cut and the nearest of
them. Then

    n with j(n) = j ≥ 1:   append  z + α(n),  c_{j−1}, …, c_1;   then z := t
    n with j(n) = 0:       z := z + α(n)                (a pulse of weight α(n))

So every number puts out one number of its own choosing, `z + α(n)`, followed
by constants that all higher classes share. The constants are harmless
because, as addresses, they can be made to fall where `j = 0`: they are then
pulses of weight one, or nulls of weight zero. What reaches the next number in
the queue is the number of weight-one constants below class `j`, which is any
nondecreasing function of the class.

Tail addition is doing the job it does in Schroeder's queue (his "pulses" and
"carriers"); the difference is that his productions are arbitrary and
addressed absolutely, and here they are nested, which is what a machine gets
to exploit.

### 3.4 It is universal (run)

`src/universal/nested.rs` has the model (`Program`, with one step computed
token by token and again from the class tables), a compiler from a binary
Turing machine (`compile`) and the encoder of a configuration
(`Compiled::encode`).

The queue is a row of cells of a one-way cellular automaton, each cell
followed by the constants it put out a round earlier. With `R` cell states and
`B = R + 1`, the cell in state `x` (numbered from 1) that has received weight
`y` is the number `t + B x + y`; its run of the program holds `B x'` units
below its marker, `x'` being its next state, so it emits `t + B x' +` (the
weight in front of it), and the weight a cell sends is its own number. One
round is therefore `x_i' = φ(x_i, x_{i−1})` for an arbitrary `φ`, with the
neighbour's state two rounds stale, which is an ordinary one-way automaton in
skewed time (cell `i` runs `2 i` rounds behind). The automaton carries the
tape: squares drift one cell to the right every second round, so a head that
steps left stays in its cell and a head that steps right moves two cells, and
both need only the left neighbour. The top class is a spawner whose junk holds
one real constant, itself, so the row gains a latent blank cell every round; a
latent cell wakes when a working cell's weight first reaches it. A halting
entry makes the head's cell emit a number beyond the last marker. The left end
needs nothing: the weight that wraps round from the spawner reads as a blank.

One machine step costs two rounds, and a round reads each cell once, so the
simulation is polynomial in the machine's running time (hand), where the route
through Cocke–Minsky is exponential.

Run:

- `cargo test --release` (83 tests pass after merging `main`, three of them
  new). The table step
  and the token step agree on the whole run of `BB(2)`, queue included;
  `BB(2)`, `BB(3)` and `BB(4)` halt; 60 random machines with two or three
  states, each from the blank tape and from two random tapes with the head
  anywhere near them, halt within the budget when the machine halts within 30
  steps and never halt when it runs on.
- The same reduction in a scratch Python script, two seeds, 1,200 cases with
  a 40-step window: 515 halting, 685 running, no disagreement. The first
  version of the encoder put the leftmost input square where the boundary's
  blank is read; the battery found it on a tape with a 1 just left of the
  head.

Not proved. A Lean proof would need: the model as `Utmost/Nested.lean`; the
class-table step (routine); the invariant that the queue, read cell by cell,
is the skewed slice of the automaton's history, with the latent cells and the
spawner at its end; and the automaton's own invariant against
`Utmost.TM`. The bridge would then be `NestedUTMWitness.toStandard`, by the
pattern of the two that exist. No sweep lemma is involved: this half is about
queues, not tapes.

### 3.5 Variants that I could not make universal (hand)

The three kinds of cell are all needed, as far as I can see:

- **Every marker is also a separator token** (two kinds; it is what the
  `(5,4)` core of 2.2 computes, and it is the class left open in `4x5.md`,
  design 5). Address `n` appends `z + 1 + u_n`, then `u_{n+1}, …, u_{K-1}`.
  The constants are no longer free: they are the own numbers of the other
  addresses, so they are real symbols that go on to print, not pulses. The
  only pulse is the address `K`, and the number of pulses at the end of a
  block is the same for every address but one, so the next cell learns
  nothing from them. In the prefix form of the same thing no address is a
  pulse at all, the unfinished end always holds the same number, and the
  system is a tag system with deletion number one, where every symbol evolves
  alone. I did not find a universal class and did not rule one out.
- **Every unit token is also a marker.** Then the own number is forced: with
  separators at the addresses `σ_1 < σ_2 < …`, address `n` appends
  `z + (σ_i − n)` for the first `σ_i ≥ n`, then the gaps `σ_{i+1} − σ_i, …`.
  Every class is folded onto the same interval, so a number keeps only its
  distance to the next separator. I did not find out whether that computes.
- **Forward order** (emit while indexing, so that the output for `n` is a
  prefix read away from the data). The own number is then fixed and the
  variable part goes to the *next* number; the cells become relays that cannot
  hold a state.
- **One separator.** `α` is monotone and nothing is sent.

### 3.6 What it buys, cell by cell (hand)

A machine for the nested system still has to: index by markers; print a unit;
print a separator; pass a marker without printing; and find the data front.
It no longer has to detect the end of a production, and in the prefix form it
has no restore sweep. In the designs I could complete, the entries saved were
spent again on two things: keeping markers apart from tokens, and the data
front.

- **Three symbols, prefix form.** Index as in `(9,3)` (`u1`, `u2`, `u3`; it
  must count `δ`-words and not fillers, because the history is made of
  fillers). Executor: `L` scans left over the marked zone to the first `c`;
  `T` sweeps fillers `b → c` to the right, which is the whole restore, and on
  `δ` hands to a look-ahead chain; `Pu` and `Ps` carry a unit or a separator
  to the right end. The zone holds only `b` and `δ`, so a token kind is a
  count of `δ`s, one state per count. The data front shows `δ b`, so no
  program word may; a counted word then starts `δδ b`, and marker, unit and
  separator need three counts. That is ten or eleven states against the
  frontier's nine. The look-ahead states have their `c` entries free, and
  nothing reads `c` there: Neary and Woods's look-ahead works in the unmarked
  region, where it is the `b` entries that are free, and they hold the
  restore. The consumed symbol's delimiter is a second cost: it has to be
  erased, or the history grows words that the index counts, and every `δ`
  entry is taken.
- **Four symbols.** The same architecture needs eight states; the frontier is
  six.
- **`(5,4)` clean-program design** (2.2): a suffix-form machine with no entry
  for a pure marker, and still without its stop and its way back.
- **Flip machines** (`(3,9)`, `(2,18)`). A flip shuttle's zone only grows to
  the left, so the suffix form is the natural one: one header at the left
  wall instead of one per production. In `(3,9)` that would make the present
  halting pattern `1→ b` the trigger of stage 3 and move halting to a count
  that reaches the wall. It does not obviously free a symbol: a symbol goes
  only if all three of its entries do. Not worked through; the invariants in
  `M3N9.lean` are the place to check it.
- **Two symbols**: not attempted.

### 3.7 A queue system has to print terminators (hand)

`4x5.md` ends by asking for a universal queue system whose calls never print
a terminator, or print one only in a fixed pattern. Neither exists in the
family, for a reason that does not depend on the machine.

- *Never.* A terminator leaves the queue with every address read, and one is
  made only when the unfinished end is itself read against the blank. So the
  number of closed numbers never goes up, and once the input is used the
  queue is one number. Addresses are bounded by the program, so the
  configuration is one of finitely many, and halting is decidable. The free
  deletion by parity only makes numbers go faster.
- *In a fixed pattern* (`bXbX…`, the end of the tape as memory). The queue
  then holds nothing but its length. With the marks in a finite program that
  is a finite control and one counter, and halting is decidable for
  one-counter machines.
- *Unbounded addresses instead.* The other way out is arithmetic on a few
  long numbers. A count against a finite program gives it only if the program
  is read cyclically, and then one call computes `U ⌊n/m⌋ + c_{n mod m}` with
  the same multiplier `U/m` for every residue. Conway's universal functions
  need the multiplier to depend on the residue, which is known only when the
  count ends.

So the bit "unit or terminator" has to reach the end of the tape under the
control of the entry, and the nested system does not change that: it needs
both tokens too.

### 3.8 Other architectures (hand)

- **One symbol per kind of cell.** Give markers, marked markers, the two
  tokens, the history and the blank a symbol each and let single-purpose
  states read them. The count is then two pure passes and a look ahead, the
  copy two carries and a return, and nothing has to be restored. That is
  eight states and six symbols. The published machines are far below it
  because every state has two jobs (the right pass of the count is a carry,
  the return is the dispatch), and the nested system does not add a third.
- **No program on the tape.** If the queue system were wired into the states,
  the front would be the edge of the blank and nothing would have to be
  found. For a system "delete the first symbol `a`, append a word that
  depends on `a` and on the last symbol `d`", one state per `a` to carry it,
  one to step back, one per `d` to come forward and write, and a return: `2k
  + 2` states for `k` symbols and the blank. Two symbols would be `(6,3)`.
  But the system then has four rules, and no universal system of that size is
  known in any model with halting and a finite start; the small ones that are
  known (Rule 110, cyclic tag systems) get their program from a periodic
  background or an outside list.
- **The queue on both sides of the program.** Read addresses on the right,
  append at the far left; when the right side is empty, read from the left,
  where the oldest number is the one next to the program, and append at the
  far right. The copy then never crosses the front, and the count's marks
  between the pointer and the front survive it, which is the cheap front
  `4x5.md` asks for. For one table to serve both directions it has to be its
  own mirror image under a pairing of states and of symbols. The count is:
  `A/g = bLA` and `B/b = gRB`, `A/c = XLA` and `B/X = cRB`, `A/X = cRB` and
  `B/c = XLA` are three mirror pairs, and they pair one delimiter on the left
  with one unit on the right. Where it breaks: those pairs and the pass of
  untouched cells use every entry of `A` and `B` except the blank, so an
  address can end only at a blank, and a sweep cannot pass a blank inside the
  queue it is appending to; and the copy needs two sweeping states and their
  two mirror images, which with the count is six states.

## 4. The common obstacle

Every attempt above ended at the same place: **the data front**. A machine
that appends at the right and reads at the left has to come back, after its
last append, to a cell in the middle of the tape that nothing distinguishes
except what the machine left there, and whatever it leaves has to survive
every sweep that crosses it.

- By letter: the cheapest in instructions, one symbol dearer. `(3,9)`,
  `(4,6)`, `(2,18)`.
- By parity: one state dearer, plus even-length program runs. `(5,5)`,
  `(6,4)`, `(9,3)`, `(15,2)`.
- By pattern (`δ b`, `δδ`): one look-ahead state per pattern. This is what my
  three-symbol designs paid, and it was never cheaper than parity.
- By a single marked cell: every return sweep cleans it (2.2).

The nested system removes the *other* per-cycle searches (the production's
end, the end of the restore), which is why I expected it to pay. It does not
remove this one. A design that did not have to find the data front, a queue
whose front is where the head already is, would be a different architecture
from all seven tables. The two I could name are in 3.8 (no program on the
tape; the queue on both sides), and neither gave a machine.

`3x8-tag.md` and `4x5.md` reach the same place from inside two families and add
the second cost, the bit "unit or terminator", which 3.7 shows no queue
system avoids. What is still open on the side of the system, as far as I can
see: whether the two tied classes of 3.5 are universal (the `(5,4)` core and
the nineteen-instruction `(5,5)` design of `4x5.md` compute the first), and
whether some system other than a queue of addresses fits a small table at
all.
