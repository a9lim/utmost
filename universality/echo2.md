# Echo Tag at `n = 2`: towards a proof of universality

Started 2026-12-26. The question: is 2-Echo Tag universal? ais523 (2018,
2019, esolangs.org "Echo Tag" and "The Program Is Mostly Ignored") believes
so and has not proved it: the proved bound is `n = 68`, and the route for
`n = 2` goes through a language (TPIMI) whose own universality is open.
Why it matters here: a two-symbol machine for Echo Tag needs no dispatch on
the program (`grill/recut-2-symbols.md` 8.2, 8.8).

Marks: **[hand]** argued by hand, **[ran]** run, **[read]** from a source,
**[guess]**, **[dead]**, **[open]**. Notes are appended as the work goes;
later sections may correct earlier ones.

**Status (2026-12-26): no proof and no construction.** What is here: the
system in three equivalent forms (run), a reason why every lookup-table
construction fails at `n = 2` (section 4), the background on which a
queue is static memory (section 5), and three routes with what each
still needs (section 6).

## 1. The system, three ways [hand]

**Echo.** Program `p_0 .. p_(L-1)` of bits, cyclic; queue of bits. A step
removes the head bit, advances the program, and if the bit was 1 appends
two copies of the program bit just passed. Halt on the empty queue.

**Stream.** Write every bit ever in the queue as one word `w`, the start
word first. The bit at position `t` is read at time `t`, against `p_t`. So
`w = start ++ concat over t with w_t = 1 of (p_t p_t)`, and the machine
halts when the reader catches the writer.

**Generations.** Call the start word generation 0 and the bits appended
while reading generation `g` generation `g + 1`. From generation 1 on every
generation is a doubled word `D(y)`. On the halved words the rule is

    y' = concat over i with y_i = 1 of (P_(psi + i)),   psi' = psi + |y|,

with `P_j = p_(2j) p_(2j+1)`. That is a cyclic tag system in which every
production has length exactly 2 (**uniform-2 cyclic tag**). It halts iff
some generation has no 1. From here on "bit" means a bit of `y`.

**Masks.** One level up again: generation `g + 1` is a word of pairs, one
pair for each 1 of generation `g`. Call the pairs letters, `o = 00`,
`b = 10`, `a = 01`, `d = 11`, and split the program into two tracks
`X_s = P_(2s)`, `Y_s = P_(2s+1)`. Then a letter read at `s` appends

    o: nothing     b: X_s     a: Y_s     d: X_s Y_s.

A letter is a mask on the pair of letters the program offers. The same
description holds at every scale (blocks of `2^h` bits). `b` and `a` are
two channels: a queue of `a` and `o` reads only track `Y`.

## 2. What cannot work, and why [hand]

**The doubling bound.** A block of width `w` holds at most `w` ones and
appends two bits for each: its children have width at most `2w`, with
equality only for the block of all ones, which carries no information. So
no simulation rewrites a symbol into three or more symbols of its own size
in one generation, and none doubles the width of a block that carries
information. (TPIMI grows by 5/4.)

**Blocks all of one width, all aligned, compute nothing.** Take blocks of
width `n`, every one starting at a multiple of `n`. Widths are kept only
if every block has weight 0, `n/2` or `n` in bits (in letters: nothing,
all `a`/`b`, all `d`). The heavy block is unique and appends the window it
stands on. A block of `a` and `b` letters read on the window `(L, R)`
becomes, letter for letter, `L_i` where it has `b` and `R_i` where it has
`a`: every bit of the block goes its own way by one of the four unary
functions, chosen by the phase. Bits of a block never meet.

So the data has to be in **how wide things are**: a thing of width not a
multiple of the period shifts the phase of everything behind it, and that
shift is the only way one part of the queue acts on another. (The `(4, 5)`
lane found the same for its System Z: "the only context is the number of
ones", `grill/system-4x5.md` section 4.)

**Garbage.** A production cannot be shorter than 2. "Nothing" is `00`, two
zeros that are read later and move the phase of what follows by 2. Any
encoding has to make its garbage a multiple of the period it disturbs, or
account for it.

`scripts/echo2/forms.py` [ran]: the echo form on a doubled queue agrees
with uniform-2 cyclic tag on 400 random systems, six generations each, and
uniform-2 cyclic tag with the letter form on the 249 of them whose period
allows it.

## 3. It is a Genera Tag system at every scale [hand]

Cut a generation into blocks any way at all. A block read at phase `theta`
appends the program text it selects, and moves the phase on by its width.
That is ais523's Genera Tag: symbols with widths, a position modulo `M`,
a production for each symbol at each position. Here the symbols are bit
blocks and the productions are selections from one text.

`lean/Utmost/GeneraTag.lean` has the case proved universal in this repo:
positions modulo 2, every production exactly two symbols. So the short
proof would be an embedding of that case: blocks `B_y` of width `0` or
`M/2` modulo `M` by the parity of `y`, with
`Sel(theta, B_y) = B_(y1) B_(y2)`.

**It cannot be done in one generation.** The children have width twice the
weight of the parent, and the parent's weight is less than its width
unless it is all ones. So `W(y1) + W(y2) < 2 W(y)` for every symbol that
carries information, and the symbol of least width has no children. (The
doubling bound again.)

**Two generations fit by count, three with the halt.** Widths `W`, then
`3W/2`, then `2W`: densities 3/4 and 2/3. The halt asks for more. Genera
Tag halts when the halt symbol appears; Echo Tag halts when the queue is
empty, so the halt symbol has to kill everything. It can: give its block a
width that is off by `kappa`, and every block read after it, in this
generation and all later ones, is read at a phase off by `kappa`. For
that to kill a block at once its ones and their shifts by `kappa` have to
be disjoint, so that stage has density at most 1/2, and the cycle is
three stages, for instance 1/2, 3/4, 2/3. The dense stages have to be
blind to `kappa`.

## 4. The crux: a position code moves a bounded distance a generation [hand]

Every code I tried for a symbol `y` among `k` is a fixed text with one
window that depends on `y`.

- **One-hot** (ones only in slot `y` of a zone): the block selects the
  table entry at its phase, any `2 |slot|` bits. A free lookup, but the
  result is `1/k` of a block wide, and the next generation has to make
  two whole blocks of it: growth by `k`, at less than 2 a generation.
- **One-cold** (ones everywhere but slot `y`): dense, and it appends the
  whole text less one entry. What depends on `y` is where the cut is and
  how heavy the missing entry was. In the generation after, everything
  behind the cut is displaced by at most twice that weight, `4 |slot|`
  bits. A hole that should mark `y1` among `k` slots has to travel up to
  `k |slot|`.
- **Radix** (one field per digit of `y`): each field looks up alone, so
  only products of functions of the digits come out.

So a lookup among `k` symbols costs either about `log k` generations of
growth inside the block, with as much filler dying elsewhere in it to
keep its width, or about `k` generations of travel. This is what large
`n` buys in ais523's proof for `n >= 68`: there one 1 appends a whole
symbol. At `n = 2` the construction has to contain a computation of the
transition table, not a copy of it. I have not proved that no code
escapes this; it is what the three families do.

## 5. The background that keeps everything [hand, ran]

In letters, take `X = b`, `Y = a` at every phase. Then `b -> b` and
`a -> a`: every word over `a`, `b` comes back unchanged, for ever. As an
echo program this is `1001` repeated. Against this background a program
is a list of exceptions, one pair `(X_s, Y_s)` for a phase `s`, read as
"what a `b` here becomes, what an `a` here becomes": keep, flip, remove
(`o`), or become `d`, which next time appends both tracks.
`scripts/echo2/background.py` runs each of these.

- **Removal takes two generations**: the letter becomes `o`, which still
  fills its place, and is gone the generation after. From then on
  everything behind it is one place earlier.
- **Influence runs one way.** A letter acts on another only by changing
  the number of letters before it, so only on letters behind it in the
  queue, and, through the length of the queue, on the phase at which
  every later generation starts.
- **The length of the queue is a clock.** A generation of length `N`
  starts `N` phases after the one before. At `N = 0` modulo the period
  every letter meets the same exception each time; at `N = 1` the program
  slides one phase a generation past every letter.
- **A `d` on `X = d` is a source**: it stays, and appends one letter of
  `Y` each generation.
- **One removal that nothing makes up for shifts every later read**, so
  a halt is one such removal and a background that kills at the shifted
  phase.

## 6. Three ways on, and what each still needs [open]

**G. Genera Tag, in lockstep.** Three generations to a generation, blocks
of fixed width at each stage, parity as a half-period. Needs the lookup of
section 4: an amplifier inside the block with filler that dies at the
same rate, at about `log k` further stages. The target is proved universal
in Lean and the halt is understood. The count of stages depends on `k`,
which is harmless.

**S. A one-way cellular automaton on the static background.** The queue is
a row of cells that never moves, the program is one cell wide (times a
few pages, turned by the length of the queue), and a cell acts on its
right neighbour by a removal before it and an insertion after it.
Influence one way is enough: one-way automata are universal. A proof
would be a finite check of one local rule. Needs the neighbour gadget,
which I have not built: the removal and the insertion both change the
cells that made them, and the cell has to come back to its own format.

**T. Sizes, as in TPIMI.** A long run of one pattern is multiplied each
generation by its density, and where it ends shifts the phase behind it by
its length modulo the period: multiply by a fraction, branch on a
residue. One thing found here: a run longer than the period meets the
whole program, so its factor is the program's average, the same in every
state. Only a pattern with the program's own period keeps a phase of its
own, and then alignment picks the factor. That is why TPIMI has colours.
Needs a machine on one number; ais523 left this open in 2019.

What a proof would be, on any of the three: a compiler from a model
already proved universal here, an invariant on generations, and the halt.
None of that exists yet.

**What it would be worth for the table.** By the count of
`grill/recut-2-symbols.md` 8.2 a two-symbol machine for 2-Echo Tag is 16
states, not 14: the second copy costs two. So a proof gives no cell by
itself. It would give a machine whose program is a string of bits with no
structure to decode, which is the thing the `(15, 2)` table spends its
states on.
