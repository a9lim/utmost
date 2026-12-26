# Recut for (4, 5) and (5, 4) with skip tag and no padding

Status (2026-12-25, final): **no machine at `(4, 5)` or `(5, 4)`.** The two
changes bring the count to 22 entries, not 20. What ran: `S55`, five states
and five symbols, 22 entries, agrees with Grill Tag on 616 systems (section
6; `(5, 5)` is already universal, so no cell moves); `T45b`, four states and
five symbols, all 20 entries used, is `S55` without the state that appends
the 0 and agrees with that description on 300 systems. What is missing at
`(4, 5)` is one crossing state, three entries, against one entry to spare
(section 8). `(5, 4)` was argued by hand only and no table for it ran.

Marks: [ran] run on the bench, [hand] argued by hand only, [open] not settled.

## 0. Bench [ran]

`../scripts/grill/recut-45-skip/bench.py` sits on `recut-45/harness.py`
(`Design`, runner, Grill Tag reference, register encoder) and
`recut-3/g38.py` (`mu`, `prepare`). `skip_check(design, runs, word)` compares
a machine's queue at each of its dequeues with `mu(Q) ++ [0]` (or `mu(Q)`,
`lag=False`) of the reference. Self-check: `G38` reproduces, spec equal to the
one in `recut-3-states.md`, 11 small cases agree.

## 1. Recount of the first lane's job table under the two changes [hand]

Section 7 of `recut-4-5-states.md`, with padding gone and the inverting
crosser replaced by a second appending crosser (skip tag: `1^n 0`):

| job | entries |
|---|---|
| register | 7 |
| return over the word | 2 |
| crosser that appends a 1 | 3 |
| crosser that appends a 0 (was: invert only) | 3 |
| head: read, set the mode, halt | 3 |
| catch command 1 before the word | 2 to 4 |
| mode visible to command 0 | 0 to 2 |
| padding | 0 (was 2 to 4) |

Sum: 20 at the least, which is the whole of `(4, 5)` or `(5, 4)`. So the two
changes bring the count from 22 to the size of the cell, with nothing to
spare: every entry has to be used and one is the halt.

Closest starting points: `M46` (23, pointer symbol `M` is the sixth symbol)
and `G38` (23, case toggle needs four word symbols). Neither fits as is.

## 2. Skeleton T: the form toggle shared with the register [hand; T45a ran]

Idea found while recounting: G38's case toggle (`R` raises, `L` lowers) can
use the *register's own symbols* as the second case, if the register is
written so that `L` changes form too.

- Two forms: A = `0 1`, B = `S T`. `L` toggles the form of every cell it
  passes, moving left (`0->S, 1->T, S->0, T->1`), and turns on the blank.
- `R0 R1` on B-form: prefix XOR, writing A-form (`R0 S->0 R0`, `R0 T->1 R1`,
  `R1 S->1 R1`, `R1 T->0 R0`). So the register is A-form when the head
  leaves it to the right and B-form when `L` has passed: 7 entries, and
  `L`'s two entries on `0 1` are at once G38's "mark" entries.
- Right of the register: word cells are A-form at rest. An `R` state
  crossing them writes B-form; `L` lowers them back. A cell no `R` state
  crossed is A-form when `L` meets it, so `L` turns it into B-form: a mark.
- A B-form cell standing in the word region is an **XOR gate for free**
  (register entries): `R_c` leaves it in state `c xor g`, writes that bit in
  A-form, and `L` re-marks it. `c = 0` keeps the gate and leaves in state
  `g`; `c = 1` toggles it.
- Head read by the bounce of G38: `(Q, gate) -> x R L` puts `L` on the head
  cell, which `L` marks; the new gate is the head's bit.

Count in `(4, 5)`, states `L R0 R1 Q`, symbols `_ 0 1 S T`:
register 7; `L` on `S T` 2 (return); `R0` on `0 1` 2 (cross);
`R1` on `0 1` 2 (catch command 1 on the first garbage cell: become `Q`);
`Q` on `0 1` 2 (cross); `Q` on `S T` 2 (command 1 at the gate);
`(R0,_) (R1,_) (Q,_)` 3. Total 20, the whole cell.

With gate `S` closed, `T` open: `c=0` closed crosses as `R0` and does nothing
at the blank; `c=0` open leaves the gate as `R1`, becomes `Q` on the head
cell, crosses, appends a 1; `(Q,T)` closes the gate; `(Q,S)` bounces.

**What it lacks [hand].** (a) a third behaviour at the right end: nothing /
append 1 / append 0 are three, and the crossers that reach the blank are
`R0` and `Q` (`R1` reaches a blank only straight from a gate). (b) the halt:
the bounce on an empty word puts `L` on a blank, which is the register's
turn, and `R0`, `L` then bounce between two blanks for ever.
So Skeleton T as it stands runs "skip tag without the zeros". Next: run it
to confirm the toggle machinery, then look for (a) and (b).

**T45a [ran].** `designs.py T45a`: Skeleton T exactly as above, 20 entries,
no halt, spec `0RB3LA4LA1LA2LA_0LA3RB4RB1RB2RC_2LA3RD4RD2RC1RB_2LA3RD4RD3RA3LA`.
Trace on runs `[1,1]`, word `101`: dequeue, open trip appends a 1, stop,
idle run, dequeue, all as designed; the register in toggle form puts out the
commands; garbage grows as A-form cells and is crossed and restored. So the
toggle machinery works. The language is skip tag with no 0 ever appended, so
it is not a simulation of anything; kept only as the base.

## 3. Hand analysis of ways to complete Skeleton T [hand]

Each line is a variant thought through to the entry that breaks it. None was
run, because each breaks before a table exists.

- **End marker `E` in B-form after the word.** `E = T` sends an `R0` crosser
  to `(R1,_)` and frees `(R0,_)`, `(Q,_)`; a bounce on an empty word then
  destroys `E`, and the next command reaches a blank in a state that can be
  the halt. But a `Q` crosser meets `E` with the entry `(Q,T)`, which is the
  entry for command 1 at a gate `T`; the two jobs (append at the end, close
  or dequeue at the gate) want different writes, and what an `R` state
  leaves on `E` is A-form, which `L` turns back into B-form: the appended
  cell cannot be A-form. `E = S`: same with `(Q,S)`.
- **XOR gate with both `R0`, `R1` crossing and `Q` returning from the right
  end (Skeleton W, 18 entries, 2 spare).** `Q` finds the gate as the first
  A-form cell on its way left, for free. But what a command does then
  depends only on `c xor g`: `(c=0, closed)` and `(c=1, open)` are the same
  trip. The language it runs is "mode A: 0 appends, 1 reads; mode R: 0
  reads, 1 appends", which is not skip tag (a closed run would read `n`
  cells). [open] whether that language is universal by another compile; not
  pursued.
- **Inversion to get the second symbol** (crossings may invert for free).
  All-inverting trips give alternating blocks; a block of odd length leaves
  the word inverted (the first lane's obstacle), and even blocks `(10)^n`
  lack the odd 0. Frame bookkeeping fails as before. Skip tag needs `1^n 0`,
  which is not alternating.
- **Three gate forms** (no gate / `S` / `T`): the no-gate form adds no new
  entry at the right end, and the head is lost in it.

What every variant of T lacks is the same: closed `c=0` necessarily crosses
to the right end (the gate `S` is transparent, the gate `T` hands over to
the `Q` crosser), so "nothing" takes one of the only two end entries that a
crosser reaches, and append-1 and append-0 cannot both have one.

## 4. Skeleton V: zeros in B-form, so `R0` has a wall [hand]

Word alphabet `1` (A-form) for a one and `S` (B-form, transparent to `R0`)
for a zero. Then `0` (A-form) is not a word symbol and `(R0,0)`, `(R1,0)`,
`(Q,0)` are free. `L`'s toggle pairs `0 <-> S` and `1 <-> T`, so the bounce
turns a read zero `S` into `0`: a **wall** on which `R0` turns back
(`(R0,0) -> 0 L L`), one entry and no trip. Both end entries are then free
for the two appends:
- pointer `P = 1` after the register, garbage `S^k`, then the gate;
- `c=0`: `R0` crosses `P`, passes the garbage, turns at a wall;
- `c=1`: `(R1,1)` at `P` becomes `Q`, `(Q,S)` passes garbage,
  `(Q,0)` at the wall bounces (dequeue), `(Q,T)` at an open gate
  `-> S R R0`: the `R0` crosser appends the 0 (`(R0,_) -> S L L`) and `L`
  turns the `S` it left on the gate into the wall. Open trips go
  `R0 -> T -> R1 -> (R1,1) -> Q` crosser, `(Q,_)` appends a 1.
18 entries, 2 spare (`(R1,0)`, `(R1,_)`).

**Where it breaks.** The bounce turns a read one `1` into `T`, a trap:
`R0` leaves it as `R1`, and `R1` lands on the next unread cell. If that is
a zero `S`, the XOR entry `(R1,S)` rewrites it (`S -> 1`, re-marked `T`) and
runs on. A run of `j` zeros after the gate then behaves as `j` more register
cells: it counts the open trips instead of staying put. Any alphabet has
this: the word needs two symbols `R0` can pass, the bounce maps them through
`L`'s pairing, and `{1,S}` gives `{T, wall}`, `{0,1}` gives `{T, S}` (no
wall), `{0,S}` gives no mark at all. A trap must be followed by an A-form
cell, and a B-form zero cannot promise that (blocks of zeros).
Also no halt: the bounce on an empty word puts `L` on a blank (the
register's turn) and `(R0,_)` is the append.

## 5. More hand variants, and where they converge [hand]

Written before running the next two designs; each line ended at a named
entry.

- **Kept head with a peek** (mark `0`, `Q` looks at the cell after it): the
  peek costs `Q` its two word entries for command 0 alone; command 1 needs a
  second peeker or has to recombine the command (left on the mark) with the
  peek result, which is four cases for one returning state.
- **Reversed layout with the toggle** (sweep away from the word): register
  10, and no state is left that can cross the word (the `L` states' A-form
  entries move left).
- **`Q` as the reader (T')**: garbage `S^k` (free for `R0`), pointer `P`,
  `Q` walks `S`, reads the head directly (`(Q,0)`, `(Q,1)`), `(Q,T)` steps
  over an open gate, `(Q,_)` halts: command 1 complete in 6 entries with the
  halt. But then no state crosses the word for an append.
- **Flip-flop on the cell after a trap** (a B-form zero after the gate `T`
  is toggled by every open trip, so trips alternate between an `R1` and an
  `R0` continuation, which would write `1 0 1 0 ...` by itself): confined
  only if the cell after it is A-form; a run of `j` zeros is a `j`-cell
  counter with exit pattern depending on `j`.
- **Grill Tag proper with the pads on the tape, `R0` walled on `0`
  (G45)**: on spaced words `R0` meets a `0` within two cells of a closed
  gate, so closed `c=0` costs no end entry; a pad after every one makes the
  trap safe (`R1` always lands on a `0`); `(R0,_)` is reached only when the
  word is empty and can be the halt; `(Q,_)`, `(R1,_)` append the pair
  `1 0` in one trip. All 20 entries placed, and what is appended per run is
  `(10)^n`: the odd `0` of the grill is missing, and it has to come from a
  trip started by command 1, which ends on the same entry `(Q,_)`.
- **(3, 7) with the toggle** (one = `X`, toggled to `Y`; zero = `S`, toggled
  to the wall `0`; gate letters with free entries for `R0`, `R1`): `R1` has
  to cross the word to append the 0 and cannot pass a B-form zero.
- **(5, 4)**: the toggle needs two A-form and two B-form symbols, so it does
  not exist with four symbols; nothing new found beyond the first lane.

**Where they converge.** Every (4, 5) variant places 19 or 20 entries and
lacks one *right-end behaviour*. The appends need two (a 1 and a 0, or a
pair and a single), each needs its own crossing state with both word
entries and a blank entry, and the states are: `L` (return), `R0`, `R1`,
`Q`. `R1` cannot cross: its word entries are the catch of command 1 on the
garbage (which must be A-form, since a B-form cell is rewritten by `R1`),
and the same two entries are where `R1` lands after a trap. So the crossers
are `R0` and `Q`. `R0` is the state command 0 arrives in, so either closed
`c=0` runs it to the right end (and its blank entry has to do nothing) or
`R0` is walled on a word symbol (and cannot cross). `Q` is then the only
crosser with an append, and every trip ends on `(Q,_)`.

## 6. The walled skeleton: `T45b` and `S55` [ran]

Section 5's wall, turned round so that it needs no pads: garbage is A-form
`0`, and `R0` crosses `0` and turns back on the first unread `1`. Skip tag,
queue `mu(Q) ++ [0]`, tape `_ REG 0^k G queue`, gate `G` in B-form (`S`
closed, `T` open), start state `L` on the left blank.

| entries | job |
|---|---|
| `L` on `0 1 S T _`; `R0 R1` on `S T` (9) | toggle register and return |
| `R0 0 -> S R R0` | cross garbage and unread zeros |
| `R0 1 -> 1 L L` | wall: closed, command 0 does nothing |
| `R0 _ -> halt` | closed and only zeros left, or the bounce found no cell |
| `R1 0 -> S R Q`, `R1 1 -> T R Q` | catch command 1 on the garbage; hop the cell after an open gate |
| `Q 0 -> S R Q`, `Q 1 -> T R Q`, `Q _ -> 1 L L` | cross, append a 1 |
| `Q S -> S R L` | command 1, closed: bounce, `L` marks the head |
| `Q T -> ...` | command 1, open: the stop |

That is 19 with `(R1,_)` never reached (the lag cell is always there). The
stop has to close the gate **and append a 0**, and the only state that
reaches the right blank with an append is `Q`.

- **`S55`**, `(5, 5)`, 22 entries: `Q T -> 0 R C`, and a fifth state `C`
  crosses (`C 0 -> S R C`, `C 1 -> T R C`) and writes the 0
  (`C _ -> 0 L L`). `(R1,_)`, `(C,S)`, `(C,T)` unused.
  `0RB3LA4LA1LA2LA_---3RB2LA1RB2RC_---3RD4RD2RC1RB_2LA3RD4RD3RA1RE_1LA3RE4RE------`
  `cargo run -- parse` accepts it (5 states, 5 symbols, halt). `test.py`,
  9 s: 16 edge cases (empty word included), 300 random systems on spaced
  words encoded as they are (206 halt in both, 94 agree for 150 Grill Tag
  steps), 300 on arbitrary words through an encoder that first runs
  `len(word)` Grill Tag steps (171 halt, 129 run on); 21,847 dequeues
  compared; program weights 1 to 32; the three unused entries never
  reached. Relies on: weight a power of two (no padding), and each 1
  followed by a 0 in the word (or the preparing encoder). It uses none of
  the facts about compiled programs. It halts a little before Grill Tag
  does, when the gate is closed and only zeros are left.
- **`T45b`**, `(4, 5)`, 20 entries, none unused: the stop only closes
  (`Q T -> S L L`), and `(R1,_)` appends a 1 when the queue has run out
  behind an open gate, which happens once no 0 is ever appended.
  `0RB3LA4LA1LA2LA_---3RB2LA1RB2RC_2LA3RD4RD2RC1RB_2LA3RD4RD3RA3LA`
  Parses. It is not a simulation of Grill Tag: `test.py` checks it on 300
  random systems against a model at the level of commands that is `S55`'s
  with the appended 0 left out (139 halt, 25,097 dequeues compared). So the
  whole difference between the near miss and a machine is that one append.

## 7. Last attempts to find the 0 inside four states [hand]

- **Every stop entry tried.** `(Q,T)` can go right as `Q` or `R1` (both end
  on `(Q,_)`: a second 1), right as `R0` (walled: nothing, or the halt),
  or left (nothing). No fourth state reaches the right blank.
- **A 0 from closed command-0 trips** (`T45a` with `R0 _ -> 0 L L`, all 20
  entries, no wall). It runs a different system: a 1 read at run `i`
  appends `1^(n_i) 0^(n_(i+1))`, a 0 read at run `i` appends `0^(n_i)`. It
  agrees with skip tag only if every run read on a 0 is empty and every run
  after a 1 has length one. No program that computes can give that: some
  run of positive length has to be read on a 1 at one time and on a 0 at
  another. No halt either: the bounce on an empty word leads into the same
  append. [open] whether that system is universal on its
  own; not pursued, it is a research question and not a recut.
- **End marker in B-form**, so that `Q` meets `(Q,S)` or `(Q,T)` at the
  right end: those are the gate entries, and both are taken.
- **Appending next to the register** (a sweep that shifts the register by
  one cell leaves a cell behind for free): then the read end is the far
  end, and the bit read there has to come back in the state, two return
  states.
- **Plain register in `(4, 5)`** (word `a b`, gate `0`/`1`, `R0` walks `0`
  and `a`, wall on `b`, open gate `1` flips `R0` to `R1` for free): also 19
  entries placed and one spare, and it lacks more than `T45b` does: no
  state can mark the head (the toggle's `L` did that), as well as the 0.
- **`(5, 4)`**: with four symbols the register cannot share its symbols
  with a second form, so the word needs a separator, and after it two
  states with four entries each have to cross (4), append (2), find the
  gate and dequeue: with `0 1 X` every symbol is crossed by the crosser,
  so no symbol can be a wall. Pads written as `X` (`one = 1 X`) give `R1`
  a free entry behind a 1, but it is the same entry as the catch at the
  separator. No table reached the bench.

## 8. Why not: the account

**Lowest count that passes the bench: 22, in `(5, 5)` (`S55`).** Lowest
count of a table in an open cell: 20 in `(4, 5)` (`T45b`), which does
everything except append the 0.

Section 1 counted 20 by letting jobs share entries that cannot. Three
places where sharing fails, all on the toggle skeleton, which is the
cheapest found:

1. **The two appends cannot share a crosser.** Appending is "walk right to
   the first blank and write": two word entries and a blank entry per
   symbol written, 6 for two symbols. A single crosser would need the
   symbol to write on the tape at the right end, and every way of putting
   it there is itself a crossing.
2. **The crossers cannot be the register's states.** `R1` cannot cross:
   its two entries on A-form cells are the catch of command 1 (A-form,
   because `R1` rewrites a B-form cell) and its landing after an open gate.
   `R0` is the state command 0 arrives in, so behind a closed gate it must
   do nothing: either it is walled on a word symbol (then it is no
   crosser), or it crosses and its blank entry is spent on "nothing" (then
   there is no halt: `T45a`). So the only appending crosser among four
   states is `Q`, and a second one is a fifth state.
3. **The halt and "nothing" compete for `(R0,_)`**, which is why the wall
   is needed at all; with the wall the halt is free and the count is
   19 + 3.

So the two changes do pay (padding gone, inversion gone: 22 entries where
`M46` and `G38` have 23), but the bill is 22 and `(4, 5)` holds 20. A fifth state lands in `(5, 5)` and a
sixth symbol in `(4, 6)`, both universal already.

What would change this: a queue coding in which the two appended things
are one walk with one ending (no such coding was found: pairs alone carry
no information, section 5), or a universal system whose appendants are
unary without a separator (the system of section 7, second item, is the
candidate the 20-entry table already runs).

Ran: `bench.py` self-check on `G38`; `T45a` trace; `test.py` (`S55` against
Grill Tag, `T45b` against the command model; `cargo parse` on both). By
hand only: sections 1, 3, 4, 5, 7, the three points above, and everything
said about `(5, 4)`.
