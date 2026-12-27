# Grill Tag on two symbols: working log

Started 2026-12-26, at a9's word ("yes please, let's try it"). Target: a
standard universal machine with **two symbols and at most fourteen states**
that simulates Grill Tag on spaced words with programs of weight `2^e`, so
that `SpacedGrillWitness.toUniform` makes it universal. `(15, 2)` (Neary and
Woods) is the smallest known. Background: `../14x2.md` section 6, `../8x3.md`.

Marks: **[hand]** argued by hand, **[ran]** a simulation was run here,
**[guess]**, **[dead]** a design that broke, with the point where.

Appended as the work goes; the latest state is at the bottom.

**Status (2026-12-26, kept current).** No machine. Every complete design on
Grill Tag that I can write by hand needs 17 states (section 4; the 16s of
section 2 each left something out). Nothing has been run. Three other
routes were costed and are no better (section 5). What is left are changes
of system (section 3, leads; section 6).

## 1. What is fixed [hand]

- **The system in letters.** A spaced word with the late 0 is a string over
  `A = 0` and `B = 1 0`. A run `n` is the commands `0^n 1`. Command 0 at `B`
  appends `B`; at `A` it does nothing. Command 1 at `B` turns it into `A` in
  place and appends `A`; at `A` it consumes it. The machine halts when a
  consumption leaves no letter. The queue always ends in `A`, so `B` is
  never last.
- **The register needs a marker and a value per bit** (`14x2.md` 6.1). With
  pairs `(m, v)`, `m = 1` on a live cell, the leftward sweep is `L_s` on `v`
  (write `s xor v`, go on as `M` of that) and `M_t` on `m` (1: go on as
  `L_t`; 0: turn). Four states, eight entries, all used. The left end is a
  real cell with marker 0.
- **The sweep has to run away from the word.** A consumed letter lies next
  to the front, so between the front and the register. Zeros are neutral
  only where a prefix XOR starts. A sweep toward the word would save the
  carry-back and meets the consumed cells last, where each one takes the
  running XOR. So the command comes out at the far end and is carried back:
  `R_t` on markers, `R'_t` skipping values, four states more.
- **Consumed letters are free** if a letter is two cells: the separator
  becomes a marker 1, the first cell of the letter a value 0, the second
  the new separator. `F_1` or `E_1` on the cell to be cleared can hand to
  `L_1`, whose entry on 1 writes 0 and moves left as `M_0`: the consumption
  is the first move of the next sweep.

So eight states go to the register before anything touches the word, where
`INV` spends four. `(15, 2)` spends eight on its whole program side.

## 2. Three complete designs, counted and not run [hand]

All three: register and consumed pairs `(1, v)`, a separator `0` on a marker
position, `R_t` reaching it with the command, `W`/`W'` walking back in pairs.

**(i) marker first.** Letters `A = 1 1`, `B = 1 0`, separator one cell before
the front letter. `R_t`/`R'_t` cross the queue for nothing (every marker is
1) and their entry on 0 at the end hands to `E_t` on the second blank, so
both commands have an append. The price is that the front letter's value is
its second cell: `E_t` reads the marker and `F_t` the value. States: 8, `E`
2, `F` 2, `W` 2, one more to go back and write a marker: **15**, with no
entry left for the halt, so **16**.

**C1 and C2: value read at once.** The front letter's marker is the
separator, so `E_t` reads the value. C1 has `A = (·, 0)`, `B = (·, 1)`; C2
the other way. Then the end of a crossing by `R_t` (marker position blank,
`E_t` on the next blank) is the same picture as a front letter of value 0,
and one entry serves both. That makes one append free and forbids the
other, which needs a crosser of its own (two states, three if it writes two
cells). C1: 8, `E` 2, `Z` 1, `W` 2, crosser 3: **16**, and the halt collides
(consuming the last `A` looks like appending an `A`). C2: 8, `E` 2, `Z` 1,
`Q` 1, `W` 2, crosser 2: **16**, with the halt at `Z` on 0.

Three routes, 16 each time. That agrees with the lane's "16 at the very
least" and is one more than Neary and Woods.

## 3. Where the states go, and what would have to change [hand]

Ten of the sixteen states walk over pairs: the sweep (4), the carry (4), the
return (2). Each is doubled by parity, because a state that crosses cells it
may not read needs a twin. A walker with one state exists only over a region
that is uniform in every cell it reads.

Two facts kept coming back:

1. **The end of the queue looks like a front letter.** Wherever `R_t` is
   also the crosser, the blank after the last letter and the separator are
   the same entry, so what follows the crossing is what follows the
   command at the front.
2. **No merge of the return with the sweep.** `W'`/`W` are `L_0`/`M_0` on
   cells that are `(1, 0)`, and differ only where a letter's value is 1. A
   queue whose value cells are all 0 would let the return be the start of
   the sweep (two states gone, and no stop at the separator), but then a
   letter has nowhere to keep its value.

Leads, none followed yet:

- **The front letter as the last cell of a sweep toward the word** [guess].
  If the sweep runs toward the word and skips zeros, it does not stop at
  the register: it takes the front letter as one more cell, `q := s xor q`,
  and leaves in the state of the new `q`. The carry-back (4 states) and the
  dispatch (2) are gone. But a consumed letter stays in the register, so the
  commands the next letter sees are a running XOR of the old ones. That is
  another system, not Grill Tag, and whether it computes is not known.
- **A walker of one state** needs a queue that is uniform in one phase. Not
  found.

## 4. Correction to section 2: the separator, and the halt [hand]

Section 2 let `R_1` write a 1 on the separator, as `INV` does, and forgot
that command 1 at `B` does not consume: `B` becomes `A` in place and the
separator has to stay. `INV` never meets this, because it has one cell a
bit and command 1 always moves on. Either `R_1` writes and the conversion
puts the separator back, or `R_1` does not write and the consumption sets
the marker itself; both cost a state.

The best I have, written out (C1 of section 2, `A = (·, 0)`, `B = (·, 1)`,
the front letter's marker is the separator, `R_1` writes it):

| state | on 0 | on 1 |
|---|---|---|
| `L_0` | `0 L M_0` | `1 L M_1` |
| `L_1` | `1 L M_1` | `0 L M_0` |
| `M_t` | `0 R R'_t` (left end) | `1 L L_t` |
| `R'_t` | `0 R R_t` | `1 R R_t` |
| `R_0` | `0 R E_0` (separator, or end of queue) | `1 R R'_0` |
| `R_1` | `1 R E_1` (the same, and writes the marker) | `1 R R'_1` |
| `E_0` | `0 L W` (`A`: nothing) | `1 R P` (`B`: append `B`) |
| `E_1` | `0 R Z` (`A`: consume; also after an append of `A`) | `0 L U` (`B`: now `A`) |
| `U` | `1 L W` (second cell of an appended `B`) | `0 R R'_1` (separator back, cross) |
| `Z` | `0 L W'` (back from an append) | `0 L L_0` (next letter's marker is the separator) |
| `P` | `1 R U` (end: marker of the new `B`) | `1 R P'` |
| `P'` | `0 R P` | `1 R P` |
| `W` | `0 L L_0` (separator) | `1 L W'` |
| `W'` | `0 L W` | `1 L W` |

Sixteen states (`M`, `R'` count twice), 32 entries, every one used, and
**no halt**. Consuming the last `A` leaves the same cells as appending an
`A` at the end of a queue (`1 0` then blanks), so `Z` on 0 cannot tell
them apart; the only difference is that no separator is left anywhere, and
the walk that would find that out ends on entries that are all taken. A
seventeenth state for the halt: **17**. The lane's estimate was 16 to 18.

## 5. Three other routes, costed [hand]

**5.1 One tape cell a bit in the queue** (a 1 as the blank, a 0 as `1`, the
end two blanks; scans for `00` in place of walks in pairs). The scans cost
the same two states each. Consumed cells then come one at a time, and the
sweep needs them in pairs `(1, 0)`: one cell shifts its phase. Plain zeros
as garbage are no better: the sweep's marker state turns at the first of
them. No design.

**5.2 The program as marked tokens, as in `(15, 2)`, with Grill Tag as the
system.** No count sweep and no restore at every entry, which is three to
five states off the program side; the pointer is the left scan's first
unmarked token, so the return and the pointer are one scan. What it adds:
the trip that carries a command must stop at the front letter, and the
scan that returns must pass it. The two cross the same cells in opposite
directions, a `00` lies on both phases, and a mark on one phase is seen by
both walks. Keeping the front letter's kind somewhere else (at the end of
the queue, or by the pointer) moves the problem to the consumption, which
has to find the front anyway. My counts for the variants are 15 to 17.

**5.3 `(15, 2)` without `K`.** `14x2.md` 2.2: decoding with `I` and `J` alone
gives a table of 14 states whose 28 entries are all instructions. A system
that halts when its word is empty would need no halting leaf, but the
machine still needs a halting entry, and an empty word reaches none that
is not in use. One entry short, as there.

## 6. Where this leaves two symbols [hand, guess where marked]

- On Grill Tag with a register in pairs: 17 states, by a table. With a
  token program: 15 at best, by a count. `(15, 2)` stands.
- What `INV` has and two symbols have not: the blank as a third value. It
  ends the register, separates the queue and ends the queue, and the
  halt is the one place where two of those meet. In binary the three are
  the same cell value as a letter, and each confusion is paid for with a
  state.
- [guess] A machine below 15 would run a system made for binary cells, as
  `INV` runs one made for three symbols. The candidate that fell out of the
  designs is section 3's: one prefix-XOR sweep toward the word that takes
  the front letter as its last cell. It has no carry-back, no dispatch and
  no separator, about ten states by count, and nothing says it computes.

## 7. The table of section 4, run [ran]

`../scripts/grill/recut-2sym/c1.py` is the table of section 4 with the
seventeenth state `X`: `W` on the separator hands to `X`, which starts the
sweep on a 0 and halts on a 1. A 1 stands left of the register's left end,
where nothing else goes; when the last letter is consumed no separator is
left, and the return walks the whole tape and finds it.

    0LC1LD_1LD0LC_0RE1LA_0RF1LB_0RG1RG_0RH1RH_0RI1RE_1RJ1RF_0LO1RM_0RL0LK_1LO0RF_0LP0LA_1RK1RN_0RM1RM_0LQ1LP_0LO1LO_0LC---

States in order `L0 L1 M0 M1 R'0 R'1 R0 R1 E0 E1 U Z P P' W W' X`; 33
instructions and the halt, every entry used (`utmost parse` reads it as 17
states, 2 symbols). It was right the first time it ran: 8 edge cases and
600 random systems (one to six runs of 0 to 3 with weight a power of two,
spaced words of up to five letters), 461 halt with the machine's queue
equal to Grill Tag's word and one more 0 at every consumption, 147 run on
past 60 dequeues and agree on every queue reached. 2 s.

This is a `(17, 2)` machine in a cell that is universal already. It moves
nothing; it makes the count of section 4 a fact about one table.

What I tried on it for a state [hand]: `P`/`P'` are `R1`/`R'1` except at the
end of the queue, where one writes the value of a `B` and the other leaves
an `A`, and the return passes that cell in a state that skips; `X` on 0 is
`L0` on 0, and `X` is there for the halt alone; `W'`/`W` are `L0`/`M0` except
on a `B`. Each pair differs in one entry that is used.

## 8. A system made for binary cells (2026-12-26, second pass)

a9 asked for the lead of section 3 to be tried. Two lanes on `(4, 5)` and
`(5, 4)` run beside this (`system-4x5.md`, `system-5x4.md`).

### 8.1 What the neighbours of Grill Tag are [read]

Read from the wiki source (`esolangs.org`, pages BIX Queue Subset, Echo Tag,
The Program Is Mostly Ignored, Symmetric Echo Tag; fetched today):

- Grill Tag is one of 45 "Core BIX Queue subsets". The page lists it as the
  only Core subset known to be Turing-complete. General cyclic tag is the
  subset `da f t`, with three commands.
- **Echo Tag** (ais523, 2018): a number `n`, a cyclic list of bits, a queue
  of bits. A step removes the first bit of the queue, moves on one place in
  the list, and if the bit was a 1 appends `n` copies of the list's bit.
  Halts on an empty queue. Two commands, every command consumes, and what
  is appended is the command.
- Echo Tag is proved universal on the wiki for large `n` only: an `m`-tag
  system with `p` symbols compiles into it with `n = pm + q`, `q` the length
  of a word that has every production as a subsequence. The construction is
  two encodings and is explicit. `n` grows with the tag system, so a
  machine with `n` built in needs one fixed universal tag system; the page
  gives `n = 68` from a 19-symbol one.
- `n = 2` and `n = 3`: the Echo Tag page says "believed" and "not formally
  proved"; the route goes through a language (TPIMI) whose own page says
  its author "has not formally proved this yet". So 2-Echo Tag is open.
- Cyclic tag with productions `1+0` is suspected universal with no proof;
  with productions `0*1` it is not universal.

### 8.2 What 14 states run for nothing [hand]

On the layout of section 2 (i) (a separator cell, then letters `(1, d)`),
with `R_t` writing the separator's marker for both commands:

    R_t on 0: 1 R E_t      E_t on 1: 0 R F_t      E_t on 0: t L W
    F_t on 0: 0 L L_0      F_t on 1: 0 R R_t      W, W' as before

with the eight states of the register. Fourteen states, 28 entries, all
used, no halt. It runs **1-Echo Tag**: remove a bit, and if it was a 1
append the command. The crossers are the carriers, the appended value is
the carrier's own bit, every command consumes, and nothing has to be put
back. That is the system these cells are made for, and its queue cannot
grow.

Growth needs a second cell per step: `n = 2` is two more pairs at the end
(four writes, and a loop through `R_t` and `E_t` that has no way to stop
after two), or a letter that stays for two commands (a half-used mark,
which is the conversion of section 4 again). I count 16 either way, and
2-Echo Tag is not proved universal in any case.

### 8.3 The candidate of section 3, defined and probed [hand, ran]

Taking the lead literally, there is no place for a separator, so the whole
tape is one register in pairs `(1, x_j)`. A sweep is a prefix XOR over all
of it, and what the machine does at the end depends on the value it leaves
in the last cell. The simplest rule (a new cell `0` joins when that value is
0) was run from 12 starts (`sigma.py` in the session scratch, not kept):
the last-cell stream has 1s at density one half in every window of 500 for
most starts, and the length grows at half a cell a step.

What it is [hand]: with `y_j(t)` the value of cell `j` after sweep `t`,
`y_j(t) = y_j(t-1) + y_{j-1}(t)`. That is Pascal's rule mod 2 on a wedge,
and the only nonlinear thing is the time each cell joins. Cell `j` carries
a polynomial in `t` of degree below `j`, so its period is the next power
of two above `j` and grows with the tape. Information moves one way, from
low cells to high. Nothing in it is a queue, a pointer or a program, and I
see no encoding to start a proof from. **Dead as a route here**: it may or
may not compute, and nothing found says how to show it.

### 8.4 Why a consumed letter cannot stay in the register [hand]

The lead kept the register and let consumed letters join it. A cell that
sits after the register's last cell holds the running XOR over time of the
command stream `c`: it integrates. After `k` consumptions the front letter
sees `I^k c`. A register of `2^e` cells gives a `c` of period `2^e`
because `c` is a polynomial of degree below `2^e`; each `I` raises the
degree by one, so the program does not come round again. Zeros that the
sweep skips do not integrate, but then the sweep has no way to know the
front letter from a register cell, and what it costs to tell is the
separator and the dispatch of section 4. The sweep toward the word saves
the four carry states and pays six for the walk back to the register's
far end (queue, zeros and register are three regions, each in two
phases). Worse than section 4.

### 8.5 What the letter system already is [hand]

Write a Grill word in differences, `d_i = a_i xor a_{i-1}`. A spaced word
becomes a string over `0` and `11`. Removing the first bit is: take `d_1`,
XOR it into `d_2`. The appendant `0 (1 0)^n` becomes `0 1^{2n}`. So in
differences Grill Tag appends unary runs, and "a `B` turns into an `A` in
place" (section 1) is the XOR of the removed cell into its neighbour. The
letter system of section 1 is Grill Tag in differences with `11` written
as one letter. The XOR dispatch the lead hoped for is already what the
table of section 4 does at `(E1, 1)`. There is no further system hiding
behind it.

### 8.6 Things found on the way [hand, none run]

- **Two passes make a rotation.** A difference pass to the right
  (`new_j = old_j xor old_{j-1}`) then a suffix-XOR pass to the left give
  `x'_j = x_{j-1} xor x_N`: the register turns by one cell, with period
  `N + 1` for any `N`, and the command is in the state at the near end
  with no carry. In pairs it is 4 + 4 states, the same eight as sweep and
  carry.
- **A sweep that writes the running XOR before each cell** moves the
  register one pair along and leaves a pair `(1, 0)` behind it, which is
  an appended `A`. With the append one step late, a run gives
  `f(1) f(0)^n = A B^n`, the grill itself and no late zero. It needs the
  register beyond the end of the queue and a second kind of pass for
  letters that append nothing: 18 by count.
- **Why one command gets its append for nothing and the other does not.**
  The blank after the queue is the pair `(0, 0)`, which is a front `A`.
  Command 1 consumes a front `A` by making it `(1, 0)`, and at the end of
  the queue the same two entries append an `A`. For command 0 the same
  identity asks `(E0, _)` to do nothing at the front and to write a `B` at
  the end. That one entry is why `P`, `P'` exist. A system in which
  command 0 turns a front `A` into something would not need them, and
  none of the ones I wrote down (`A` becomes `B`; `A` appends `B`) is
  Grill Tag under any recoding I can find.

### 8.7 Grill Tag on the chassis of `(15, 2)` [hand, not run]

`14x2.md` section 0 has the table. Its cells are pairs whose first cell is
`c` at rest; a unit is `cb`, a separator `bb`, a used pair has first cell
`b`, and every scan looks for a `cc`. Read as a Grill machine:

- A unit at the front is found by the right scan, cleared, and the count
  sweep `D/E/F` hides tokens up to the next counter. That is letter `A`:
  consumed, one run skipped.
- A `bb` at the front hides what follows, so the scan runs to the end and
  appends its free unit, and the left scan starts printing the run at the
  pointer. The free unit is the leading `0` of the grill. That is letter
  `B`, if the tokens print `bb` pairs and the restore then clears the
  `bb`, after which `E` counts one more run (the `0` of `1 0`).
- The pointer stays where it is if the restore does not clear marks
  (`N/b` writes `b`).

Where it breaks:

1. The restore walk stops at the first first cell that is `c`, so a `bb`
   must be followed by a unit. With `B = bb` alone two `B`s in a row are
   consumed back to front. `A = cb cb`, `B = cb cb bb` with tokens moved
   one run along fixes the order and the run count, and then the
   appendant needs unit prints as well as half separators: all three
   leaves, so `K` stays. Fifteen states.
2. A program on tape is used once. Coming round again needs the marks
   cleared, which is the walk that clears, beside the one that does not:
   two more states.
3. An empty queue is found as a `cc` at the front, and the table takes it
   for a front `B` made of nothing and prints the run. The halt needs a
   look at one more cell: one more state.

So 18 by count, against 17 for the table of section 4. The pointer in
marks costs what the register costs.

### 8.8 Where the second pass leaves it

No system came out of this that is both cheaper to run in two symbols and
universal by anything proved here. The candidate of section 3 is linear
with a boundary rule and gives nothing to hold (8.3); what was hoped of
it, the XOR at the front letter, is already in the letter system (8.5).
The systems a 14-state table does run are 1-Echo Tag, which cannot grow
(8.2), and Grill Tag over a program read once (8.7). Three ways of
holding a cyclic program in two symbols are now costed: a register in
pairs (17, run), marked tokens with a pointer (18, count), and the
indexed entries of `(15, 2)` itself (15, the published machine). The
difference between 15 and the rest is that an indexed entry is cleared
and found again every cycle, so the walk that clears is also the walk
that finds the front.

[guess] What would move the column is a way to make a program come round
that is neither a sweep over stored bits nor a walk that clears marks.
Echo Tag at `n = 2` would be one, if it is ever proved universal: its
program is a list of bits and its machine needs no dispatch.
