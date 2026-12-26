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
