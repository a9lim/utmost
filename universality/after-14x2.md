# After `(14, 2)` and `(4, 5)`: what the bit queue offers the other cells

2026-12-27. Two machines of `haskallcurry/UTMs` arrived in one day, the
`(14, 2)` in the morning ([`14x2.md`](14x2.md), section 7) and the `(4, 5)`
in the afternoon ([`4x5-machine.md`](4x5-machine.md)). Both run the same
system, a queue of bits in which both bits append. The question here is
whether that system, or the way it was used, moves any of the cells still
open below the antichain: `(3, 7)`, `(7, 3)`, `(5, 4)`, `(13, 2)`,
`(2, 12)`.

Short answer: it moved `(4, 5)` and, as far as this note gets, nothing else
yet. At `(3, 7)` and `(7, 3)` the bit queue fits in 21 entries, the same as
Grill Tag, and again there is no entry left for the halt. What is new is a
way to pay for the halt with the system and not with the table: seven tables
with 20 instructions and a halt are run below, each for a queue system whose
universality is open. `(5, 4)` has no table at all.

Marks: **[ran]** run here (`scripts/after-14x2/strict.py`, about 20 s, seed
14; `scripts/binary14/check45.py`), **[hand]** argued by hand, **[open]**
not settled.

## 0. The trick, in parts

1. **A system in which both bits append.** Commands `A` and `D` come off a
   prefix-XOR register. A run reads one bit and adds `k` copies of `1` for a
   `0` and of `0 1` for a `1`. No bit is skipped, so the machine needs no
   second kind of trip for a word of odd length, which is what Grill Tag
   costs every table here ([`grill/recut-few-symbols.md`](grill/recut-few-symbols.md)).
2. **A word in one cell.** A digit holds `1` or `0 1`, so an append writes
   one cell either way.
3. **The gate remembers the bit** (the `(4, 5)` only). The delete comes
   first and leaves the bit it took on the tape as the form of one cell; the
   appends that follow pick it up as they pass. Nothing is carried from the
   front of the queue to its end except by the state that was going there
   anyway.
4. **The digit test is the return state.** On a toggle layout the state that
   goes left raises every low cell. Stepping onto the first digit in that
   state makes it the new gate, closed or open by its value, with no entry
   of its own.
5. **The halt is the turn.** A delete on the empty queue leaves the return
   state on a blank, which is the entry of its turn at the left end. If the
   turn goes into a state that reads a blank nowhere else, that blank is the
   halt. In the `(4, 5)` this is `(A, 0) = 0RC` and `(C, 0)`, and it works
   because a fourth state `D` does the two jobs on a blank that `C` would
   otherwise have.

Parts 1 to 4 carry to three states. Part 5 does not.

## 1. `(4, 5)`: settled

The table is `T45a'` of [`grill/system-4x5.md`](grill/system-4x5.md) with
three entries changed, and the change that matters is the one section 6.5 of
that note names and does not examine: the two appends write each other's
digit. That turns System Z, which has a volume law, into the bit queue.
Details and the proof here: [`4x5-machine.md`](4x5-machine.md).

Worth keeping from it: the table was right and the system was one swap from
a universal one. The same may be true of the tables below.

## 2. `(3, 7)`

### 2.1 The bit queue with a gate fits in 21 entries, with no halt **[ran]**

The layout of the `(3, 8)` ([`3x8.md`](3x8.md)) without its end mark `W`,
columns `_ 0 1 s t S T`, states `L R0 R1`:

    G37   0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB5LA4RB_3LA2RC1RB5RC6RC5RA3RC
    X37   0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB3RB4RC_3LA2RC1RB5RC6RC5RA5LA

`G37` is Grill Tag on spaced words, 21 entries and no halt
([`3x8.md`](3x8.md), section 7). `X37` is `G37` with three entries changed,
`(R0, S)`, `(R0, T)` and `(R1, T)`, and runs the bit queue with the gate of
the `(4, 5)`: `s` is the bit `1`, `t` the bits `0 1`, the gate `T` one more
`1` in front. On 1,500 random command strings it agrees with the reference
queue after every command (1,186 runs to the limit of 150 commands, 314
until the queue is empty), and all 21 entries are read.

So the relation of `X37` to `G37` is the relation of the `(4, 5)` to
`T45a'`, and parts 1 to 4 of section 0 are all in it. Part 5 is not: `R1`
reads a blank at the end of the queue to append after an open gate, `R0`
reads one to append after a closed gate, and `L` reads one to turn. A delete
on the empty queue ends in `(R0, _)`, an append. The halt would be a 22nd
entry.

### 2.2 Giving an entry to the halt **[ran for the table, open for the system]**

    SG37  0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB---4RB_3LA2RC1RB5RC6RC5RA3RC

`G37` with `(R0, S)`, command 0 at a closed gate, as the halt. In Grill Tag
that event is "a 0 has been read and the run goes on", which does nothing.
With the halt there the system is *strict* Grill Tag: a 0 may only be read
where the run that follows it is empty. The table agrees with that system on
1,500 strings (1,364 to the halt, on the command where the reference halts).

Whether strict Grill Tag is universal is **[open]**. The translation from
Genera Tag in `lean/Utmost/GeneraToGrill.lean` reads zeros at live runs all
the time, so it does not carry over as it is.

Giving `X37` an entry in the same way does not look useful **[hand]**. With
`(R1, _)` as the halt only bits `1` may be appended to, every digit made is
a `0 1`, and the queue is one number: the count of digits, sent to an affine
function of itself with one slope for every residue. With `(R0, _)` only
bits `0` may be, and no `0 1` is ever made.

## 3. `(7, 3)`

### 3.1 Where the entries go

The layout of `INV` and `FOLD` ([`8x3.md`](8x3.md),
[`grill/recut-7x3.md`](grill/recut-7x3.md)): the register is swept away from
the queue, columns `_ 0 1`, states `L0 L1 R0 R1 E0 E1 W`. `FOLD` is Grill
Tag in 21 entries with no halt. The bit queue on the same layout is 21
entries too **[hand]**: 12 for the register and its exits, 2 at the far end,
4 on the first cell and 3 for the return. The gap layout of the `(14, 2)`
itself, with the sweep toward the queue, costs 25 or 26 in three symbols
**[hand]**.

### 3.2 An append that normalizes the first cell **[ran]**

In the bit queue on `FOLD` the delete is blind: `(E1, 0)` and `(E1, 1)` do
the same thing. If the append writes a fixed value `n` on the first cell as
it passes, a delete after an append only ever sees `n`, and the other entry
is free. It is then reached by a delete with no append before it on a cell
that is not `n`, and that can be the halt. Four tables, 20 instructions and
a halt each:

    N1   0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_0LF2RC2RD_2LG---0LA_0LA1LG2LG
    M1   0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_0LF2RD2RC_2LG---0LA_0LA1LG2LG
    N0   0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_0LF1RC1RD_2LG0LA---_0LA1LG2LG
    M0   0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_0LF1RD1RC_2LG0LA---_0LA1LG2LG

and the strict form of `FOLD` itself (the bounce as the halt), as `SG37` is
of `G37`:

    SF   0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_0LF1RD---_2LG0RC0LA_0LA1LG2LG

A run is `k` appends and a delete, on the first bit. What each table does
with it:

| table | bit `1`, `k ≥ 1` | bit `0`, `k ≥ 1` | `k = 0` |
|---|---|---|---|
| bit queue | `(0 1)^k` | `1^k` | deletes either bit |
| `N1` | `(0 1)^k` | `1 (0 1)^(k-1)` | deletes a `1`, halts on a `0` |
| `M1` | `1^k` | `0 1^k` | deletes a `1`, halts on a `0` |
| `N0` | `0 1^k` | `1^k` | deletes a `0`, halts on a `1` |
| `M0` | `1 (0 1)^(k-1)` | `(0 1)^k` | deletes a `0`, halts on a `1` |

Each agrees with its system on 1,500 random command strings, the queue
compared after every command and the halt by command and entry; every table
reads all 21 of its entries. Tallies (halt / limit of 150 commands / queue
empty): `N1` 1,074 / 338 / 88, `M1` 1,015 / 388 / 97, `N0` 1,072 / 361 / 67,
`M0` 1,107 / 339 / 54, `SF` 1,257 / 52 / 191.

So `(7, 3)` has tables with a halt. What it does not have is a proof that
any of these systems is universal. The word-queue compile of the `(14, 2)`
uses all four of "delete a `0`", "delete a `1`", "`2n` appends on a `0`",
"`2n` appends on a `1`" in their bit-queue form, and each table above
changes two of them.

### 3.3 What `N1` is **[ran for the first reading, hand for the second]**

`N1` is the nearest to the bit queue: the two agree whenever a `0` is read
at a run of exactly one append.

**As a queue of numbers.** Write a number `a` as `1 (0 1)^a`. Read at run `p`
of the cyclic list of runs `k`, it

- adds `k[p]` to the last number of the queue,
- appends the `a` numbers `k[j] + k[j+1] − 1` for `j = p+1, p+3, …, p+2a−1`,
- moves the pointer on by `2a + 1`,

and halts at the first such `j` with `k[j] = 0`. Checked on 12,912 numbers
read from random queues and programs, 1,413 of them halts.

**As Grill Tag.** Complement the bits. A `1` read at a run `k ≥ 1` appends
`0 (1 0)^(k−1)`, the grill of `k − 1`; a `0` at a run `0` does nothing. Those
are Grill Tag's two cases, with every run one longer. The two other cases
are where it differs: a `0` read at a run `k ≥ 1` appends `(1 0)^k`, which
puts `k` more ones on the grill at the end of the queue, and a `1` read at a
run `0` halts. So `N1` is Grill Tag with leaky zeros. A translation from
Genera Tag in which every zero is read at a run `0` and every one at a run
`≥ 1` would make `N1` universal as it stands; one that accounts for the leak
would do as well. Neither exists yet. In grill-shaped data every grill has
odd length, so the next one starts on the other parity, and a split of the
runs into "read on zeros" and "read on ones" cannot be by parity alone
**[hand]**.

All four are cyclic tag systems in which both bits append. In `N0` the
appendants are `1^k` for a `0` and `0 1^k` for a `1`, and ones never die.
`M1` conserves zeros, and splits into one iteration of constant slope for each
zero **[hand]**; it looks the weakest.

## 4. `(5, 4)` **[hand]**

Nothing fits. The toggle layout needs two digits in two forms, four symbols
besides the blank, and `(5, 4)` has three. Without the toggle the register
alone takes 8 entries (`L` on four symbols, two sweep states on two digits),
which leaves 12 for two more states and the two sweep states on the two
other symbols, one of them the halt. A delete fits in 5 (leave the register,
cross the gap, `1` to gap, `2` to `1`, halt on the blank). An append then
has 6 entries to cross the gap, read the first digit, carry that bit across
data made of the same two symbols and write one of two digits, and the
carry alone wants two states with three entries each. Making the first
digit special, which is what the gate does, needs a fourth symbol besides
the blank.

This agrees with the count of [`grill/system-5x4.md`](grill/system-5x4.md)
for Grill Tag, where both crossers were missing. A fit here would need the
blank to do a digit's work, as it does in the `(2, 13)`, or a register that
is not ais523's.

## 5. `(13, 2)` and `(2, 12)`

- `(13, 2)`: the `(14, 2)` uses all 28 entries, so a state has to go whole.
  Not probed here. The `(4, 5)` suggests where to look: its delete comes
  first and the gate holds the bit, where the `(14, 2)` carries the front
  bit to the end in the state, with two scanners (`A B` and `I J`). In two
  symbols a gate is a pattern of cells and not a symbol, so this is a
  redesign and not an edit **[open]**.

  *Settled from outside the same evening:* haskallcurry's `(13, 2)`
  ([`13x2.md`](13x2.md)). Neither a gate nor a carried bit: the push is
  chosen by the parity of the zeros in the queue, which the scanner counts
  on its way, and the halt is the pop on the empty queue. The system is a
  new one again, with its own universality proof.
- `(2, 12)`: not costed. Two states leave no return state apart from the
  sweep, so the toggle layout does not apply as it is; the open question of
  [`grill/recut-2x12.md`](grill/recut-2x12.md), one symbol short on Grill
  Tag, is where it stands.

## 6. What would move a cell

1. A proof that `N1`'s system is universal, or that strict Grill Tag is:
   either gives `(7, 3)` (and strict Grill Tag gives `(3, 7)` too, by
   `SG37`). The second reading in 3.3 is the place to start: a Genera Tag
   translation whose zeros fall on runs `0`, or one that books the leak.
2. A normalizing append on the `(3, 7)` layout, the counterpart of 3.2: not
   tried. `X37` has the gate where `N1` has the first cell. *Tried since:*
   [`strict-chase.md`](strict-chase.md) section 4 has three such tables
   (`D37`, `V37a`, `V37b`); two run systems too weak to be universal and
   the third is open.
3. One more double duty at `(3, 7)`: an entry of `X37` that could also be
   the append after an open gate would free `(R1, _)` for the halt, with the
   turn going into `R1` as in the `(4, 5)`. Not found **[open]**.
