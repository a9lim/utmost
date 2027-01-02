# A twelve-state standard universal Turing machine on a binary tape

The [eleven-state version](11x2.md) saves the lookahead state by
waiting for a sample to test for exhaustion.

Start in A on the first digit of the input word, a 0. The tape is blank
outside a finite interval. The machine has 23 move instructions and one
explicit halt, G on 0.

    1RC1RB_0RF0RA_1RE1RD_1RB1RC_0LK0RH_0RG0LK_---1LE_0RI1RH_0RJ1RI_0RL1RH_0LL1LK_0RA1LK

| state | 0 | 1 | job |
|---|---|---|---|
| A | 1RC | 1RB | read a value, carry 1 |
| B | 0RF | 0RA | read a marker, carry 1 |
| C | 1RE | 1RD | read a marker, carry 0 |
| D | 1RB | 1RC | read a value, carry 0 |
| E | 0LK | 0RH | sample, or turn at the far end |
| F | 0RG | 0LK | delete |
| G | halt | 1LE | test the cell after a zero |
| H | 0RI | 1RH | even number of zeros |
| I | 0RJ | 1RI | odd number of zeros |
| J | 0RL | 1RH | distinguish an isolated zero from the end |
| K | 0LL | 1LK | return |
| L | 0RA | 1LK | return after a zero |

The [Lean proof](../lean-upstream/Upstream/M12N2.lean) gives an
executable uniform encoder for all binary machines. It also gives one
fixed finite prefix for which halting from A with a variable binary suffix
is RE-complete under primitive recursive reductions.

The [thirteen-state machine](13x2.md) uses a parity queue, and the
[earlier twelve-state searches](12x2.md) tried to fit its queue into
24 entries. Here the queue and the program both change. The
[seven-state construction](7x3.md) supplies a program that grows by one
bit on each command and a way to program a queue by choosing sample
positions. Writing that program in pairs leads to a useful coincidence.
One bit of growth takes exactly **one cell from the data and one from
the blank tape on the left**.

## 1. Two runs

The following inputs share the program `QD^15`. Include the leading 0
under the head. Run from the repository root.

```bash
cargo run --release -- diff 1RC1RB_0RF0RA_1RE1RD_1RB1RC_0LK0RH_0RG0LK_---1LE_0RI1RH_0RJ1RI_0RL1RH_0LL1LK_0RA1LK --tape 0101111111111111111111111111111100110101 --max-steps 1623
cargo run --release -- diff 1RC1RB_0RF0RA_1RE1RD_1RB1RC_0LK0RH_0RG0LK_---1LE_0RI1RH_0RJ1RI_0RL1RH_0LL1LK_0RA1LK --tape 01011111111111111111111111111111001101 --max-steps 1105
python3 universality/scripts/check_12x2.py
```

| Initial data | After Q | Successful commands | Halt step |
|---|---|---:|---:|
| `110101` | `10101 011111111` | 15 | 1,623 |
| `1101` | `101 0111111` | 11 | 1,105 |

Both runs finish on an empty delete. The first visits every table
entry. Lean checks the input encoding and the halting time by reduction.
The [independent simulator](scripts/check_12x2.py) compares the whole
tape after each command, including both moving ends of the program.
With seed 122 it checks 10,108 completed commands and 202 halts in
1,000 runs. It also runs each of the four copying programs in section 4
for two complete periods.

## 2. A moving binary program

At a command boundary the head is in A on the first 0 of

    0  1b₁ 1b₂ ... 1bₙ  0  data

The b digits are **complements** of the bits in the [backwards
difference register](7x3.md#programming-the-register). Use D = 1 and
Q = 0. Every cyclic program of length a power of two can be encoded.

A on the leading 0 writes 1 and enters C. On each pair `1b` the right
sweep writes the complement of the old carry on the 1 and a 1 on b.
Reading b toggles the carry exactly when b is zero. At the separator,
B or C writes the complement of the final carry, which is the command.
The old first 0, the transformed pairs and the old separator now hold

    1p₀ 1p₁ ... 1pₙ

where p₀ = 1 and pᵢ is the complement of the parity of the first i
register bits. This is precisely the register for the rotated program
with one extra neutral bit at the left. F or E writes the new separator
over the first cell of data.

K and L return across isolated zeros and ones. At two consecutive zeros
the second one seen by the head makes L turn right in A. The first one
seen is now the leading 0 of the next cycle, one place to the left of
the previous leading 0. The paired register itself contains no double
zero. The two commands protect its right edge in different ways.

### D deletes either digit

F on 1 replaces it with a separator 0 and returns directly to the
program in K. On 0 it goes right in G. The data are a concatenation of
`1` and `01`, so a real zero has a one just after it. In this case G
steps back in E and E on the separator sends K to the last program
digit. In both cases K begins **to the left of the separator**.
On empty data G sees another blank and halts.

### Q samples only between two ones

The compiler uses Q only on data beginning `11`. E replaces the first
one with a separator and enters H on the second one. The last program
digit is 1 because the command is Q. Thus the new separator has a one
on each side and the return can cross it safely.

H, I and J count zeros in the remaining data without changing them.
H and I cross ones. On an isolated zero H changes to I, while I uses J
and the following one to get back to H. On reaching the first blank
the two possible extensions are

| Starting state on blank | Zero count | Appendant | Steps to the left of the appendant |
|---|---|---|---:|
| H | even | T = `011111111` | 55 |
| I | odd | S = `0111111` | 35 |

The writer uses the register instructions again. From I, two zeros
lead to L on a blank. From H there are three. L on that blank, with
blank tape to the right, writes `011` in the course of the turn and
comes back to the preceding zero in L. Each time L finds another
preceding zero it replaces `0 0 1^(2k)` with `0 1^(2k+2)` and comes
back one cell farther left. So I produces six ones and H produces
eight. The next cell to the left is the last one of the data. There
the ordinary return resumes.

Each command takes one data digit. D adds nothing. On Q the parity
is unchanged by taking the first one and is toggled by the appendant.

## 3. Programming samples

Write Z for the parity of the number of zeros. Start with Z = 0.
A cut at k means to run Q as the kth command, with the kth data
digit on the left of the cut and the next digit on the right. Every
other command is D.

At the jth sample, numbering from 0, the j previous tokens have supplied
exactly j zeros. If the consumed input prefix is u, the emitted token is

    Z(u) xor (j mod 2)         with S = 1 and T = 0.

For a prescribed output token sequence, choose increasing interior cuts
so this equality holds and the two digits at each cut are `11`. Leave
deletes after the final cut. A whole packet contains an even number of
tokens and has even Z. After reading one even packet and writing another
the parity is ready for the next one.

The same calculation works in the middle of shutdown when the queue
can run out. If a surviving run had zero or one data digit left at a
scheduled Q, then one of the two ones at that cut would have to be
the first digit of the very token being emitted. That digit is a zero.
This is the reason for requiring **both** neighbours. See
[`Trace.run` and `sample`](../lean-upstream/Upstream/Paired/Trace.lean).

## 4. A unit that can copy twice its own size

A half-tile carries one mark. In the following words use 0 for T and
1 for S. Each row has four of each, taking 64 tape cells.

| Mark | Tokens | Z at cut 32 | Z at cut 39 |
|---|---|---:|---:|
| 0 | `00101101` | 0 | 1 |
| 1 | `10111000` | 1 | 0 |

All four reads have `11` at the cut. For two marks concatenate their
two half-tiles. Call the tile with marks 00 plain. A **unit** is one
plain tile followed by any tile. It uses 32 tokens, hence 256 bits.
Inside the marked tile the offsets for the second bit are 96 and 103.

From one plain tile, 128 bits, we can print any whole unit. Take the
first sixteen cuts at

    11 20 21 22 23 27 28 29 30 36 37 38 39 43 44 45

and choose the next sixteen from the desired marks.

| Marks | Last sixteen cuts |
|---|---|
| 00 | `46 50 51 52 53 59 60 61 62 66 67 68 69 75 76 77` |
| 01 | `46 50 51 52 53 59 60 61 66 67 68 75 84 85 91 100` |
| 10 | `50 51 52 59 66 67 75 84 91 100 101 102 103 107 108 109` |
| 11 | `50 51 52 59 66 67 75 84 85 86 87 91 100 101 107 114` |

[`Tile.lean`](../lean-upstream/Upstream/M12N2/Tile.lean) checks the
four read positions and all copying schedules, including both neighbours
of each cut. In particular every plain unit can print two arbitrary units.

### Joining the packet compiler

Use the [packet layout and stack simulation](7x3.md#one-packet-per-half-period)
of the seven-state machine. All three queues use the same
[Lean modules](../lean-upstream/Upstream/Parity/). The
[interface](../lean-upstream/Upstream/Parity/Encoding.lean) makes these
differences explicit.

| Quantity | Seven-state machine | Binary machine |
|---|---:|---:|
| Bits in a unit | 64 | 256 |
| Tokens in a unit | 24 | 32 |
| Seven units of bits for eight units of tokens | `(S^8 T^4)^16` | `S^256` |
| Nine units of bits for eight units of tokens | `T^192` | `T^256` |
| Read j | Prefix parity of the desired tokens through j | Token j XOR (j mod 2) |
| Sample positions | Last sample at the end | Every sample inside the word, between ones |

For the binary machine one slot contains u = 64w units or U = 256u
bits. Let w be a sufficiently large power of two, at least 100000,
and r = 2²⁰w. Each program half consumes L = rU bits and prints
m = 32(r+1)u tokens. The full command period is a power of two.
The two ranges of tags used in the growth argument are 1 through 256
and 257 through 512. The common packet, address, displacement, growth
and shutdown proofs apply with those sizes. In particular the first
command is D, so the empty queue at the end of shutdown really halts.

The construction is for a size bound. Even at the smallest allowed w
it has `2L ≥ 2^69` commands. The small runs above demonstrate the
queue instructions directly.

## 5. What the formal proof guarantees

[`Universality/Paired.lean`](../lean/Universality/Paired.lean) defines
the table and proves its sweeps. [`M12N2.lean`](../lean/Universality/M12N2.lean)
specializes the lifting theorem `lift`.
The abstract queue goes to an absorbing error state with an empty
program on an invalid Q. It cannot afterwards reach a nonempty
program or a halt. A simulation returning to a nonempty program at
every source step, and reaching a halt on source halting, therefore
uses only valid samples. This proves what is needed on compiled
tapes without assuming how the table behaves on arbitrary bad samples.

[`Upstream/M12N2.lean`](../lean-upstream/Upstream/M12N2.lean) applies
that theorem to the compiler, including the initial data invariant.
The stack controller comes from the pinned
[`haskallcurry/UTMs`](https://github.com/haskallcurry/UTMs/tree/07f5d3c9b6a13ef50f8909d20ffa34b7a13f5e09).
The uniform encoder is executable. `fixed_prefix_complete`,
`words_complete` and `halting_complete` use primitive recursive reductions.
In the first of these the prefix is fixed literally, and the arbitrary
suffix uses the same binary alphabet as the rest of the tape.

```bash
(cd lean && lake --wfail build Universality.M12N2)
(cd lean-upstream && lake exe cache get && lake --wfail build Upstream.M12N2)
```
