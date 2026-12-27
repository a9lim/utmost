import Universality.M14N2.Interpreter
import Utmost.WordQueueUniversality

/-!
# A universal Turing machine with 14 states and 2 symbols

`witness : StandardUTMWitness machine`, through
`wordWitness : WordQueueWitness machine`, for the machine

`0RB1RA_0RG1RA_---1LH_1RE1RD_0RC0LC_0RG1RF_1LD1RF_0LI1LH_1LN1LH_0RA1RK_0RJ1RL_0RD1RM_1RL0RJ_0RJ1RE`

whose fourteen states, in the order of the string, are called
`A B C D F I J L M U V W X Y` where it comes from, and `qA` to `qY` here. On
a finite tape made from a word-queue program whose price is a power of two
and from a word, started in state `L` (the eighth, `H` in the string), it
halts exactly when the program empties the word. It has 27 instructions and
one halt, at `(C, 0)`.

The machine is the one of the repository `haskallcurry/UTMs` on GitHub
(2026-12-27), which gives it with a proof in Lean and Mathlib, and the proof
here is that proof carried over into this repository's definitions, without
Mathlib. Three of its layers are carried over: the machine on the word queue
(`Universality/M14N2/`), the word queue on a queue of packets with a counter
(`Utmost/CounterToWord.lean`), and that queue on Genera Tag
(`Utmost/GeneraToCounter.lean`). Its first layer, from a binary Turing
machine to Genera Tag by a two-stack grammar, is not: here Genera Tag is
reached through the 2-tag systems of `Utmost/CockeMinsky.lean` and
`Utmost/TagToGenera.lean`, which the Grill Tag machines already use.
`universality/14x2.md`, section 7, says what the machine does, and
`universality/binary14/` has the notes of the three layers.

## What the machine runs

A cyclic string of two commands, on a queue of bits in which no two zeros
are adjacent and the last bit is a one:

- *append*: the first bit of the queue stays, and the queue gains `1` if it
  is a zero and `0 1` if it is a one;
- *delete*: the first bit goes, and on the empty queue the machine halts.

A run of `k` appends and a delete therefore reads one bit and adds `k`
copies of one of two words. A bit of the word queue is a block of `n` pairs
of cells, `1 1` for a zero and `0 1` for a one, and a site of the program is
`n` pairs of runs, a run a cell. `2 n` appends on a cell add one block of a
zero if the cell is a zero and two blocks of a one if it is a one. The pair
of runs for a letter `0` of the site's word has them on the first cell,
where the two blocks differ, the pair for a letter `1` on the second, which
is a one in both, and a pair that stands for no letter is two deletes. So
for each of its letters the site appends `0` if the bit read is a one and the
letter a zero, and `1 1` otherwise: one step of the word queue of
`Utmost/WordQueue.lean`.

## The tape

For a program `p` of price `2 ^ z` the blocks have `n = 2 ^ (z + 1)` pairs,
more than any site has letters, so that every site begins with a bare
delete, which is where an empty queue halts the machine. The command string
has `2 ^ (2 z + 2)` commands. `encodeTape p w` is, left to right,

    register of the command string    0      1 1    0        blocks of w
    a pair `1 b` a bit                delim  gap    marker

with blank tape on both sides and the head on the delimiter in state `L`. The
register holds the command string under the prefix XOR of
`Universality/M2N14/Register.lean`, as the register of ais523's machine
does: a sweep from left to right turns it into the register of the string
rotated by one command, and the last bit the sweep computes is the command.

## Files

- `M14N2/Machine.lean`: the table, and one step at a time on lists of bits.
- `M14N2/Reader.lean`: one visit to the register reads the next command
  (`next_command`).
- `M14N2/Queue.lean`: the append, the delete, and the delete that halts
  (`push`, `pop`, `empty_pop`).
- `Utmost/BitQueue.lean`: the queue of bits, runs and chunks of them, and the
  bits of the word queue as blocks, without a machine; shared with
  `Universality/M4N5.lean`.
- `M14N2/Runs.lean`: the machine through a run and through a chunk of them
  (`chunk_run`).
- `M14N2/Blocks.lean`: the sites of the word queue as runs (`site_chunk`).
- `M14N2/Interpreter.lean`: the simulation (`simulate`), the halting
  equivalence (`halts_iff`) and `wordWitness`.
- this file: `uniformWitness` and `witness`, which add the chain from binary
  Turing machines to the word queue (`Utmost/WordQueueUniversality.lean`).

## Sizes

The tape of a binary machine `M` from the state `q` on the tape `t` is
`encodeTape (WordQueue.ofMachine M) (WordQueue.dataOf M q t)`. It is finite
and computable, and far too long to write out. By `#eval`, for the machine
with one state that halts on both symbols the queue of packets has 300,674
kinds of packet, and the program has `9 * 2 ^ 48` sites and price `2 ^ 52`;
so the command string has `2 ^ 106` commands and the register `2 ^ 107`
cells, and each bit of the word queue's data is a block of `2 ^ 54` cells.
-/

namespace Utmost

namespace M14N2

/-- A standard universal Turing machine with 14 states and 2 symbols, from
    the one start state `L`. -/
def uniformWitness : UniformUTMWitness machine := wordWitness.toUniform

/-- A standard universal Turing machine with 14 states and 2 symbols. -/
def witness : StandardUTMWitness machine := uniformWitness.toStandard

end M14N2

end Utmost
