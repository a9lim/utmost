import Universality.M4N5.Interpreter
import Utmost.WordQueueUniversality

/-!
# A universal Turing machine with 4 states and 5 symbols

`witness : StandardUTMWitness machine`, through
`wordWitness : WordQueueWitness machine`, for the machine

`0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA`

On a finite tape made from a word-queue program whose price is a power of
two and from a word, started in state `A` on the blank left of what is
written, it halts exactly when the program empties the word. It has 19
instructions and one halt, at `(C, 0)`.

The machine and its proof are haskallcurry's: the repository
`haskallcurry/UTMs` on GitHub, `UTMs/FourFive/` and `docs/FourFive.md`
(2026-12-27), in Lean and Mathlib. The table is this repository's `T45a'`
(`universality/grill/system-4x5.md`) with three entries changed:

    (A, 0)   0RB → 0RC    the turn on the left starts the sweep with carry one
    (B, 0)   1LA → 2LA    an append at a closed gate adds a 2
    (D, 0)   2LA → 1LA    an append at an open gate adds a 1

The proof here is the machine half of that proof carried over into this
repository's definitions, without Mathlib: the table, the register, the
gate, the runs and the chunks of runs (`UTMs/FourFive/Machine.lean`,
`Program.lean`, `Queue.lean`, `Bit.lean`, `Chunk.lean`, and the halt of
`Halt.lean`). From there the source goes on to a numerical readout of the
halted tape, through a newer compiler than the one carried over for the
machine with 14 states and 2 symbols; that part is not here. Instead the
chunks are joined to the word queue of `Utmost/WordQueue.lean` as they are in
`Universality/M14N2.lean`, with the runs of a site in another order, and the
chain from binary Turing machines to the word queue is the one that machine
uses (`Utmost/WordQueueUniversality.lean`).

## What the machine runs

The same queue of bits as the machine with 14 states and 2 symbols
(`Utmost/BitQueue.lean`): a cyclic string of the two commands *append* and
*delete*, on a queue of bits made of the words `1` and `0 1`. A run reads
and removes one bit and appends `k` copies of `1` if it is a `0` and of `0 1`
if it is a `1`. That machine appends `k` times and then deletes. This one
deletes and then appends, so the command string on its tape is the string of
runs with its last delete moved to the front.

The symbols `1` and `2` are the *low* digits zero and one, and `3` and `4`
are their *high* forms. `A` is the only state that moves left, and it turns
low into high and high into low, so that a sweep to the right and the way
back leave a cell as it was unless the sweep did something else to it.

## The tape

Left to right, between two commands:

    register        gap       gate      data
    3s and 4s       1 … 1     3 or 4    1s and 2s

with blank tape on both sides and the head on the blank left of the
register, in state `A`.

- The *register* holds the command string under the prefix XOR of
  `Universality/M2N14/Register.lean`, as the register of ais523's machine
  does, without its zeros on the left and the first `1`: those never change,
  and what they do to the rest is to start its sweep with carry one, which
  is state `C` (`M4N5/Reader.lean`). The state that leaves the register is
  the command: `B` appends and `C` deletes.
- The *gate* is closed (`3`) or open (`4`), and the *data* is a row of low
  digits: a `1` stands for the word `1`, a `2` for the word `0 1`, and an
  open gate for one more `1` in front.
- A delete at an open gate closes it. At a closed gate it turns the gate
  into a cell of the gap and the first digit of the data into the gate, open
  if the digit was a `2`: one bit of the queue has gone either way, and the
  gate is open exactly when that bit was a `0`. With no data behind a closed
  gate the machine halts.
- An append leaves the gate as it is and writes a digit on the first blank:
  a `2` at a closed gate and a `1` at an open one, which is the word for the
  bit that the last delete removed.

An append at an open gate reads the first digit of the data in state `C`,
and with no data there `C` would read a blank and halt. In the command
string of a site every append has three deletes after it within the site,
its own run's and those of an idle pair (`safe_site`), and each of those is
there to read a bit of the block that the site reads: so two bits are still
in the queue behind the one deleted, the open gate is one of them, and a
digit is behind it. For that the idle pairs of a site come after its
letters, where the machine with 14 states has them in front.

For a program `p` of price `2 ^ z` the blocks have `n = 2 ^ (z + 1)` pairs
and the command string has `2 ^ (2 z + 2)` commands. `encodeTape p w` is the
register of that string, a gap of one cell, a closed gate, and for each bit
of `w` either `2 n` cells `1` (a `0`) or `n` cells `2` (a `1`).

## Files

- `Utmost/BitQueue.lean`: the queue of bits, runs and chunks of them, and the
  bits of the word queue as blocks, without a machine; shared with
  `Universality/M14N2.lean`.
- `M4N5/Machine.lean`: the table, and one step at a time on lists of
  symbols.
- `M4N5/Reader.lean`: one visit to the register reads the next command
  (`next_command`).
- `M4N5/Queue.lean`: the append, the two deletes, and the delete that halts
  (`push`, `close`, `pop`, `empty_pop`).
- `M4N5/Runs.lean`: a run (`single_run`), the machine through a chunk of
  them (`process`), and the empty queue (`finish`).
- `M4N5/Blocks.lean`: the sites of the word queue as runs (`site_chunk`,
  `safe_site`) and its data as digits (`stream_cells`).
- `M4N5/Interpreter.lean`: the simulation (`simulate`), the halting
  equivalence (`halts_iff`), `wordWitness`, and runs checked in the kernel,
  the source's example of 427 steps among them.
- this file: `uniformWitness` and `witness`, which add the chain from binary
  Turing machines to the word queue (`Utmost/WordQueueUniversality.lean`).

## Sizes

The tape of a binary machine `M` from the state `q` on the tape `t` is
`encodeTape (WordQueue.ofMachine M) (WordQueue.dataOf M q t)`, the same
program and data as for the machine with 14 states and 2 symbols. For the
machine with one state that halts on both symbols the program has price
`2 ^ 52` (`Universality/M14N2.lean`), so the command string has `2 ^ 106`
commands and the register fewer than `2 ^ 106` cells, and a bit of the word
queue's data is `2 ^ 54` cells for a `0` and `2 ^ 53` for a `1`.
-/

namespace Utmost

namespace M4N5

/-- A standard universal Turing machine with 4 states and 5 symbols, from
    the one start state `A`. -/
def uniformWitness : UniformUTMWitness machine := wordWitness.toUniform

/-- A standard universal Turing machine with 4 states and 5 symbols. -/
def witness : StandardUTMWitness machine := uniformWitness.toStandard

end M4N5

end Utmost
