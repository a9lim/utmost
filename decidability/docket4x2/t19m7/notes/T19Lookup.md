# Reading a binary table by index

[Overview](../README.md) · Run commands from [checks](../checks/).

Give T19 a table of k arbitrary bits on the left and a zero-based unary
index n on the right. **It halts if and only if bit n is one**, with
out-of-range entries taken as zero. Each table entry has a fixed
372-cell encoding. The two encodings differ at just five places.
The entire remainder of the tape is independent of the table contents.
The index needs 64 cells per unit. Try this in the current directory.

    python3 check_lookup.py 1101001 3
    python3 check_lookup.py 1101001 2
    python3 check_lookup.py 10 0 --tape

Index 3 selects one and the machine halts after 763,928 steps. Index 2
selects zero and T19 escapes left after 693,498 steps. Both examples
use exactly the same program on the left.

[T19Lookup.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Lookup.lean) proves the result for all tables and
indices and any suffix x. The physical machine theorem is `machine`.
In the single-call encoding, J always returns a word, whose fifth bit is
the complement of the selected bit (`single` and `fifth`). The output
starts in state 4 or 0 of [the control interpreter](T19Control.md).

[A queue of executable instructions](T19FIFO.md) gives a mode switch
and explains why this family still has a one-counter decision procedure.

## Consequences

The 2^k tables of length k are pairwise distinguishable. Any two differ at
some index n < k. In particular, if a procedure first summarizes just
the left input, then receives the right input and decides halting, the
summary must admit at least 2^k distinct values for this one length.
The right-side computation is unrestricted. See `injective` together
with `length_left` and `length_right`. This is a linear lower bound in
bits on the size of that summary.

This table is static. A one-counter procedure reading the query and then
the entries in execution order suffices for this particular calculation.
The machine does not need to use random access or store an entire table
in a separate working memory.

## Tape layout

Use the notation of [the counter with tests](T19Balance.md). In addition
to D, Q, F and S use these constants.

    U = 1001000100011100
    V = 10110111001000101000100
    E = T000T0T000T0T0T0T0
    A = T00T00T0T000TT0T0T00T00T0TT0T0TTT0T00T00T0T0TT00TT0TT0TTT0TT000TTT00TT0T0T00T00T0T0TTT00TT0T0
    B = T00T00T0T000TT0T0T00T00T0TT0T0TTT0T00T00T0T0TT00TT0TT0T00T00T0T0TTT00TT0T0T00T00T0T0TTT00TT0T0

Form p from an initial D, then for each bit in order append A D⁴ for
a zero or B D⁴ for a one. Start in state A on the last bit before the
two ones. Here σ replaces T by 10 and 0 by 0.

    111 reverse(σ(p E)) 11 S U^(4n) V x

The left side including the head has 86+372k cells. The strict right side
has 43+64n cells before x. The five varying offsets of a block in
head-outward order, starting at zero, are 82, 87, 88, 89 and 91.

For the single call let E′ be E without T0 at its end and let wire
reverse a script and replace T by 11, 0 by 0. Call J on

    1 wire(0 p E′) 01 101101000011100 U^(4n) V x.

## How selection works

D is the pass and Q the row writer in the counter with tests.
D consumes a U per pass until V. The next pass on V produces F.
All choices before this point must allow that flag to travel through
every record written on the way. A and B have *identical* effects on S
with arbitrary suffix. They insert the same row L, but replaying L
runs B. B preserves F. Three extra passes per bit give the two outcomes
room to settle before the next entry.

The initial pass and four passes per entry put F exactly at the start of
entry n. On that input the two scripts act differently. B D⁴ enters a
positive-answer state, while A D⁴ enters a permanent negative state.
The positive state is a fixed prefix preserved by both scripts.
The negative state consists of an arbitrary row of two kinds of records
and one of two terminal markers. An instruction can consume the deepest
record and change one marker into the other, while retaining the negative
answer. A proof for just one marker would miss this behavior.

Theorems `same`, `skip`, `choose` and `keep` give the individual steps.
E accepts the positive state only. It also rejects if the program runs
out of entries while counting or immediately after reaching F.

Run `bash check-lean.sh` and `python3 check_lookup.py` here to check the
proofs and cross-check examples. The search for suitable records is in
[indexread.py](../checks/indexread.py), [stable.py](../checks/stable.py) and
[stable2.py](../checks/stable2.py). The proofs use the constants directly.
