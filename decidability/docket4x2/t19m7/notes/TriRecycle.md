# One M7 reader that comes back after each pass

[Overview](../README.md) · Run commands from [checks](../checks/).

The bit swap makes an autonomous restart possible. Here is a program
with one copy of its reader, a fuel supply and an arbitrary row of
bits. On each pass the reader consumes seven fuel blocks, rewrites
the row in a new encoding and reproduces itself. With one header the
row goes through three full rewrites. With another header the first
bit controls a branch during the second rewrite.

This is a finite construction. The number of passes here is at most
three. The left header has to provide a new entry state on each pass.
The infinite drift reached in one branch leaves the row alone thereafter.

## Exact behavior

Write Eⱼ(s) for a binary encoding of a list of bits s. There are four
encodings, each with **114 bits per record**. Every encoding can be
decoded by cutting it into 114-bit pieces. No two bits have the same
piece at a given stage. Let

    U = 101111010
    R = 10111111010110010001010101000101100101010
    Y = 10001010110101100101011101000100010101101000001010010101101

and put

    Bⱼ(s) = Eⱼ(s) U^(21−7j+n) R Y^j t.

Here n is any nonnegative integer and t is any binary suffix.
All the strings at the ends of the following formulas are literal.
They are listed by name in [check_recycle.py](../checks/check_recycle.py).
Use M7 in A on 1[1] complement(w) as in [the restart model](T19Sister.md).
An arrow means **P(w) = 1v** with v the next word. Each arrow is one
physical M7 restart.

For every row s, even the empty one,

    HEAD[0] B₀(s) → HEAD[1] B₁(s) → HEAD[2] B₂(s) → HEAD[3] B₃(s).

The next test halts. Each header grows by five bits. The fuel supply
loses 63 bits and the suffix gains 59 bits. Thus the full word gains
one bit per restart. The input length at n = 0 and t empty is
276 + 114 times the number of records.

For a nonempty row, use the same reader and encodings with a different
initial header. With d the first bit and s the remaining bits,

    FIRST B₀(ds) → SECOND B₁(ds)
    SECOND B₁(0s) → HALT B₂(s)
    SECOND B₁(1s) → DRIFT B₃(s).

The first case halts. The second reaches the [infinite drift](T19Sister.md)
of index 1. Both paths use **two** restarts. In the 1 case the second P
evaluation carries out an extra pass internally. It consumes seven more
fuel blocks and writes a third copy of Y. Both final words retain all
newer records in their original order, in distinct encodings. The input
length here at n = 0 and t empty is 270 + 114 times the row length.

## How the reader comes back

The computation uses [the joint interpreter](TriJoint.md). Let
F(x) = N(1102 x) and C(x) = a request for H(101010 q(x)). Starting
from F(x), execute U⁷ R. The result is a pending C(x) with **R Y**
left to execute. The calculation works with arbitrary x. One extra
U before this adds one U before the returned R. This uses exactly
the copy identity of [the first register](TriRegister.md).

Each encoded bit at stage j, executed at F(x), leaves F(Aⱼ x) for a
trit block Aⱼ. Requesting C(Aⱼ x) puts the corresponding record of
stage j+1 after C(x). The trit blocks are in reverse execution order.
Their generated programs therefore return to the original order.
With B = 0102 the blocks for bit d at the three stages are

    Aⱼ = B^(2+d) Xⱼ B² Xⱼ B^(2−d)
    X₀ = 0022011200002
    X₁ = 0102010012202
    X₂ = 0101021012202.

The last transition uses the two occurrences together. A single X₂
does not work on its own. The first header series provides C(x) calls
ending at empty data with 4, 8 and 1 leading ones respectively in P.
Stripping one leading 1 leaves the next header. In the conditional
variant the second C(x) returns data to the first recoded instruction.
On bit 0 that instruction encounters empty data. On bit 1 it returns
a fresh F state, so the remaining records and the reader run again.

## Verification

[TriRecycle.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriRecycle.lean) checks the finite calculations.
[TriRecycleRow.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriRecycleRow.lean) proves injectivity, the exact
restart formulas and the physical visits and halt on an arbitrary row.
[TriSelect.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriSelect.lean) proves the conditional formulas and
the physical halting equivalence. The proofs use propext and Quot.sound.

    bash check-lean.sh
    python3 check_recycle.py
    python3 check_recycle.py select 1010
    python3 check_recycle.py three 0101

The Python test compares the formulas with all intermediate programs
of the raw transition table on 71 runs. It also checks the observed
physical times. For the three-pass header with m bits and n additional
fuel blocks they are 40828 + 33972m + 2316n. The time formulas are
experimental. The restart formulas are proved.

The scripts [tri_emit_recycle.py](../checks/tri_emit_recycle.py) and
[tri_emit_select.py](../checks/tri_emit_select.py) produce the constant proof data.
