# Reading the oldest trit record on T19 and M7

[Overview](../README.md) · Run commands from [checks](../checks/).

There are six 40-bit initial settings, two 36-bit write commands and
one 32-bit reader. Write a nonempty binary string, oldest bit first,
then execute the reader. Both machines inspect the oldest stored bit
through arbitrarily many newer writes.

Each setting selects a bit and an M7 action. These results hold for
every finite number and choice of newer bits.

| Oldest bit | M7 action | T19 | M7 | Completed M7 restarts |
| --- | --- | --- | --- | --- |
| Mismatch | Any | Runs forever | Right sweep | 0 |
| Match | Halt | Halts | Halts | 2 |
| Match | Drift | Halts | Known left drift | 1 to enter the drift |
| Match | Sweep | Halts | Right sweep | 4 for bit 0, 1 for bit 1 |

A completed restart is a transition from one site to the next in
[the M7 loop](T19Sister.md). In the drift row there are infinitely many
more restarts. The first restart reaches the exact drift prefix with
index 1 for bit 0 and index 2 for bit 1.

## Tape layout

Use the binary program w = header, then one writer per bit, then
the reader. For n ≥ 1 records the length is 72 + 36n. Use the same
w on both machines, with these physical starts in A. Brackets mark
the head. All other cells are blank.

    T19   1110[1]11 w
    M7       1[1] complement(w)

| Bit | Action | Header |
| --- | --- | --- |
| 0 | Halt | 1110011000011000000001100000000011001101 |
| 0 | Drift | 1000011000011000000001100000000011001101 |
| 0 | Sweep | 1000000000011000000001100000000011001101 |
| 1 | Halt | 1000000011111111000001101101111011001101 |
| 1 | Drift | 1000001111111111000001101101111011001101 |
| 1 | Sweep | 1000011011011000110001101101111011001101 |

    Write 0   100100101100100101100100101100100101
    Write 1   111000000011110111100001100011001101
    Read      10010010110010000001000100010011

## What the row stores and what comes back

In the [trit interpreter](TriJoint.md) the commands act on N(1102 x).
A write of 0 or 1 places the corresponding block between 1102 and x.

    B = 0102
    0 writes B B B B
    1 writes 0100121200012102

Both blocks have weight 36. They store the chosen bits in reverse
order. The 40-bit header establishes x. It depends only on the chosen
setting and the boundary convention.

The reader first inserts one B. It then invokes H on 101010 followed
by q of the data after 1102. The remaining instructions at this point
are 1011110101011010011. In this call an outer B removes itself and
schedules a nine-bit program U on the result of reading the remaining
row. The other block removes itself and schedules U V U.

    U = 101111010
    V = 101101011001000101

Thus the oldest bit's program runs first. It acts on the result of
the call at the end of the row. The cases in the table are determined
there. On a finite data return the result is N(1 y). On every such
result, U inserts 1020 after the first 1 and V inserts two copies of
1020 there. Thus U⁴ and U V U agree on this entire set. This erases the
distinction between the remaining records as the interpreter returns.

There is a different observation point. On **every match**, the
binary operation P succeeds on the explicit program w. Its answer,
also the ordinary J answer, has this form.

    fixed 82-bit string for the setting
    then U U U U for each newer 0 and U V U for each newer 1
    then 1011110101011110101011010011

The newer bits are in the original order and recoverable without loss.
An arbitrary extra suffix is reproduced unchanged after the answer.
This is the actual returned word, before the next M7 restart. The two
36-bit programs have distinct actions at the end of a new row even
though they agree on N(1 y). The present construction makes a single
choice using the oldest bit. A further pass reading every returned
record with that same freedom remains open.

One other short writer is worth recording. From D(212210102 x) the
program 01000100 produces D(212210102 1110 x) for arbitrary x and on
both boundaries. Repetition adds another 1110 each time.

## Proofs and checks

* [TriMachine.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/TriMachine.lean) checks a small-step evaluator on
  states with arbitrary continuations. [TriBoundary.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/TriBoundary.lean)
  recovers the exact P output by stopping before the first empty call.
  If that call has pending program s, the output is 1^(|w|−|s|) 00 s.
* [TriRegister.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriRegister.lean) checks the block identities, the
  row induction and both writers. [TriFlags.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriFlags.lean)
  checks the six settings on both endpoints and the full result.
* [TriPhysical.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriPhysical.lean) proves the 82-bit formula, its
  suffix property and the physical T19 theorem. [TriResponse.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriResponse.lean)
  proves the M7 restart counts and entry into drift.
  [The general counting law](TriBudget.md) gives the link to right sweeps.

    bash check-lean.sh
    python3 check_register.py
    python3 check_register.py 0 drift 01010

The direct Python test compares 180 paired physical runs through four
stored bits and 18 longer pairs with 13, 25 and 49 stored bits. It
also verifies every bit of the P result. The script recognizes the
T19 rightward motion 1[A0] → 01[A0] in three steps at a blank boundary.
The Lean mismatch theorem only requires failure to halt on T19.

The finite discovery calculations are in triwrite.py, triread.py,
tripre.py, tribit.py and triflagpick.py. The factorization through U
and V was found by inverting both the data return and the pending
stack of a call. Counts and literal tables are generated using
tri_engine.py, tri_emit_flags.py and tri_emit_output.py. All statements
in the proofs are checked independently by Lean.

[One reader over several passes](TriRecycle.md) gives three full
rewrites of an arbitrary binary row on M7. Another header uses the
first bit on the second pass to choose between halt and infinite drift.
