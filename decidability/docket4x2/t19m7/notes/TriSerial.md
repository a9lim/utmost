# One three-bit reader for arbitrarily many internal passes

[Overview](../README.md) · Run commands from [checks](../checks/).

There is a small instance of self-reproduction in the
[shared evaluator](T19Sister.md). It can read an entire binary row
without supplying one copy of the reader per record. These passes
occur **inside a single P**. Compare the [physical restarts](TriRecycle.md)
on M7, which use a different encoding.

## Formula

Use the following fixed binary words.

    S  = 111100001000100010
    V  = 100000010100000010011101
    R  = 110
    G0 = 10000101001000100010
    G1 = 1000010111001000100010
    D0 = 1001
    D1 = 111001

Write G(s) and D(s) for concatenating the corresponding words in order.
Take any **nonempty** bit string s, any n ≥ 0 and any binary suffix x.
Split 0^(2n) s into a prefix p and a suffix t of length n+1. Then

    P(V^n G(s) R x) = S G(p) R D(t) x.

In particular, for m bits and n = m−1 the entire payload turns into D
words, in order, and 2m−2 zero records remain before the reader.
Surplus passes emit D0. The words D0 and D1 form a prefix code. Their
role here is as returned instructions. This construction alone does
not cause the machine to execute them.

## Reason

For any suffix x and either record b the following identities hold.

    P(Gb R x) = S R Db x
    P(Gb w)   = S Gb y       if P(w) = S y
    P(V w)    = P(G0 G0 y)   if P(w) = S y and the latter call succeeds.

Hence a first inner call consumes the last record. All earlier records
reappear unchanged. Each V then pays for a further call, placing two
zero records on the left before the call. In queue order, read from
right to left, one record leaves the front and two enter the back.
The length grows by one. The reader always returns in front of the
output. The output grows at the left, so the two reversals cancel.
The proof of the V rule uses equality of the pending scripts reached
from both sides. The D words and the arbitrary suffix stay untouched.

## Actual machines

On M7 use A on 1[1] complement(w) with w the input above. If y is the
part of the returned word following S, the next two restart words are

    11100001000100010 y
    110000100010001011 y.

The third evaluation halts. T19 in A on 1110[1]11 w also halts.
Both machines have an arbitrary number of internal passes even though
the outer behavior is fixed.

[TriSerial.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriSerial.lean) proves serial, extra, scan, overrun,
m7 and t19 with only propext and Quot.sound. Run bash check-lean.sh.
[check_serial.py](../checks/check_serial.py) compares 162 inputs with both
physical transition tables and all the M7 visits. Example commands

    python3 check_serial.py
    python3 check_serial.py 3 10011 001

The observed M7 step count for m input records is

    291 + 616 m (n+1) + 960 n + 308 n (n−1)
        + sum over 1 bits at distance j from the right end
          of (320 min(n+1,j) + 272 [j ≤ n]).

The rightmost bit has j = 0. T19 takes 292 fewer steps. These time
formulas are experimental. The words, visits and halts are proved.

[A second reader](TriEmit.md) reaches the generated instructions and
executes them. Its two outcomes distinguish words on both machines.
