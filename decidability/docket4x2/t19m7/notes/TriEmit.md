# A reader which assembles a program and runs it

[Overview](../README.md) · Run commands from [checks](../checks/).

Both T19 and M7 can build a binary program, one record at a time,
then execute that program. This construction needs one copy of a
24-bit reader on the initial tape. It uses a finite number of fuel
blocks. The result is a halting test which depends on the program.

## Result on the actual tables

Let s be any finite word over A and B. Use any n ≥ 0 and put
k = #A + 3·#B + 2. In state A use the following inputs.

    T19   1110[1]11 w
    M7       1[1] complement(w)

The brackets mark the head. Both machines halt exactly if

* n < k, or
* some maximal run of A in s has odd length.

For n ≥ k, AABAA runs forever while AAABA halts. These two examples
have the same cost and the same number of records of each type.
For Bⁱ Aʲ Bᵐ the test at sufficient fuel is the parity of j.
On rejection T19 has no ordinary J answer and M7 sweeps to the right
without a restart. On acceptance the first P returns the common
header S. The [two further M7 sites](TriSerial.md) are therefore fixed
up to a suffix.

This gives a length comparison together with the complement of the
regular language (AA | B)*. The finite cost k is supplied through n.
An unbounded computational loop does not follow from these rules.

## Encoding

Use the following fixed binary words.

    S = 111100001000100010
    V = 100000010100000010011101
    X = 10000101001000100010
    Y = 1000010111001000100010
    Z = 1110000101001000100010
    R = 100101110000001000100010

The two encodings are homomorphisms on words.

| Symbol | G | D |
|---|---|---|
| A | Y | 100101 |
| B | YYX | 1101101101100101 |

Supply w = Vⁿ X Z X G(s) R 0. Its length is 87 + 24n + 22·#A + 64·#B.
The leading X and the ZX just before the payload together select the
transition from assembly to execution. The end marker 0 matters.

## Assembly inside one evaluation

Write w ≃ v for equal lengths and identical ordinary J answer relations.
The identity is preserved by any number of leading V blocks. Put

    E = 111000000101001000101011010110010.

[TriFuel.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriFuel.lean) and [TriEmit.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriEmit.lean) imply,
for n ≥ k and *any* suffix t,

    Vⁿ X Z X G(s) R t  ≃  V^(n−k) X^(2k+1) E 1 D(s) t.

For one pass the rightmost record acts first. On Y, R reproduces
itself and writes D(A). On X, R changes to a temporary reader. Two
successive Y records then reproduce R and write D(B). From the
temporary reader a Z instead writes E1. Every earlier record is
preserved, and each V consumed prepends two X records, by the
[serial rules](TriSerial.md). The reader is used #A + 3·#B times
before ZX, even if a very short prefix of D(s) determines the answer.
If n < k this phase ends with S and the program is never needed.

## Execution

Use scripts read in execution order with 0 for prepend-one and T for J.
Let Q(v) = J(1 J(1 v)). Expanding J on X E 1 v executes Q(v), followed
by the fixed script finish in [TriEmit.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriEmit.lean). Two of
the identities used to compute Q are

    Q(D(AA) v) = callA(Q(v))      callA = 00T00TT00
    Q(D(B)  v) = callB(Q(v))      callB = 00T0T0TT00T.

These identities include failure in either direction. They allow the
generated program to consume pairs of As and single Bs. On D(AB) v
or D(A) 0 the result starts with 1100100010. On 0 alone the inner
J(10) has no word answer. Thus parsing all the way to the end leads
to rejection. A mismatch succeeds and the waiting callA and callB
commands run on the result, from the last parsed item back to the first.

| Prefix number | Prefix | After callA | After callB |
|---|---|---:|---:|
| 0 | 1100100010 | 0 | 1 |
| 1 | 100001000100010 | 2 | 3 |
| 2 | 11110000100010 | 0 | 1 |
| 3 | 0000100010 | 0 | 1 |

Every one of these states passes finish followed by the action of
one more X, returning S and a known prefix. The remaining X records
pass unchanged. Extra V blocks lead to four more known reader prefixes,
eventually cycling between two of them. They consume one or two X per
pass, and the two new X supplied by each V always suffice. Thus
surplus fuel never changes the answer.

## Verification

[TriEmitRun.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriEmitRun.lean), theorem both, proves the physical
equivalences. The proofs use propext and Quot.sound. The constants
come from tri_emit_gate.py. [check_emit.py](../checks/check_emit.py) checks
the intermediate expression, direct P simulation and both raw tables
on 68 inputs. Discovery scripts include rowrepeat.py, rowactivate.py
and rowcode.py.

    bash check-lean.sh
    python3 check_emit.py
    python3 check_emit.py AABAA
    python3 check_emit.py AAABA
    python3 check_emit.py AABAA 8
