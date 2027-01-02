# Finite T19 tests for any M7 call

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the [trit evaluator](TriJoint.md). Start with **any** of H(x),
D(x), N(x) and any pending binary program s. A terminal result is
D or N with no instructions left, or H(ε) with arbitrary pending
instructions. At a hit keep the pending string in the record.

The total is the width of x plus the length of s, plus one in H and N.
A 0 or 1 has width two and a 2 has width three. Each small step
preserves the total except at a carry past the end. Such a carry
costs one unit on T19 and gains one unit on M7. Write d for the
absolute change in a finite run. A negative run uses T19 and always
finishes. A positive run uses M7 and can diverge.

## Just one family of tests

For k=0,1,2,… append **0 followed by k ones** to the trits of x,
leaving s alone, and run the negative interpreter. A test passes if
it hits and its loss is **odd and at least three**.

* The positive run diverges iff **every** test passes.
* Tests 0 through k pass iff the positive run diverges or it ends
  with gain **greater than 2k+2**.

For the known positive loop H(110102), test k hits with loss three
and pending string 001000101011 followed by 2k ones.

Define P as the [finite T19 word return](T19Sister.md). From a
negative run emit failure on data and emit the following word on a
hit with loss d and remaining program t.

    1^d 00 t

Appending one trit 1 at the right of x replaces the emission by P
applied to the old emission. Failure is absorbing. Starting in N(ε)
on w the unpadded emission is P(w), and the emission in test k is
**P^(k+1)(11w)**. Therefore M7 restarts forever on w iff every positive
power on 11w has a result beginning with an odd number of ones at
least three, followed by 00. This iteration of P keeps the entire
output at every step.

## Exact results from a single test and an optional residual program

Let T(2j)=1 0^j and T(2j+1)=2 0^j. Use just test 0, with one trit 0
appended to x. The table recovers the positive result, including
absence of a result.

| Negative result | Loss d | Positive computation |
|---|---|---|
| Data | 0 | Remove the last trit 0, keep the tag |
| Data | 1 | Same data and tag |
| Data | ≥2 | Append T(d−2), keep the tag |
| Hit | 0, 1 or even | Hit |
| Hit with remainder t | Odd ≥3 | Run M7 from N(ε) on 1^(d−2) 00 t |

There is also a version without padding x. On data append nothing
for d=0 and T(d−1) for d>0. A hit with d=0 or odd gives a positive
hit. For a hit with positive even d, run M7 on 1^(d−1) 00 t.

Both versions preserve exact returned data and tags. They reduce
the general pending-state problem to the binary one.

## Why the padding works

Use the auxiliary trit words

    U(2k) = 0 1^k       U(2k+1) = 2 1^k.

The negative carry maps U(n+1) to 1 U(n). Each time a positive
carry needs a new trit 1, the padded negative simulation can spend
one unit of n to supply it. If the positive trace ends with gain d,
the **least** n giving a negative trace of zero loss on x U(n) is d.
At n=d the negative data result has one extra trit 0. For a hit with
remainder t the negative calculation hits with remainder 00t.

In the other direction, a negative hit of positive loss d on x,
with t left over, determines a positive trace reaching H(T(d−1))
with t pending. The total has increased by one. On x U(n+1) the
negative trace reaches the same site with U(n) appended, at no loss.
On x U(0) it reaches the unpadded site losing one unit. This proves
the one-test table and advances the tests by one index. In particular
passing test 0 rules out gains 0,1,2. Advancing twice proves the
bound for all k. [TriBufferOne](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriBufferOne.lean) gives the detailed
induction in deep_iff and all_through.

## Checks

* [TriBuffer](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriBuffer.lean) and [TriBufferEnd](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriBufferEnd.lean)
  prove least and the two terminal cases.
* [TriBufferLoss](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriBufferLoss.lean) and [TriBufferJump](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriBufferJump.lean)
  prove the odd-loss test and transfer to the next site.
* [TriBufferEval](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriBufferEval.lean) implements the finite test and
  proves good_forever. [TriBufferRead](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriBufferRead.lean) and
  [TriBufferMacro](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriBufferMacro.lean) prove compile_ok and shorten_ok.
* [TriBufferP](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriBufferP.lean) gives right, power and always.
* [check_buffer.py](../checks/check_buffer.py) checks 29,970 initial configurations,
  180,640 padded tests and 12,530 transfers. It includes every H
  argument through eight trits, every binary program through thirteen
  bits, mixed data and pending instructions, and longer examples.
  See [the log](../checks/buffer.log).

    bash check-lean.sh
    python3 check_buffer.py

[Iterating P with no deletion](TriWhole.md) gives two exact reductions.
Reaching a leading zero is equivalent to M7 halting. Eventual failure
is equivalent to B reaching zero. An infinite orbit avoiding both exits
is a sample of a live M7 orbit after at most two steps.
