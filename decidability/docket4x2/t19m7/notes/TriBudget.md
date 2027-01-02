# Counting M7's restarts from the trit result

[Overview](../README.md) · Run commands from [checks](../checks/).

Use [the joint interpreter](TriJoint.md) with the M7 endpoint. Let
the finite binary program w reach a data result r. Put

    score D(x) = width(x)
    score N(x) = width(x) + 1

where trit weights are 2, 2 and 3. Then M7 on 1[1] complement(w)
makes exactly

    score(r) − length(w) − 1 − [w contains a 0]

restarts and sweeps right. This applies to every data return,
including the empty program. Conversely a sweep after n successful
restarts followed by a failed P gives such a data return with
exactly this score. See count, sweep_of_result and physical in
[TriBudget.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Readers/TriBudget.lean).

A match in [the row experiment](TriRegister.md) illustrates the
formula. On the sweep setting the answer is always D. For selected
bit 0 its width is the program length plus 6, giving four restarts.
For selected bit 1 it is the length plus 3, giving one restart.

## Reason

Whenever P(w) = 1u, the positive trit computation has exactly the same
result set on w as on u, including missing results. To see it, write
u = 1^k 00 s. By [transposition](TriCross.md) the result on w is H
on q^(k+1)(ε) followed by s. The direct computation on u uses H on
q^k(1) followed by s. These agree because q(ε) = 1. Each restart
increases program length by one and both programs contain a zero.

A positive data return has score at least the initial score 1 plus
the number of instructions. Every carry increases width by at least
one, and induction gives the corresponding growth for H. The first
zero after an even run of ones forces hit. The first zero after an
odd run applies a carry to a word of zeros and gives one extra unit.

On P failure the negative endpoint has a data return. Propagating
this answer to the positive endpoint appends q^k(ε) for the appropriate
k from [suffix propagation](TriJoint.md). Its width is at most k+1.
This proves the upper bound length(w)+2 at the last site. A program
of only ones has score length(w)+1. Thus the displayed difference is
nonnegative, is zero on failure and falls by exactly one on a restart.
A P result beginning with 0 would force hit, so the count follows.

The theorem relates two finite observations. Computing the data
return itself may involve an infinite recursive evaluation. Run
python3 check_register.py to compare the count on all 5,291 right
sweeps through program length 14.
