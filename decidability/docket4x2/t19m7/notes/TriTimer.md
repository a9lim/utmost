# Bounded M7 runs from two finite T19 returns

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the [shared evaluator](T19Sister.md) P on explicit words. Failure
means an attempted read past the supplied input. For binary w, run M7
in A on 1[1] complement(w). It repeatedly evaluates P, halting at
0u, sweeping at failure and restarting at u on 1u. Count the initial
visit as number 0.

For j≥2 use these two families of binary prefixes, in reading order.

    H_j = 1^(j−1) 001     if j is even
    H_j = 1^(j−2) 0111    if j is odd

The length is j+2 in both cases. Evaluate P on H_j w and on H_(j+1) w.
Both calls use the original w. Each is just a first return.

* If **either answer starts in 10**, M7 halts at a visit numbered
  at most j. The converse also holds.
* Otherwise, if the first evaluation fails, M7 sweeps right at a
  visit numbered at most j.
* Otherwise M7 completes j+1 restarts. The first answer is **111v**
  where v is the exact word at visit j+1.

In fact, whenever M7 reaches visit j on word x,

    P(H_j w) = 11 P(x)

including failure on both sides. The second probe is useful because
an earlier halt can give different answers in the two parities. For
the [19-restart example](T19Common.md), these are the prefixes of
the two returns.

| j | First | Second | Outcome through j |
|---|---|---|---|
| 18 | 11111000 | 11000010 | still running |
| 19 | 11000010 | 10000001 | halt |
| 20 | 10000001 | 11100001 | halt |
| 21 | 11100001 | 10010000 | halt |

For the [known drift words](T19Sister.md) g and arbitrary suffix u,
the first answer at H_j g u is 111 g 1^(j+1) u. This gives arbitrarily
many simulated M7 restarts inside a finite P calculation. The visit
bound is supplied as input. Each P invocation can itself carry out
nested calls.

## Why this works

Use [the arithmetic recursion](M7Double.md) B. Let n be twice the
unsigned value of complement(w), first bit least significant. Define

    R_0(n) = 2B(n)        R_1(n) = B(4n)
    R_(j+2)(n) = B(2R_j(n)).

When B(n) is even, B(4n) = 2B(B(n)), including zero. Consequently

    R_(j+1)(n) = R_j(B(n))   if B(n) is even.

The base case j=0 is the preceding identity. At j=1 expand R₂
directly. The recurrence gives all larger indices. On the other hand
B(4n) is odd exactly when B(n) is odd, and every odd R_j makes
R_(j+2) odd. Thus the first odd B iterate at index i+1 makes R_(i+1)
odd and this signal persists every other index. Before it appears,

    R_j(n) = 2 B^(j+1)(n)   if the first j outputs were even.

For j≥2 the complement of P(H_j w) has value 2R_j(n), with zero
for failure. For j=2 and 3 the inputs in B coordinates are 4(4n+3)
and 4(8n+1). The odd and nested equations give the claimed values.
Adding two leading ones multiplies the input by four and applies
twice B to the answer, which gives the induction. Every successful
return starts with a 1. Its second bit is 0 precisely for odd R_j.
A successful restart increases word length by one, so equality of
the numerical answers also gives the full words. For the small
indices, use w at 0 and 11w at 1. Add one initial 1 to the result
at 0, keep the result at 1, and remove one initial 1 at each j≥2.
Then the signal is an initial 0 of either adjusted answer.

## Verification

* [TriTimer](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriTimer.lean) proves next, red_iff and pair for all inputs.
* [TriTimerWord](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriTimerWord.lean) proves the header calculation and
  the existential reduction to physical M7 halting.
* [TriTimerRun](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriTimerRun.lean) proves found, two, stop and resume
  on the actual binary words.
* [check_tri_timer.py](../checks/check_tri_timer.py) checks 851,955 word and
  budget combinations, comparing with the original machine through
  word length 11, and checks the examples above. See [the log](../checks/tri-timer.log).

    bash check-lean.sh
    python3 check_tri_timer.py

The unbounded question is whether any prefix in these two sequences
produces the signal. This remains open.

[A single unary prefix](TriTimerOne.md) now suffices. For fixed
starting word w, the language of [surviving outputs](TriInsert.md)
is regular exactly when the gap procedure finishes. A single block
inserted between two restart words certifies bounded repetition.
