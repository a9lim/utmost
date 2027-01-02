# Reading M7 with a single unary prefix

[Overview](../README.md) · Run commands from [checks](../checks/).

Let w be any binary program and use the exact finite [T19 return](T19Sister.md)
P. On M7 start in A on 1[1] complement(w). Count visits starting at
zero. At each visit P(w)=0v halts, failure sweeps and P(w)=1v
restarts on v.

For m≥1 set

    Q_m(w) = 1^(2m−1) 001 w        Y_m(w) = P(Q_m(w)).

Lean and Python index these by k=m−1. Check w first. If it has
a zero after an even number of initial ones, the machine halts at
visit 0. Otherwise use this table.

| Y_m | Result |
|---|---|
| Failure | Sweep by visit 2m. |
| Odd number of initial ones, or exactly two | Halt by visit 2m+1. |
| Even number of initial ones, at least four | 2m+1 restarts, with no halt through visit 2m+1. |

Every successful Y_m has a zero and starts with 1. In the last row
remove **three** ones from Y_m to get the exact program at visit
2m+1. This visit can itself sweep. For w=0 the initial check matters,
because Y₁ fails. For w=1010 the halt comes at visit 1 and the
odd-indexed header H₃ of the [two-query method](TriTimer.md) fails.

## Three visits suffice on each modified input

After the initial check, each of the following is an equivalence.

| Original w | M7 started on Q_m(w), for every sufficiently large m |
|---|---|
| Halts | Halts at visit **1**. |
| Sweeps | Sweeps at visit **0**. |
| Restarts forever | Halts at visit **2**. |

In the last row this holds for **all** m≥1. Even arbitrarily large
m at which neither of the first two rows occurs suffice to infer
infinite restarts. The first two rows are detectable as soon as
one modified input gives the specified outcome. If w halts at i≥1,
all 2m−1≥i suffice in row one. For a sweep at i, row two holds
exactly when i≤2m. This reduction leaves an unbounded quantifier
over m.

The finite outputs have a stronger equivalent description.

* **Halt** iff there are b≥1 and v with Y_(b+t) = 10 (01)^t v
  for every t≥0. The pattern continues from the first 10.
* **Sweep** iff Y_m fails for every sufficiently large m.
* **Infinite restarts** iff Y_m starts with 11 for arbitrarily large m.
  In that case Y_m = 111 w_(2m+1) at every m, where w_j is the
  actual program at visit j.

For example, the [19-restart input](T19Common.md) first signals
at m=9 with five leading ones. The alternating block starts at m=10.

## Delay in the opposite parity

In the [arithmetic notation](TriTimer.md), let n=2 mask(w) and let
E be the positive integers with even valuation at 2, including odd
integers. If i is the first halting visit, R_(i+1) is odd. It stays
odd every two indices. For i≥2 the entire sequence of odd indices is

    i+1,  i+3, i+4, i+5, … .

The key is R_(i+2) in E. Indeed a=B^i(n) follows two successful
even results and B(a) is odd. In the physical M7 coordinates the
[run invariant](../../../targets/4x2-gliders2.md) makes
4B(a) a covered rotation. The covered-result theorem gives
B(4B(a)) in E. This is R_(i+2) and is even by the nested rule.
Thus R_(i+4)=B(2R_(i+2)) is odd. This is the only use of the
two prior restarts. For i=1 the original parity already covers
every positive even index.

Now take j=2m. The complement value of Y_m is 2R_j with zero for
failure. Test R_j in E or R_j = 2 mod 4. Every earlier halt passes
by the preceding paragraph. Otherwise R_j = 2B^(j+1)(n). Testing
2x in E or 2x = 2 mod 4 is equivalent to B(x) odd or x odd, giving
the two additional visits j+1 and j. Translating valuation to the
length of the first run gives the table.

In M7 coordinates the modified input is 4^m(4n+3). Its first two
B outputs are 2R_j and R_(j+2). On a live orbit the latter is twice
an element of E, hence the third B output is odd. If R_j is odd,
R_(j+2) = 4R_j−1, which changes 10v into 1001v at the binary level.

## Checks

* [TriTimerDelay](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriTimerDelay.lean) proves delay and HaltAt.pattern.
* [TriTimerOne](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriTimerOne.lean) and [TriTimerBit](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriTimerBit.lean)
  prove one_all, check_ok, check_physical, sweep_out and progress.
* [TriTimerFate](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriTimerFate.lean) proves swept, survival and large.
* [TriTimerTail](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriTimerTail.lean) proves tail_fixed and the three
  word equivalences fire_word, sweep_word and live_word.
* [check_timer_one.py](../checks/check_timer_one.py) checks 589,815 word and
  budget combinations, comparing with the physical table through
  word length 12. See [the log](../checks/timer-one.log).
* [check_insert.py](../checks/check_insert.py) additionally compares the short
  modified runs with the physical table and checks the alternating
  tail and [insertion criterion](TriInsert.md). See [the log](../checks/check-insert.log).

    bash check-lean.sh
    python3 check_timer_one.py
    python3 check_insert.py

[Padding arbitrary trit data](TriBuffer.md) tests M7 divergence by
one family of finite negative runs, including any pending binary
program. For binary w, this uses all positive powers of P on 11w.
