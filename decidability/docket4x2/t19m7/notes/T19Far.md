# Visits to a fixed part of the tape

[Overview](../README.md) · Run commands from [checks](../checks/).

The two machines have an unconditional restriction on their loops.
From **every finite start** in any state, no infinite computation
visits a fixed cell infinitely often.

| Machine | Fixed edge of the input | One possible escape | Every other infinite run |
|---|---|---|---|
| T19 | left | eventually moves left at every step | tends to the right |
| M7 | right | eventually moves right at every step | tends to the left |

The last column means that every fixed interval is eventually left
behind. The head can still move back and forth far out on that side.
In particular any simulation that runs forever must move whatever
program and data it continues to use. The theorem leaves this possibility open.

## A quantitative bound

Number cells from the fixed edge, with the first at distance 0. Until
the first step out of that edge or a halt, the total number of visits
to **all** cells at distances 0 through d is at most

    4 (2^(d+3) − 1) + d + 3.

Time spent outside the interval is unrestricted. A step out of the
fixed edge leads to the simple sweep in the table within four steps.
Therefore a halting run never takes such a step. See counted, anchored,
cuts_out, escape and no_recurrence in [T19Far.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/T19Far.lean).
The proof uses the actual Turing machine transitions.

## Local potential

Choose a cutoff n. A cell at distance j has weight

    m(j) = 2^max(n−j,0) − 1.

Outside the cutoff the weight vanishes. Inside it, m(j) = 2 m(j+1) + 1.
A one on the side strictly between the head and the edge contributes
its weight. A zero contributes nothing. Add a multiple s of the head
weight to this sum. Let the result be V. At head distance h, use

    2 V + min(n, h + a).

Here b is the bit under the head. For D on T19, r is the bit immediately
to the right, with an implicit blank read as 0.

| State | T19 s | T19 a | M7 s | M7 a |
|---|---:|---:|---:|---:|
| A | b | 0 | 2 | 0 |
| B | 2 | 0 | 2−b | 0 |
| C | b | 2 | b | 0 |
| D | max(b,r) | 2 | b | 0 |

A halt has potential 0. Inspection of the two tables proves that the
potential never increases before a step through the fixed edge. It
falls strictly whenever h+2 < n. For a usual move away from the edge,
s exceeds the new bit left behind by at least one, so even a cost of
two at the next cell is covered. For the exceptional D0 move on T19,
the phase a drops from two to zero. A move toward the edge can just
transfer a bit into the head contribution, since h decreases.

The bound follows by taking n = d+3 and adding the inequalities.
Even arbitrarily long excursions outside the cutoff cannot replenish
the budget. The maximum initial potential is at most 4(2^n−1)+n.

## Effective use and limitation

Far.test m d c decides whether the machine halts without exceeding
distance d, using the initial potential as fuel. Both this result
and the visit bound use only propext and Quot.sound. The qualitative
eventual escape statement uses classical logic to select a last visit.
A bound on the number of visits does not supply a time by which the
last one has occurred. The missing uniform halting test is whether
some d suffices. Build the proofs with bash check-lean.sh.
