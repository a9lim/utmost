# Finite control of arbitrary size

[Overview](../README.md) · Run commands from [checks](../checks/).

[T19Timer.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Timer.lean) compiles any deterministic finite
automaton into T19, with a fixed-width block for each letter.
[T19Branch.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Branch.lean) goes further. The two possible
transition tables can change at every layer. The layer can test any
input bit, including one that a previous layer already tested.
The part of the layer that depends on the bit has constant size,
independent of the state count.

Both constructions use the [queue](T19FIFO.md). They work with a
fixed right tape and fixed head in A. T19 halts exactly on accepting
inputs. A single J computation also returns the answer in its fifth bit,
with 0 for true. [M7](T19Sister.md) can use that result to halt or drift.

## The timer trick

In the queue summary let t(i) mean that the first switch will occur
in 2i+1 ticks, provided ticking continues. The contents after that
switch are immaterial, since the switch discards the queue. Define
the following sequence in execution order, with m ≥ j.

    stage(m,j) = .01 .01 (+01)^(2j) +FF (+01)^(2(m−j))

| Input | Output | Reason |
| --- | --- | --- |
| t(i+1) | t(i) | The switch is still pending after the two ticks. All additions go behind it. |
| t(0) | t(j) | The first tick switches. The second sets the immediate bit to one. The additions place the first switch at distance 2j+1. |

For a table f on k inputs concatenate k stages, numbered h = 0,…,k−1.
Put j = f(h)+k−1−h at stage h. On input t(i) the first i stages count
down to zero. Stage i loads f(i)+k−1−i. The remaining k−1−i stages
remove exactly the adjustment. This is Timer.arbitrary. Even the
output range may exceed the input range.

For maps to the same k states take m = 2k. A stage occupies 274+148m
cells. Hence W(k) = k(274+296k) cells suffice per letter. Initialize
with +FF and a constant table for the initial state. Finish with a
table sending accepting states to 0 and the rest to 1, then tick once.
Exactly the accepting cases enter immediate mode. Including the
physical framing, head and right data, a length n input occupies
259+(n+2)W(k) cells with no extra suffix.

## A selector independent of k

For a Boolean choice between f₀ and f₁ use three consecutive blocks.

1. Map i to 2i+1.
2. On input 0 use +01 +11 to leave the index alone. On input 1 use
   .01 .00 to decrement it. The earliest possible switch was three
   ticks away.
3. Map 2i+1 to f₀(i) and 2i to f₁(i).

The middle block has width 234 in either case. Exactly 80 cells depend
on the selected variable, 41 copies of the bit and 39 of its complement.
All other cells are constants, including the two tables. See
Branch.occurrences, Branch.template and Branch.machine. The first table
still fits W(k) since 2i+1+k−1−i ≤ 2k. Hence the total tape length for
n layers is 259+2W(k)+n(W(k)+234+W(2k)) with no extra suffix.

The layers are stored in advance. The timer implements arbitrary
finite transition functions and the whole decoded construction still
has the [one-counter upper bound](T19FIFO.md). An unbounded loop
executing the same sequence of layers would require another argument.

## Reproduce the checks

    bash check-lean.sh
    g++ -std=c++17 -O3 -Wall -Wextra -Werror timer_raw.cpp -o timer_raw
    python3 timer.py
    python3 check_timer.py 7 111
    python3 check_timer.py 7 1101
    python3 branchcontrol.py

Here the automaton tests binary divisibility by 7 using i ↦ (2i+b) mod 7.
Each digit takes 16,422 cells. A direct simulation of the transition table
halts in 38,021,468 steps for 111 and reaches the left escape in 49,594,442
steps for 1101. Pass --tape to check_timer.py for the full initial tape.
