# The same evaluator with a new outer loop

[Overview](../README.md) · Run commands from [checks](../checks/).

The two standard tables are related by complementing the symbol and
exchanging A with C and B with D.

    T19   3854597411     1LA0RB_1LC1RA_0LD---_0RA0LC
    M7     255486813     ---1LB_1LA1RC_1RD0LC_0RC0LA

[T19Twin.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/T19Twin.lean) checks every entry and the conjugacy of
individual steps in the interior. Both physical tapes use blank 0.
Complementing an infinite blank background would give all ones, so
the effect of reaching the edge needs a separate analysis.

## An exact loop for deciding M7

Take the [two rules of T19](T19Power.md) and require that every read be
inside the word. Call this finite partial operation P.

    P(1^(2r) 0 u)            = 0^(2r+2) 1 u
    P(1^(2r+1) 0^(s+1) 1 x) = 1 P^(r+1)(1^s P(x))

A missing bit or a failed subcall makes the whole operation fail.
In particular P(ε) fails. This computation always terminates. Every
successful evaluation adds two bits. In the second rule the last
argument to P has length |x|+2+s+2r, one less than the input.
Lean uses the executable function Space.probe w 0.

Start physical M7 in A on 1[1] complement(w), with the bracketed cell
under the head. Four transitions bring it to C on a new left blank,
with strict right word 00 complement(w). Call this site(w).
Repeat the following test.

| P(w) | Effect on M7 |
| --- | --- |
| failure | Sweep forever to the right |
| 0v | Halt |
| 1v | Reach site(v) and repeat |

Every repeat increases the length by exactly one. An infinite succession
of repeats runs forever and keeps visiting new cells to the left.
No bound on the number of repeats is assumed here.

In the notation of [§24](../../../targets/4x2-gliders2.md),
let frame(w) = 0 complement(w). The two identities in
[T19Sister.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/T19Sister.lean) are

    J_M7(frame(w)) = frame(y)   iff   P(w) = y
    R_M7(frame(w)) = frame(v)   iff   P(w) = 1v.

See bridge, loop, failure, halt, motion and physical. The inductive predicate
Accepts means that the loop eventually takes the 0v exit. The theorems
decided and oracle_of_decided give reductions in both directions between
this predicate and M7 halting on **all states and all finite tapes**.
The forward construction uses the repository's CDScan decider. Once
the first frontier return has occurred its result starts with zero,
so the loop test supplies a guard for all remaining frontier words.

Every halting run of M7, from any state, stays within the initial right
edge. A first visit beyond that edge from the left would be in C or D,
which sweep indefinitely on blank. Thus arbitrary right extensions
preserve every step of a halting run, including its exact time
(Twin.preserve and Twin.right). This is a substantial change from
[T19's effective test for simultaneous halting](T19Paired.md).

## One actual loop and a conditional jump to it

Write g(j) = 1000010001 0^(2j+1) 10. For every j ≥ 0 and every suffix x,

    P(g(j) x) = 1 g(j) 1 x.

Each restart at g(j) inserts a one and repeats the same prefix forever.
This is the [known M7 drift](../../../../lean/Decidability/M4N2/Gliders/M7/Drift.lean)
in the P coordinates. The inserted data are never consulted.

The following adapter lets a T19 computation decide whether to enter
that loop. Let u be an input for which P(u) begins with R₀ or R₄ from
[T19Control.md](T19Control.md). In the new coordinates start with 101 u.
The first restart uses

    P(101 u) = 1 P(P(u))
    P(R₀ x) = 10000100010001010111 x
    P(R₄ x) = 00000010001000100 x.

The first word has prefix g(1), so the false case drifts. The second
starts with 0, so the true case halts. This applies to every
[queue program](T19FIFO.md) and [branching program](T19Timer.md),
with any additional suffix. See Sister.gate, Sister.fifo,
Fence.no_extra and Twin.branching. The program itself is supplied once.
The available autonomous loop does not yet rerun that program on new data.

## Reproduce the checks

    bash check-lean.sh
    python3 check_sister.py
    python3 check_sister.py 1000010001010
    python3 check_sister.py --queue +10 +0F .01 .01 .01
    python3 check_sister.py --queue +10 +0F .01 .01 .01 .00 +11

The Python check compares the two word operations for 65,535 words
through length 15. It also compares predicted frontier words against
a direct simulator of the physical M7 table on all 32,767 starts through
length 14. There are 27,460 halts, 5,291 right sweeps and 16 entries
into the proved drift family. The two queue examples halt after 130,070
steps and enter the drift after 153,377 steps, respectively.

[T19Common.md](T19Common.md) reduces both termination conditions to
one shared family with arbitrary powers. The variant inserting one
bit after the first call needs just three fixed pairs of indices.
It also follows a halting M7 run through 19 restarts.

[Counting visits](T19Far.md) gives a family of bounded potentials.
Neither T19 nor M7 can visit a fixed cell infinitely often.

[M7 on left tiles](M7Tiles.md) gives another exact interpreter, a self-call
and a pass that restores an arbitrarily long row of data.

[One ternary program for T19 and M7](TriJoint.md) gives both halting
reductions with identical instructions and two boundary choices.

[Two unary prefixes](TriTimer.md) simulate any given number of M7
restarts by two first returns on the same suffix. They determine
halt, sweep or the exact remaining word.

[Iterating P with no deletion](TriWhole.md) gives two exact reductions.
Reaching a leading zero is equivalent to M7 halting. Eventual failure
is equivalent to B reaching zero. An infinite orbit avoiding both exits
is a sample of a live M7 orbit after at most two steps.
