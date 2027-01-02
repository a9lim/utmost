# T19 and M7 on finite tapes

**Both machines are open.** The reductions here apply to halting from
any state on any finite-support tape. They give short arithmetic
questions, a common interpreter and two conditional deciders. Neither
machine has a proof of standard universality.

| Machine | Transition table | Equivalent problem |
| --- | --- | --- |
| T19 | `1LA0RB_1LC1RA_0LD---_0RA0LC` | Does [A(n)](notes/T19Double.md) return a number? |
| M7 | `---1LB_1LA1RC_1RD0LC_0RC0LA` | Does the orbit of [B(n)](notes/M7Double.md) contain an odd number? |

[Complementing the bits and exchanging states](notes/T19Sister.md)
relates the two tables. This also exchanges the blank backgrounds,
so a solution on finite inputs does not transfer directly.
Start with [the common program](notes/TriJoint.md) to see where
the background enters. A single carry on the empty word differs.

## The arithmetic in six equations

Write E for the positive integers with an even exponent of 2,
including all odd numbers. Take n positive on the left and allow
n = 0 in the odd rule on the right.

    T19                                  M7
    A(2n−1) = 2 A(n)                     B(2n+1) = 2 B(n)
    A(2n)   = 4n+1        (n in E)       B(2n)   = 4n−1        (n in E)
    A(4n)   = 2 A(A(n))   (n in E)       B(4n)   = 2 B(B(n))   (n in E)

On T19, stop at 1 and 20 and propagate the stop. These are literal
self-calls. A numerical answer means yes. A stop or the absence of
a finite derivation means no. A larger recursive argument can still
return, as in A(36) = 2 A(40) = 162. On M7 use B(0) = 0. The bound
B(n) < 2n for n > 0 proves that B is total. A positive even orbit
can grow forever, so testing for a repeated integer misses some
nonhalting computations.

The [reflection theorem](notes/M7Double.md#reflection) connects the
equations at every iteration. For n > 0, m ≥ 0 and n + m = 2^k,

    Bʲ(m) > 0  iff  Aʲ(n) returns y < 2^(k+j).
    In this case Bʲ(m) = 2^(k+j) − y.

There is also a **total** [T19 map G](notes/T19Gold.md) with the
equivalent question of reaching zero. It uses p(n) = floor(φn).
Its [M7 counterpart](notes/M7Golden.md) can call itself at 2140.
[Two evaluations at consecutive Fibonacci numbers](notes/TriFib.md)
detect exactly whether an M7 call returns a positive number below a
given Fibonacci bound.

## What would suffice to decide them?

* **T19.** In the [trit interpreter](notes/TriJoint.md), a single
  call H always finishes. Follow H(x) = D(y) by replacing x with y.
  The depth is the least width of a prefix already forcing a D answer.
  [Bounded depth](notes/TriDepth.md) on an infinite orbit is equivalent
  to a finite prefix returning to an extension of itself after a positive
  number of steps. A search for these certificates decides T19 **if
  every infinite orbit has bounded depth**. The equivalent condition
  in the golden-ratio coordinates is eventual periodicity of the
  decrements. A stronger conjecture is [settlement](notes/TriSettled.md)
  with just the known stops.
* **M7.** On an orbit consisting entirely of positive even numbers,
  [bounded gaps](notes/TriGap.md) 2n − B(n), eventually periodic gaps
  and a finite certificate on low bits are equivalent. A search for
  these certificates decides M7 **if all such orbits have bounded
  gaps**. There is no requirement for a common bound across inputs.

These equivalences and conditional algorithms are proved in Lean.
Both bold hypotheses are open. A counterexample to either would
show a limitation of the corresponding algorithm.

## What has been checked at finite sizes?

The following bounds use independent external enumerations. Lean
proves the reductions to the finite checks. The enumerations are
outside the kernel.

| Search | Result |
| --- | --- |
| [T19 settlement](notes/TriSettled.md) | All 32,951,280,099 trit words of width at most 50 settle. Hence every A input through 2^52 has a finite derivation, counting stops. |
| [T19 depth](notes/TriDepth.md#how-often-a-long-prefix-is-necessary) | Every block of seven steps on an unsettled orbit would need a step of depth at least 48. |
| [M7 cycles](notes/TriPeriod.md) | Every positive even B cycle contained below 2^50 is one of 19 known fixed points. |
| [M7 gaps](notes/TriSeedSearch.md) | Every positive even orbit whose gaps stay below 2^48 eventually follows a known drifting family. There is no restriction on initial size. |

For a result without a size bound, [the fixed point theorem](notes/TriFixedShort.md)
classifies every B fixed point outside multiples of 16. The known
values are rⱼ = 3 · 2^(12+2j) − 1092 for j ≥ 0.

## Does it look universal?

There is genuine programming structure. The machines can [read an old
bit](notes/TriRegister.md) through arbitrarily many newer writes,
[reuse one reader](notes/TriSerial.md) and [assemble a program and run
it](notes/TriEmit.md). T19 can execute [arbitrary finite branching
programs](notes/T19Timer.md) and [test a counter](notes/T19Balance.md).
The constructions supply finite instructions or fuel in advance.
No construction here sustains an unbounded simulation on a finite
initial tape. [Every fixed cell](notes/T19Far.md) is visited only
finitely often, so a simulation that ran forever would have to move
its working data. This leaves the possibility open.

## Reproduction

From the repository root, build the [proof tree](../../../lean/Decidability/M4N2/Gliders/T19M7.lean)
and run a short independent check with Python 3.10 or later.

```bash
(cd lean && lake --wfail build Decidability.M4N2.Gliders.T19M7)
bash decidability/docket4x2/t19m7/checks/check.sh
```

The opt-in Lake target uses the existing scan proofs. It requires
neither emitted class tables nor Mathlib. The root prints the axioms
of selected theorems. The executable reductions use `propext` and
`Quot.sound`. Some implications about infinite runs also use
`Classical.choice`.

[check.sh](checks/check.sh) recomputes small cases, checks integer
certificates and compares saved logs from independent implementations.
For the full enumerations, use the commands in the individual notes.
Those commands run from [checks](checks/) and can overwrite the saved
logs. Use a copy of that directory for fresh runs. They use GCC with
C++20 and can take much longer. Leave Python assertions enabled.
[Automaton ranks](checks/automata/README.md) have separate commands
in their own directory, including instructions for the compressed inputs.

## Guide to the other notes

| Topic | Where to look |
| --- | --- |
| The scan | [Two rules](notes/T19Power.md), [ordinary returns and blank bounds](notes/T19Live.md), [one extra bit](notes/T19Paired.md) |
| The two boundary conventions | [Common inputs](notes/T19Common.md), [measuring blank use](notes/T19Relay.md), [keeping the whole answer](notes/TriWhole.md) |
| Program encodings | [Boolean formulas](notes/T19Control.md), [replay](notes/T19Replay.md), [a counter](notes/T19Counter.md), [calls on zero](notes/T19Handlers.md), [table lookup](notes/T19Lookup.md), [a queue](notes/T19FIFO.md) |
| Limits of additive methods | [Run and pattern counts](notes/run_obstruction.md), [weighted automata](checks/automata/README.md), [permutation actions](checks/automata/reversible.md), [classification by two-sided scores](notes/T19Watch.md) |
| Interpreter | [Left tiles](notes/M7Tiles.md), [Fibonacci addition](notes/M7Fib.md), [trit transposition](notes/TriCross.md), [online histories](notes/TriOnline.md), [finite approximations](notes/TriBuffer.md) |
| T19 orbits | [Cycle correspondence](notes/TriDuality.md), [a first failure](notes/TriMinimal.md), [prefix rules](notes/TriCylinder.md) |
| M7 orbits | [Repeated calls](notes/TriFold.md), [rotation](notes/TriRotate.md), [residues](notes/TriResidue.md), [pending bits](notes/TriDrift.md), [insertion](notes/TriInsert.md) |
| Transfers between the machines | [Rescue by one bit](notes/TriSeed.md), [two halting tests](notes/TriSeedHalt.md), [restart counts](notes/TriBudget.md), [two prefixes](notes/TriTimer.md), [one prefix](notes/TriTimerOne.md), [reusing a reader](notes/TriRecycle.md) |
| Arithmetic dynamics | [After an odd value](notes/TriAfter.md), [bounded gaps](notes/TriBandGap.md), [rational cycles](notes/TriFraction.md) |
