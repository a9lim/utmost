# T19 as a two-rule evaluator

[Overview](../README.md) · Run commands from [checks](../checks/).

T19 has code 3854597411 and table `1LA0RB_1LC1RA_0LD---_0RA0LC`.
These notes continue [§18 of the glider notes](../../../targets/4x2-gliders2.md).
The result is a reduction. T19 scan totality remains open.

[Finite control and Boolean formulas](T19Control.md) gives the halting
encoding and proofs for the same machine.
[The exact halting reduction](T19Live.md) shows that testing for an
ordinary word result is equivalent to deciding T19 on arbitrary starts.
[Repeated reading and a counter](T19Counter.md) proves that both languages
are nonregular. [Subroutines called on zero](T19Handlers.md) describes
a conditional operation and its exact limitation.
[An additive obstruction](T19Watch.md) rules out classification by any
finite collection of deterministic automata with additive weights.

[Testing a counter](T19Balance.md) adds an internal zero test and
exact balance at the end of execution.

[Table lookup](T19Lookup.md) implements a binary table of arbitrary
size with a unary query.

[A queue of executable instructions](T19FIFO.md) gives a mode switch
and explains why this family still has a one-counter decision procedure.

[Arbitrary finite control](T19Timer.md) implements deterministic
automata and layered branching programs with a fixed selector.

[One added bit](T19Paired.md) gives a decidable conjunction of halting
questions and the exact effect of a distant one.

[The sister machine M7](T19Sister.md) uses the same two rules with a
different exit condition and a restart at the left edge.
[One integer map](T19Gold.md) gives an equivalent reachability problem
for T19 using only floors of multiples of the golden ratio.

## The remaining test in the original coordinates

[Common inputs for both machines](T19Common.md) sharpens the
earlier two-parameter reduction. In the coordinates of
[T19Tests.lean](../../../../lean/Decidability/M4N2/Gliders/Scan/T19Tests.lean)
choose any natural numbers s, i, n and any finite word x. Put

    w = 1^(2s+3) 00001 0^(2i+1) 10110 x.

For the original crossing H the tests are

    H^(n+1)(w)          all s,i
    H^n(1 H(w))         only (s,i) = (0,0), (1,0), (1,1).

Either a word or a certified stop counts as a finite result. The second test
inserts a single one after the first crossing. The original scan is total
if and only if all these computations have finite results.
[seeds_iff](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/T19Level.lean) proves this equivalence.
`decided_of_seeds` constructs a machine decider from the test hypothesis.
The converse is about scan totality. A machine decider obtained by another
method need not give this test hypothesis.

## Conventions and coordinates

Read expressions in function composition order, with the innermost call on
the right. In an argument, a string immediately before a word denotes
prepending those bits. The empty word is ε. A stop propagates out of every
pending call. It differs from having no finite evaluation at all.

Absorb the first two ones of a crossing by H(11w) = 11 J(w).
The two rules for J are

    J(1^(2r) 0 u)          = 0^(2r+2) 1 u
    J(1^(2r+1) 0^(s+1) 1 x) = 1 J^(r+1)(1^s J(x)).

The first rule also uses an implicit 0 at the right blank. Stop at 1001 and
at 1^(2r+1) 0^s. The wall 1001 has a self-call if expanded, since J(ε) = 001.
The stop agrees with one expansion when the stopping rule is retained.

For a word w take d(w) to be its adjacent XORs, with a final comparison
against 0. The inverse takes suffix XORs. Define e(w) = d(1w), a bijection
from arbitrary bit words to words of odd weight. The identity T(e(w)) =
e(J(w)) puts the calculation in difference coordinates. Let τ flip the
first bit and take τ(ε) = 1. Then

    T(0^(2r) 1 u)          = 1 0^(2r+1) 1 τ(u)
    T(0^(2r+1) 1 0^s 1 x) = 0 T^(r+1)(0^s T(x)).

Stop at 01011 and at 0^(2r+1) 1 0^s. The equations use r,s ≥ 0 throughout.
[T19Power.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Power.lean) relates J to the original scan.
[T19Difference.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Difference.lean) defines T independently and
proves `conjugate` and `totalT_iff`.

## How input becomes a program

Let P be any finite string of the instructions J and prepend-one, written
J and 1. Replace each J by 11 and each 1 by 0 to form φ(P). A single J
call implements the whole expression

    J(1 φ(P) 01 x) = 1 J P J(x).

For instance P = J11 gives φ(P) = 1100 and J(1110001x) = 1 J²(11 J(x)).
[`Program.compile`](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Program.lean) proves equality of result sets.
The identity transfers an arbitrary finite composition into a single
input. It does not by itself supply a universal computation model.
In differences replace the instructions by T and prepend-zero to get P′.
The identity becomes T(d(11φ(P)) 1 z) = 0 T P′ T(z) for odd-weight z.

Give J width two and each bit width one. The two ordinary rules preserve
width and decrease the sum of 2 raised to the width on the right of each J.
The only growth step reads a missing blank after an even run. Any failure
of finite evaluation must therefore visit this boundary infinitely often.

At such a visit the expression uses only 1 and J. One or two even runs
after the last odd run force a stop. A stack of only even runs finishes.
When there are three trailing even runs, the following transfer applies.

    U J 1^(2r+1) J 1^(2a) J 1^(2b) J 1^(2c)
    ↦ U 1 J^r 1 J^a 1^(2b) J 11 J 1^(2c) J

Inside a longer expression the same transfer consumes a zero on the
right. [T19Stack.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Stack.lean) proves it in the direction needed
for termination. Stripping the other even runs leaves a suffix made of
odd zero gaps followed by ones. Compiling the remaining stack yields the
regular test language for J in `Program.restricted_iff`.

    1 (0* 11)* 00 11 (0 (00)* 1)+

The last 11 determines the split. The counting series is
z^7 (1-z) / ((1-z-z²)(1-2z²)), so the exponential growth factor is
the golden ratio.

## The block rules

In differences define A(r,s) = 0^(2r+1) 1 0^s 1, B(i) = 0^(2i) 11,
L(r)(y) = 0 T^r(y), and δ(v) = 1 τ(v). Each letter in A* or B+ can
have its own parameters. The regular test language becomes

    A* A(r,1) 01 B+.

The suffix initializes the computation through
T(01 B(i) v) = 010 B(i) δ(v). When T(x) = 010 Z, an odd second parameter
pushes blocks.

    T(A(r,2s+1) x) = 010 B(0)^r B(s+1) Z

If T(x) = 010 B(j) v, an even second parameter pops a number and calls
the evaluator a number of times controlled by it.

    T(A(r,2s) x) = L(r) L(s) L(j+1) (0 T(τ(v)))

The inner exponent j+1 comes from the data. The following three formulas
are convenient for following an actual computation, including its stops.

    T(0^(2s)   10 v)            = 10 B(s) v
    T(0^(2s+1) 10 B(j) B(i) v) = L(s) L(j) (0^(2i) T(0 T(01 v)))
    T(0^(2s+1) 10 B(j) B(i) B(l) v)
        = L(s) L(j) (0^(2i) 10 B(1) B(l) δ(v))

See [T19Blocks.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Blocks.lean) for `pop_rule`, `pop_direct`, `rich`
and `short`. All equality statements use sets of possible results.

## The invariant that removes two parameters

After the initialization A(r,1) 01 B+ any live answer has, after its
initial zeros, one of the following forms.

    10 B(j) B(i) B(l) 0^(2a) 1 v
    10 B(1) B(i) 1 v

They can overlap. Their union, `Has Tight`, survives prepending
arbitrary zeros or any successful call to T. The proof in [T19Invariant.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Invariant.lean)
counts complete B blocks before the remaining slot 0^(2a) 1 v.

* Any answer starts with 0^k 10 and a slot. One more call provides at
  least one block. An odd call on such a normalized word provides two.
* With two blocks the next call gives three or fixes the first to B(1).
  In the difficult case one examines the actual child calls realizing
  T(0 T(01 v)). If the answer to T(01 v) starts with just one zero, the
  next call pushes B(1). With more leading zeros a child already has two
  blocks, so induction gives the claim.
* With three blocks the explicit formula above gives B(1) B(l) δ(v)
  before the outer powers. With two blocks and first block B(1), the
  positive power in L(1) gives a further call. This proves `improve`
  and `preserve`.

There is a sharp bound for entering this set from an arbitrary input.
Four consecutive successful calls suffice. If arbitrary zeros may be
prepended between the calls, five suffice. Indeed the successive answers
have a slot, one block, two blocks, a third block or first block 1, and
finally the required form. With no intervening zero, either the first
answer already has one block or the next three calls just push B(0).
The shortest necessary bounds are witnessed by

    T³(110111)    = 101111100111
    T(0 T³(110111)) = 001000111100101.

Neither result has the required form. See `four`, `five` and `witnesses`
in [T19Invariant.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Invariant.lean). The bounds are conditional on
successful evaluation. They give no bound on the number of internal calls.

The direct formulas also give short evaluations on three blocks. At one
initial zero the result has an even number of leading zeros. Every
subsequent pure power then pushes blocks. When j > 0, L(j) in the
three-block formula leaves one initial zero and at least three blocks,
so the next power is explicit. When j = 0 the remaining computation
starts at a word whose first block is B(1). For the proof of all powers,
[T19Small.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Small.lean) maintains the smaller condition that on
odd leading length 2s+1 either s ≤ 1 or j > 0. The case s = 1, j = 0
explains the test with an extra leading zero.

Before transferring the M7 invariant the tests in differences are

    q = 0^(2s+1) 10 B(1) B(i) 1 0^(2a+1) 1 v,   v of even weight
    T^(n+1)(q)           and           T^n(0 T(q)).

The second expression inserts a zero after the first result, then makes
n calls. A stop at any point suffices. For u = 0^(2a) 1 v let X = T²(0u).
The direct equation at the outstanding test is

    T(q) = L(s) L(1) (0^(2i) T(00 X)).

An even leading zero count in X gives a direct pass through the three-block
case by `bypass`. In particular a suffix u beginning with an odd number
of zeros is always covered this way. This gives `boundary_iff`. The bridge
back to the original crossing tests is [T19Narrow.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Narrow.lean).

## Checking the results

The Lean target treats warnings as errors. The final
`seeds_iff` and `decided_of_seeds` use only propext and Quot.sound.

    bash check-lean.sh
    python3 difference.py
    python3 iterate.py
    python3 jstack.py
    python3 program.py
    python3 check_blocks.py

The Python programs cross-check the equations on finite samples.
`difference.py` and `iterate.py` compare against H through input length 18.
`jstack.py` checks the small steps through length 15. `program.py` checks
331,792 program and data pairs, including the difference representation,
and counts the regular language. `check_blocks.py` checks 13,824 block
tuples and 13,824 boundary words, with each continuation taken through
six crossings or an earlier stop. `blocks.py` also contains a random
probe of the leading data blocks. `jrank.py` and `jcontext.py` are
exploratory searches for scores between blank visits.

## Related work

* [T19LongGap.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19LongGap.lean) treats the finite family 111 0^k 1 v,
  k positive. Success at arbitrarily large gaps of a given parity suffices
  for every gap of that parity. An answer 1111z gives an exact reduction
  of success at k+2n to n further crossings on 11z. The fixed prefix
  in `ray` accounts for a family that inserts 11 on each crossing.
  The statements concern finite tapes. Run `python3 gapclass.py 18` and
  `python3 gapcheck.py 18` to compare the original and difference-bit
  classifications on both parities through suffix length 18.
* [Pattern certificates](../checks/pattern_obstruction.py), [run counts](run_obstruction.md),
  and [the automaton experiments](../checks/automata/README.md) concern proposed
  ranks on recursive calls. Their negative results do not settle the
  smaller boundary tests proved here.

[Counting visits](T19Far.md) gives a family of bounded potentials.
Neither T19 nor M7 can visit a fixed cell infinitely often.

[M7 on left tiles](M7Tiles.md) gives the second exact interpreter for M7.

[One ternary program for T19 and M7](TriJoint.md) gives both halting
reductions with identical instructions and two boundary choices.

[Transposing a full call](TriCross.md) identifies the returned bits
with the residual trit computation. One leading trit applies P to the
program. There is also a six-block transducer with an exact copy rule.

[The arithmetic recursion](T19Double.md) reduces the program to
three equations. [A trit test for totality](TriSettled.md)
covers all starting arguments through 2^52.
