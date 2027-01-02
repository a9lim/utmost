# T19. Searching for additive automaton ranks

This experiment tests ranks on the recursive calls of H in §18 of
`decidability/targets/4x2-gliders2.md`. Here F deletes the first letter
of a live H answer. The parent 1 0^k 1 v calls v first and then F(v)
when v starts with an odd number of ones and returns a live answer.
We restrict the test pairs to genuine calls between odd-leading words
ending in 1. Neither word is the stopping word 111001. A contradiction
on a subset suffices for the full call graph. It leaves open ranks on
a smaller invariant domain or on groups of steps.

## Results

| Class | Exact negative result |
| --- | --- |
| Same deterministic binary table for all coordinates | Through 8 states, either reading direction |
| Independent table and reading direction per lexicographic coordinate | Through 5 states per coordinate |
| A nonincreasing score bounded below on all binary words and unbounded on the active inputs | Through 6 states, either reading direction, with the normalization below |
| Reversible table, one real score | All sizes, both directions, by the [long-gap argument](reversible.md) |
| Structured windows and counters in families.py | All 1,321 tables tested, both directions |

All states reachable from a distinguished initial state count. A score adds
one signed weight per transition and a final weight f(q). Replacing a weight
on q → r by w + f(r) − f(q) absorbs the final weight up to a constant.
For a fixed table, the features of a word are its counts of each labeled
transition. A row is the parent vector minus the child vector. A strict
rank requires a positive dot product on every row.

A nonzero nonnegative integer combination of rows with sum zero disproves
strict descent. This also handles lexicographic weights on that table.
An earliest decisive coordinate on the finite support would have all
changes nonnegative and at least one positive. This covers commutative
natural sums of ordinals using Cantor normal form. Ordinary ordinal
addition depends on the ordering of transitions and is outside this test.

## Checking

Run the following from this directory. The supplied calls are checked
against the two implementations in the parent directory.

    for f in ordered_L ordered_R lex4 lex5; do
      gzip -dc "$f.txt.gz" > "$f.txt"
    done
    python3 validate.py
    export OMP_NUM_THREADS=2
    g++ -std=c++20 -O3 -march=native -fopenmp full.cpp -o /tmp/t19-full
    g++ -std=c++20 -O3 -march=native -fopenmp lex.cpp -o /tmp/t19-lex
    g++ -std=c++20 -O3 -march=native -fopenmp weak.cpp -o /tmp/t19-weak
    /tmp/t19-lex 1 5 0 1 < lex5.txt > /tmp/t19-lex-core
    cmp lex5.txt /tmp/t19-lex-core

The last run must print `certified core 9032` and zero unresolved.
For each table it seeks a score nonincreasing on every row, with the
sum of all the changes strictly positive. Failure forces ties on every
one of the 9,032 calls. A common set of ties works for all tables and
both directions, so arbitrarily many independent coordinates cannot
separate these calls. The check uses exact integer contradictions. The
five-state check was also rerun with the undefined behavior sanitizer.
The four-state file is a smaller example using the same reasoning.

To search for a core, form a larger input by combining ordered_L.txt
with the output of hard.py and removing duplicates. Use the same command
without the final 1 to run multiple passes. Each pass removes calls a
weak score can separate. Only the final fixed point is needed to check
the negative result. Different scheduling may change the intermediate
sets.

For strict descent, size eight takes most of the time.

    for d in L R; do
      for n in {1..8}; do
        /tmp/t19-full "$n" 390 "$d" 1 < "ordered_$d.txt"
      done
    done

Optional trailing arguments 16 and i split the work into 16 disjoint
parts numbered 0 through 15. The first 390 rows go through an equal or
opposite vector filter. Hash matches are confirmed by recomputing the
full integer vectors. The remaining systems go to exact.hpp. For eight
states quick.hpp first proposes a dependency using doubles, then
recomputes the weighted sum from the original integer vectors using
integer coefficients. A failed verification falls back to exact.hpp.
The search never counts a timeout as a refutation. Only a certificate
discards a table. The output must show zero survivors.

Tables use discovery order of states. A certificate depending only on a
prefix of a table applies to all its completions. The number of represented
tables through eight states is 12,927,725,230 per direction. The counts
at exactly eight were as follows.

| Direction | Represented | Individually tested | LP calls | Fallback | Survivors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Left to right | 12,665,445,248 | 5,177,365,701 | 250,169,663 | 3 | 0 |
| Right to left | 12,665,445,248 | 3,764,564,143 | 195,632,815 | 0 | 0 |

## Weak scores

    python3 extra.py > /tmp/t19-extra
    python3 longer.py > /tmp/t19-long
    for d in L R; do
      for n in {1..6}; do
        cat "ordered_$d.txt" /tmp/t19-extra /tmp/t19-long | /tmp/t19-weak "$n" "$d" 1
      done
    done

A bounded-below additive score has no negative-weight accessible cycle.
Shortest path potentials from the initial state therefore make all local
costs nonnegative. Adjust final costs and add a common constant to make
them nonnegative too. Unboundedness needs a positive edge on a repeatable
cycle. The check asks for positive total cost on a superset of all such
edges, nonnegative costs, and nonincrease on all calls in the sample.

The common first bit read is 1, so it can be removed and its successor
taken as start. Unreachable residual states are discarded. On the right
this treats inputs ending in 1. On the left this tests unboundedness on
nested parents, whose residual language lies in 0* (11)+ (0 Σ* | ε).
The possible cycles are in the initial zeros, the run of ones, or
accessible after the next zero. Additional left-to-right inequalities
come from first calls 0^k 11 r → r after stripping the common bit.
Here r may start with any even run of ones followed by zero and arbitrary
bits. Append many repetitions of a fixed period and finish with 11.
Nonincrease implies the parent pays at least the child's cost over a
common period of the eventual cycles. These are necessary inequalities
on the full call graph. Weak impossibility leaves bounded scores open.

## Larger structured tables

With NumPy and SciPy installed, run

    python3 hard.py > /tmp/t19-hard
    OPENBLAS_NUM_THREADS=1 python3 structured.py L /tmp/t19-hard
    OPENBLAS_NUM_THREADS=1 python3 structured.py R /tmp/t19-hard

Each smaller table is a quotient of one of 185 larger tables. Local scores
lift through the quotient, so it suffices to rule out those 185. For each
table, either there is a zero row or an opposite pair, or a numerical
solver proposes support for a positive dependence. Gaussian elimination
and the final check use exact integers or rationals. A miss is reported
separately. Both directions finished with no misses.

## Difference words and the power rule

[The two-rule notes](../../notes/T19Power.md) distinguish a change of coordinates
on the old calls from the new call graph after factoring the recursion.
The same strict additive test ruled out tables through 7 states on
the old calls conjugated by d. It ruled out tables through 6 states
on the new nonbase calls of both J and T. These runs used the full
input in each reading direction.

    for d in L R; do
      python3 difference_calls.py < "ordered_$d.txt" > "/tmp/t19-diff-$d"
      for n in {1..7}; do
        /tmp/t19-full "$n" 390 "$d" 0 < "/tmp/t19-diff-$d"
      done
    done
    for op in J T; do
      python3 power_calls.py "$op" > "/tmp/t19-power-$op"
      for d in L R; do
        for n in {1..6}; do
          /tmp/t19-full "$n" 390 "$d" 0 < "/tmp/t19-power-$op"
        done
      done
    done

These obstructions concern all the indicated call pairs. The separate
question of ranking only the narrower boundary tests remains open.
