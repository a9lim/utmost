# Identifying an M7 fixed point by one T19 record

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the [trit evaluator](TriJoint.md), writing H− for T19 and H+
for M7. Fix a trit word z for which **one** H− call hits. At the
moment the interpreter enters H−(ε), read off the pending binary
instructions s, in the order they would be executed. This is a
deterministic record. Let

    δ = width(z) − length(s) ≥ 0
    T(2r)   = 1 0^r
    T(2r+1) = 2 0^r.

Pick a≥0 such that j=2a+1−δ≥0 and put X=z T(j). Evaluate H−(X).
This gives exactly the result of running s from D(2 1^a) on the
negative endpoint. The following three rows are the full test.

| Type | H−(X) | Additional condition | c |
|---|---|---|---|
| Direct | D(1z) | none | 1 |
| Late | D(0y) | H−(y)=N(z) | 1 |
| Early | N(y) | H−(y)=D(0z) | 0 |

For a match use the binary word and number

    w = 1^(2a+1) 00 s c 0
    n = 2 mask(w).

Read the complement least significant bit first for mask.
Then B(n)=n and the bit length of n is width(X)+3. Conversely,
**every positive fixed point** comes from this test. The parameters
a,s,c,z,j are uniquely determined. Moreover **s alone determines
the fixed point** among all matches. The same holds for z alone.

### Example

For every r≥0,

    z = 0^r 1010          s = 00100010 0^(2r)
    δ = 0                 a = 0, j = 1
    n = 3 · 2^(12+2r) − 1092.

These are direct. The [classification for a=0](TriFixedShort.md)
is complete. Any new solution must have a≥1.

## Where the boundary matters

In [the trit loop](TriRotate.md), the repeated argument is **1X**
in the direct case. In the late case some Y=y T(k) with k≤j and
width(Y)=width(X) satisfies

    H+(Y)=N(X)      H+(X)=D(0Y).

The repeat is **0Y**. Only the second step gains an extra unit
of score beyond the ordinary increase by one. In the early case
some Y=y T(k) with k≤j and width(Y)=width(X)+1 satisfies

    H+(X)=N(Y)      H+(Y)=D(0X).

Now the repeat is **0X** and only the first step gains that extra
unit. Thus the last two bits 00 of a shortest representative detect
precisely the early case. The other cases end in 10.

To derive the table, remove the last zero of a shortest fixed-point
word. The negative interpreter then finishes in N(x). Calling H−(x)
must reach the empty call with the original pending word after the
initial header. The last pending tick comes from an expansion of
0 or 1. In the 1 case the tick is preceded by a turn. In the 0 case
either both ticks remain or one has called N data and left a turn.
Separating these possibilities gives the three rows. Extending
the shorter hit by T(j) moves the δ lost units into this suffix,
so the remaining call is H−(T(2a+1)) with s pending. It gives the
specified D(2 1^a).

## Changing two parts of the input

Starting at **any** live M7 program, prepend any positive number
of pairs of ones. The result halts on visit 1, counting from 0.
In arithmetic, B(4n)=2B²(n) if B(n) is even. On a live orbit B²(n)
has even valuation, so B²(4n) is odd. This repeats for all larger
powers of four because every odd number has even valuation.

For a matched w, flipping just the bit c and also prepending any
number of pairs, including zero, makes the first P fail. The machine
sweeps on visit 0. Indeed extending 2 1^a by any number of ones
preserves the data tag returned on s by the suffix law. The other
choice of c now gives D data, and the final tick again gives D.
So if two matches share s, they have the same c. The scaling result
forces the same a, and the trit equations then determine z and j.

## Verification

* [TriResidue](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fixed/TriResidue.lean) and [TriResidueFold](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fixed/TriResidueFold.lean)
  prove the record representation, the final tick alternatives and
  fixed_iff.
* [TriResidueType](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fixed/TriResidueType.lean) gives Cut.unique, Cut.size
  and the three lifted positive calls.
* [TriScale](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriScale.lean) and [TriResidueUnique](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fixed/TriResidueUnique.lean)
  prove scale_live, Cut.record, Cut.by_trits and Cut.other.
* [check_residue.py](../checks/check_residue.py) tests all 88,573 trit strings
  through ten trits, checking each of the 7,415 hits at seven scales.
  It also checks the actual M7 table on the 700 inputs obtained by
  varying the penultimate bit and the scale of 50 fixed points.
  See [the log](../checks/residue.log).

    bash check-lean.sh
    python3 check_residue.py
