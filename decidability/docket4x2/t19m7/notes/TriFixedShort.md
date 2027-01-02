# All M7 fixed points outside multiples of sixteen

[Overview](../README.md) · Run commands from [checks](../checks/).

Take the [M7 arithmetic function](M7Double.md) B. If 16 does not
divide n, then

    B(n) = n   iff   n = 3 · 2^(12+2j) − 1092   for some j ≥ 0.

This is unbounded in n. It classifies all positive fixed points with
exactly two leading zeros in physical tape order. In the
[trit formulation](TriRotate.md) it concerns repeats that accumulate
one turn and have a binary representative starting in this way.

The proof uses the run structure developed in
[sections 25 and 26](../../../targets/4x2-gliders2.md).
For a positive fixed point n, realising its B step four times gives
a representative in the level 3 invariant. This keeps the numerical
value at each step. The leading zeros below are the low-order bits.
There must be a decomposition

    0^(2a+2) E(b) D(i) D(j) w
    E(b) = 1^(2b+2) 0       D(i) = 1^(2i+1) 0.

If a>0, then 16 divides n. In the case a=0, an input with w
starting in 1 has one of the known explicit returns on covered
words. Comparing just a few low bits excludes b=0, b≥2, and
(b,i)=(1,0). For b=1 and i≥1 we have n=444 mod 512, so
[the earlier classification](../../../../lean/Decidability/M4N2/Gliders/T19M7/Arithmetic/M7Fixed.lean) applies.

Otherwise the invariant forces b=1 and j=0. Again i≥1 gives
the known residue. At i=0 the word has value 700+2048·value(w).
Since w is empty or starts in 0 this gives 700 mod 4096.

## The last residue

No n=4096d+700 is fixed. Here is the calculation in
[TriFixedShort](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fixed/TriFixedShort.lean). Write z=16d+2. The earlier
peel_next applied to n=4(16·2(2z+1)+15) forces

    B³(2z) = 8z+6.

Every odd B output is 3 mod 4, with unique input (output+1)/2.
Every factor of two can be removed from a B output to get another
B output.

* If B²(2z) were odd, writing it as 2r+1 would give B(r)=4z+3,
  hence r=2z+2. But then 2r+1 is 1 mod 4.
* Thus B²(2z)=4k with k of even 2-adic valuation, by the positive
  even result in the next step. This gives B²(k)=4z+3 and B(k)=2z+2.
* Removing the factor four shows k is a B output. An odd k would
  then be 3 mod 4, forcing B(k) divisible by four. Thus k=4r,
  again with r of even valuation. Now B²(r)=z+1 and B(r)=z/2+1.
  Removing the factor two from this last output gives the impossible
  odd output 4d+1.

[TriFixedForm](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fixed/TriFixedForm.lean) proves form, short and classify
using this exclusion and the imported M7 invariant. Both files need
only propext and Quot.sound. Run bash check-lean.sh.

The possible positive fixed points **divisible by 16** remain open.
The separate [finite cycle search](TriPeriod.md) excludes new ones
below 2^50.
