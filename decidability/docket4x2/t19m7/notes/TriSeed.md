# Which M7 inputs can be rescued with one bit?

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the [arithmetic formulation](M7Double.md). A first M7 return
on n exists exactly when B(n)>0. Consider a failed input r, so B(r)=0.
Add one bit strictly above all its set bits.

    Is there a k with r < 2^k and B(r + 2^k) > 0?

**This problem is equivalent to halting of T19 on arbitrary finite
starts.** The quantifier over k matters. Each single k has a total test.
Also, a positive return can restart M7. See [the optimal prefix tests](TriSeedHalt.md)
for how to ask the same question using actual M7 halting.

## Direct trit encoding

Start with any [T19 trit word](TriJoint.md) x. Build a binary integer
R(x) from left to right, **most significant bit first**.

1. Write a 1.
2. Replace each 0, 1, 2 of x in order by 11, 00, 001 respectively.
3. Finish with 00.

Its bit length is |x|+3, with trit weights 2, 2, 3. Always B(R(x))=0.
For j≥0, put k=|x|+3+j. Thus j counts zero bits **between** the
new 1 and the code.

    B(R(x) + 2^k) > 0
       iff  j is odd and T19 hits on x in at most j+1 calls of H−.

A call count includes the final hit. If T19 hits in a calls and
[Y(x)](TriOnline.md) is the binary history, its length is |x|+2+a.
Write c(Y)=1+value(Y) in little-endian order. For odd j we have

    B(R(x) + 2^k) = 2 max(0, 2^k − c(Y(x))).

A certified stop or an infinite T19 orbit makes every extension fail.
The least eligible j on a hit is a−1 for even a and a for odd a.
For example R(ε)=4 and Y(ε)=001, so R(ε)+16 gives B(20)=22.
R(2)=36 never succeeds.

### In actual tape order

In the common binary coordinates, write a 1, then the following blocks
for the trits of x in **reverse trit order**, then 0 1^j 0.

| Trit | Block |
|---|---|
| 0 | 00 |
| 1 | 11 |
| 2 | 011 |

Call this binary program w. Its length is k. Run M7 in A on
1[1] complement(w). The first finite evaluator P on w has exactly
the same success condition. On success,

    P(w) = 1 Y(x) 0^(k−length(Y(x))) 1.

So the machine restarts with a copy of the full history and the
unused padding. The final 1 is physically a blank. For x=ε and j=1,
w=1010 and P(w)=100101. For the [ten-blank example](TriOnline.md),
j=7 gives a sweep. With j=9 the physical M7 table halts in 20,019
steps. At j=10 it sweeps again. The spacing parity cannot be dropped.

[TriSeedCode](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedCode.lean) and [TriSeedRead](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedRead.lean)
prove closed, encoded, exact_read, answer, accepts and decided.
[TriSeedLength](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedLength.lean) proves that each history ends in 1
and contains 0, giving the exact cutoff. [TriSeedWord](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedWord.lean)
proves probe_iff and first_return on the explicit words.

## Going in the other direction

Every failed r admits **at most one** pair (p,s) with the following
behavior. If it has such a pair, p is a bit and s is positive.

    B(r + 2^k)>0 iff k mod 2=p and s<2^(k+1),    whenever r<2^k.
    On a positive return B(r + 2^k)=2^(k+1)−s.

If there is no pair then all the single-bit extensions fail. Write E
for positive integers of even 2-adic valuation, and A for the partial
[T19 arithmetic recursion](T19Double.md). The possible pairs follow
four rules. A failed positive even r has the form 4u with u in E.
The omitted parts of the rules below are recursive lookups of (p,s).

| r | Look up | New pair |
|---|---|---|
| 0 | none | (1,1) |
| 2u+1 | u | (1−p, 2s) |
| 4u and B(u)>0 | B(u) | (1−p, 2s) |
| 4u and B(u)=0 | u | (p, 2A(s)) |

The last row requires a numerical answer from A(s). The proof uses
B(4u)=2B(B(u)). A positive first inner result below a new high bit
propagates that bit one place higher. When the inner result itself
needs the bit, apply [reflection](M7Double.md) to its distance s
from the next power of two. This gives exactly the last row, including
the cutoff. [TriSeed](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeed.lean) proves bridge, OpenTop.positive,
OpenTop.unique and gen_exact.

The lookup arguments decrease strictly even in the third row, since
B(u)<2u. Record just a U for each doubling and a V for each application
of s ↦ 2A(s). Reading the record from the base outward gives a finite
script applied to 1. This parsing uses **only B**, which is total.

* A record U^h alone gives distance 2^h.
* For a record containing a V, the initial U run must be odd.
  U^(2l+1) V gives twice c(Y(0^l)). An even run calls A(4^l),
  which has a certified stop.
* After a V the distance is 2c(Y(x)). A block U^h V appends a trit
  1 and l zeros to x if h=2l, or a trit 2 and l zeros if h=2l+1.
  A final U^j multiplies the distance by 2^j.

In particular the entire set S of distances, counting values once,
has both descriptions

    S = closure of {1} under U, V wherever defined
      = {2^j} ∪ {2^(j+1) c(Y(x)) : x hits on T19},   j≥0.

The trit parsing is reversible on the canonical code. This is
parse_code in [TriSeedSize](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedSize.lean). The set identity is
language in [TriSeedParse](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedParse.lean). The executable reverse
reduction parse and the conversion of a T19 decider to a one-bit
extension decider are in [TriSeedDecode](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedDecode.lean). Neither
conversion assumes a general algorithm for the partial A.

## Sharp finite bounds

For every d≥0 and odd b≥1 the following are equivalent.

* Every T19 hit through width d takes at most b+1 calls, counting
  the final hit.
* For every failed r written in at most d+3 bits, if any single higher
  bit succeeds, one succeeds after at most b intervening zeros.

Leading zeros in the chosen representation of r are allowed. The
reverse implication uses R(x) with exactly |x|+3 bits. In the forward
direction the parser can only save bits. A U costs at least one, a V
at least two. The last V and the first U account for the three-bit
overhead unless an even initial run has already forced a stop. See
search_iff in [TriSeedBudget](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedBudget.lean). Similarly settling
every input through d with the known T19 stops is equivalent to
settling the parsed tests through d+3 bits.

## Checks

    bash check-lean.sh
    python3 check_seed.py

The [independent Python checks](../checks/check_seed.py) compare 177,144 encoded
programs with the explicit word evaluator, all 18,647 failed arithmetic
inputs below 2^17 against the parser at all higher positions through 25,
and both short prefix pairs on all 131,071 words through length 16.
The physical examples use a direct simulator of M7. See
[check-seed.log](../checks/check-seed.log). The [gap searches](TriSeedSearch.md)
use the same language S to classify live M7 orbits of arbitrary input
size with bounded gaps.

## Width 50 gives an exact M7 bound through 53 bits

The [complete trit search](TriSettled.md) records the first widths
with each new maximum cost on hits, including the final call.

| Cost | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| Width | 0 | 7 | 9 | 22 | 23 | 29 | 33 | 44 | 48 |

There are 3, 5 and 8 hits costing nine at widths 48, 49 and 50
respectively. None cost more. The independent enumeration bounds
even the number of continuing steps on *all* inputs by nine,
which also suffices for the bound of ten calls on hits. By search_iff
every recoverable failed input through 53 bits can be recovered with
at most **nine** intervening zeros. The 51-bit code R(100120001102212002210)
needs all nine, with first successful extra bit at index 60.
See [the histogram](../checks/downblanks50.log) and [the checks](../checks/check_seed.py).
The exhaustive counts here are ordinary programs outside Lean.
