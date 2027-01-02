# Two T19 evaluations detect a bounded positive M7 result

[Overview](../README.md) · Run commands from [checks](../checks/).

Let b₀ = b₁ = 1 and bₖ₊₂ = bₖ + bₖ₊₁. Write p(n) = floor(φn),
where φ is the golden ratio. Use [the total recursion f for T19](T19Gold.md)
and [the partial recursion F for M7](M7Golden.md). Set

    fall(2) = 1
    fall(x) = f(x)  otherwise.

This treats 2 by the simple decrement rule. It changes the G = p ∘ f
orbit of 2 from 2 → 0 to 2 → 1 → 0. No other orbit enters 2, since
p omits that value. All subtractions below truncate at zero.

## Testing an M7 call

For every m > 0 and k ≥ 0, the following are equivalent.

* Both fall(bₖ − m) and fall(bₖ₊₁ − m) are positive.
* F(m) has a finite positive answer r < bₖ.

In fact if F(m) = r > 0 then **fall(bᵢ − m) = bᵢ − r** for every i.
Either positive test then recovers r by subtraction. For example, take
m = 289. The tests at b₁₄ = 610 and b₁₅ = 987 give 0 and 211.
At 987 and 1597 the results are 211 and 821. Both give r = 776.

The pair tests are total. Their failure leaves open a larger positive
answer, a halt, or a call with no finite result. The self-call at
m = 2140 fails at every k. One has to take care with a single test.
At m = 1 the M7 call halts, yet for odd k ≥ 3 the test gives bₖ − 2.
At even k ≥ 2 it gives zero.

The proof uses reflection in the Fibonacci numbers. For 0 < u < bₖ,

    p(u) + p(bₖ − u) + 1 = bₖ₊₁.

When x + m = bₖ with x,m > 1, the two guards for nesting agree.
In the nested case, writing Z(m) = p(m) + 1, the first two reflected
arguments satisfy

    (2x − p(x)) + (2m − Z(m)) = bₖ₋₂.

Induction on a positive M7 derivation gives the formula at every
index. For the converse use induction on k. The calculation at m = 1
excludes this boundary. In a nested call, positivity forces positivity
of the inner tests. Use the induction hypothesis twice at k−2, then
once at k−1. After each of the first two calls the forward formula
identifies the input to the next pair of tests. This constructs a
finite M7 derivation, without assuming that M7 calls always return.

See [the rounding lemmas](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fibonacci/TriFib.lean), [the boundary case](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fibonacci/TriFibEdge.lean),
[the forward formula](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fibonacci/TriFibMirror.lean) and [twin_iff](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fibonacci/TriFibPair.lean).

## Removing a leading Fibonacci digit

For k ≥ 3 and x = y − bₖ with x ≤ bₖ,

    fall(x) = fall(y) − bₖ.

If also x ≠ 2 then the following identities hold for every j ≥ 0.

    f(x)             = f(y) − bₖ
    x − f(x)         = min(x, y − f(y))
    Gʲ(x)            = Gʲ(y) − bₖ₊ⱼ
    read(x, w)       = read(y, w) − bₖ₊ⱼ       for every word w of length j.

Here read applies p on a 1 and G on a 0, from left to right. In
particular, we can delete a leading digit once and follow both scripts
for arbitrarily long. The formula still applies when the smaller
calculation has already reached zero.

For 0 < u < bₖ₊₁ we have p(bₖ + u) = bₖ₊₁ + p(u). Translation by bₖ
preserves the guard for 1 < x ≤ bₖ. In a nested call the corresponding
inner arguments differ by bₖ₋₂. Induction at indices k−2 and k−1
propagates the subtraction through the three calls. The cases k = 3
and k = 4 start the induction. See [the modified map](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fibonacci/TriFibMap.lean)
and [drop, steps_drop and read_drop](../../../../lean/Decidability/M4N2/Gliders/T19M7/Fibonacci/TriFibDrop.lean).

## Checks

    bash check-lean.sh
    python3 check_zeck.py

[The check](../checks/check_zeck.py) compares both scalar recursions on all
10,946 positive inputs through b₂₀ and all indices from 0 to 20.
It also tests the shift equations and binary scripts. A computation
limit fails the check. See [the recorded counts](../checks/check-zeck.log).
