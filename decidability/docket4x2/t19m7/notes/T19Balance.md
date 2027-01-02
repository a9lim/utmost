# Testing a counter during execution

[Overview](../README.md) · Run commands from [checks](../checks/).

T19 can check any proposed sequence of changes and tests of an unbounded
nonnegative counter. The head begins in A and the counter starts at zero.

| Instruction | Condition and effect | Tape cells |
|---|---|---:|
| + | Increment | 90 |
| − | Require a positive value, then decrement | 132 |
| Z | Require zero | 118 |
| P | Require a positive value | 222 |

A failed condition poisons the computation permanently. **T19 halts
exactly when no instruction has failed and the final balance is zero.**
The whole instruction sequence is supplied on the finite tape.
For example ++P−−Z+− halts. In ++Z−− the internal test fails even
though the increments and decrements balance. Using only + and − gives
the language of balanced parentheses, with one kind of parenthesis.

[T19Balance.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Balance.lean) proves this for all programs in
`machine`. Another encoding in `single` puts the entire computation
inside one call of [J](T19Power.md). **This call always returns a word.**
Its fifth bit is 0 for acceptance and 1 for rejection (`fifth`).
The returned prefix is a valid input state for the [six-state
interpreter](T19Control.md).

    python3 check_balance.py '++P--Z+-' --tape
    python3 check_balance.py '++Z--'
    python3 check_balance.py
    bash check-lean.sh

The first pair runs the actual transition table. The first example
halts in 123,417 steps. The second escapes left after 46,235 steps.
The third command checks 341 programs through length four and 20
longer examples including suffix variations. The fourth checks the
Lean proofs, which use only propext and Quot.sound.

[Table lookup](T19Lookup.md) implements a binary table of arbitrary
size with a unary query.

[A queue of executable instructions](T19FIFO.md) gives a mode switch
and explains why this family still has a one-counter decision procedure.

## Encoding

Use the ordinary-bit scripts of [the counter](T19Counter.md), in execution
order with T for a J call and 0 for prepending a one. The constants are

    S     111100001000100010
    F     1111100001010100101000100
    seed  1001000101000101000100

    U     T00TT00T00T000T00TT000TT00T00T00T0TT0T0TT0T00T00T0T0TTT00TT0T0
    D     TT00T0TT000TTT0TT0T00T00T0T0TTT00TT0T0
    Q     T00T00T0TT0T00T00T00T0TT0T0TT0T00T00T0T0TTT00TT0T0
    Z     0TT0T0TT0T00T00T0T0TTT00TT0T0 followed by Q
    E     TTT00T0TT0T0T0

Here U and D are local script names. Let p be the concatenated script,
replacing + by U, − by DQ, P by DQU and Z by its definition above.
Map T to 10 and 0 to 0 to obtain σ. Start in A on the last bit before
the two ones in this physical tape, for any suffix x.

    111 reverse(σ(p E)) 11 F x

For a single J call let E′ be E without its final T0. Write wire for
reversal followed by T ↦ 11 and 0 ↦ 0. Call J on

    1 wire(0 p E′) 01 seed x.

The two-rule compiler supplies the first and last T0, and T0(seed x)
is F x. The initial counter configuration and continued use of the
counter are identical in both layouts.

## How a zero signal reaches the surface

Define G(i,j) as the concatenation

    1^(2i+1) 000010 1^(2j+1) 001000100010.

Let R = G(1,4) G(2,0) G(0,0), a 74-bit row. The three records together
preserve a distinction that one record alone can lose. In execution
order the following identities hold for arbitrary suffixes x. A star
stands for extra bits inserted before x, which can differ between rows.

    Q(S x) = S R x                 Q(F x) = F * x
    J(R x) = Q(J(x))               D(S x) = Q(J(x))
    D(U(S x)) = S R R x            D(U(F x)) = F * x.

The two equalities involving J(x) here describe successful word
evaluations. The Lean proof uses only the needed implications. In
particular D(S R x) = Q(D(S x)) whenever the calls on the right succeed.
This lets a pass cross arbitrary amounts of padding. The flag F can
therefore reappear even after a very long run of increments.

The representation in `Rep` uses F for zero, and S for positive values
and failures. A positive layer carries a proof that a D pass exposes the
previous value. Padding an S word with another R after S preserves this
property. Q therefore preserves every represented value.

There are two distinct permanent failure prefixes beginning in S. D maps
each into a word starting with the same prefix. DQ on zero creates the
first, and Z on S creates the second. Z on F keeps F. An increment
after failure can add a layer, but removing it can only restore failure.
These assertions are certificates in the prefix evaluator, independent of
the suffix. They prove the step invariant for every subsequent instruction.

Finally E maps F to state 4 and S to state 0 of the finite control device.
The three ones at the far left accept state 4 and reject state 0.
The [record search](../checks/carry.py) found the row by keeping track of
prefixes that could recur during a pass. [zeroprobe.py](../checks/zeroprobe.py)
found the internal zero test. Neither search is part of the proof.
