# Why additive finite-state scores cannot classify T19

[Overview](../README.md) · Run commands from [checks](../checks/).

The [counter](T19Counter.md) gives a stronger obstruction than
nonregularity. Consider this model for deciding membership of a bit word.

* Choose a finite summary η of words. The summaries of u and v determine
  the summary of uv.
* Each position contributes a value depending only on the letter at that
  position and the two summaries of the prefix before and suffix after it.
  Combine the contributions by commutative addition.
* Use any final predicate of the total and the summary of the entire word.

No such test recognizes ordinary returns of J. No such test decides T19
halting even with state A, head reading one, the fixed word 11 S 1 on the
right and only the bits strictly to the left varying, in physical order.
Here S = 111100001000100010. These are `no_bit_return` and `no_bit_halt`
in [T19Watch.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Watch.lean).

This includes any fixed finite collection of deterministic automata
with additive transition weights, in either reading direction and with
final weights. Use as η the tuple of state transformations of all the
automata. For each transition one of the two context summaries determines
the state just before that transition. The final state is determined by
η of the entire word. One can even record the entire transition histogram
and apply an arbitrary function to the counts.

This obstruction concerns direct classification. A score used as a
decreasing rank on the individual steps of a simulation can still work.
The theorem also allows a running counter with tests to escape the
obstruction, since its updates can depend on its current value.

## Proof by exchanging two blocks

The encoding on both tapes of interest is a reversed list of fixed
instruction blocks with fixed end pieces. To fix the physical head on
one for all source programs, first execute the balanced pair +−.
The observer model is closed under these encodings. The proof uses
`surround`, `reverseCode` and `encoded`.

Assume an observer recognizes programs whose every prefix has at least
as many pluses as minuses. Choose b ≥ 0 and d > 0 such that the summaries
of b and b+d pluses coincide. By composition b+2d pluses have the same
summary. Put n = b+d and form

    C = +^n     −^n
    A = +^(n+d) −^n
    B = +^b     −^n.

All three have the same summary. Choose i ≥ 0 and j ≥ 0 such that
C^i and C^(i+j+1) have the same summary. Let

    W = C^i
    U = A C^j
    V = B C^j.

Then WU, WV, UW, VW all have the same summary as W. Thus the contexts
seen on either side of U and V are identical in the two programs

    W U V W      safe
    W V U W      underflow.

The two copies of W also have identical contexts between the programs.
All contributions are the same up to order and the full summaries agree.
Yet the first program saves d increments before spending them, and
the second spends them too early. Theorems `exchange`, `contrary` and
`impossible` formalize the contradiction.

Run `bash check-lean.sh` to check the proofs.
