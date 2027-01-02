# Two words can certify an infinite M7 computation

[Overview](../README.md) · Run commands from [checks](../checks/).

Start with a binary program w. A restart is a finite [P call](T19Sister.md)
with output 1v, continuing at v. Its length increases by one.
Suppose the program at one visit is **uv**, and at a later visit
it is **uzv** for some nonempty binary block z. These two observations
alone imply all of the following.

* Starting on u, exactly length(z) restarts give uz.
* For every suffix s and every j≥0, starting on us and doing
  j · length(z) restarts gives u z^j s.
* The original input restarts forever with bounded trit arguments.
  All its gaps from the first observation on are periodic.

In particular, unrelated choices of insertion position that give the
same pair of words all give valid repeating prefixes. The converse
holds too. Every infinitely restarting orbit with bounded arguments
eventually contains a pair of this form. One can insist that both
observations are at odd visits numbered at least three, and take
their indices arbitrarily large.

## Cancelling the unobserved suffix

Put M(w)=2 mask(w), taking the complement least significant bit
first. Let q=length(z), the number of intervening restarts. Then

    B^q(M(uv)) = M(uzv)
    M(uv)      = M(u)  + 2^(1+length(u))   mask(v)
    M(uzv)     = M(uz) + 2^(1+length(u)+q) mask(v).

Since B(x)<2x for x>0, the displayed identities force M(u)>0.
By the [truncation identity](TriGap.md),

    B^q(M(u)) = M(uz).

This value is positive, as M(uz)≥M(u). All intermediate images of
M(u) are therefore positive. They agree in parity with the images
of M(uv), so the shorter word does perform the q restarts. The length
and value determine its result exactly. The suffix law finishes the
proof. For the converse use the finite prefix test. Once the clipped
orbit repeats, use twice its period to retain odd indices. Its current
prefix u works on its own for all future steps, and the same prefix
recurs after the doubled period.

## Regularity of a unary image

For each **fixed** w consider only [one finite return](TriTimerOne.md)
at a time. For all m≥1 calculate

    Y_m = P(1^(2m−1) 001 w).

Keep the answers in the last row of the single-query table, discarding
all answers if w triggers the immediate halt check. Remove three initial
ones from each retained word. Call the resulting language L(w).
It has at most one word of each length. These are precisely the sampled
restart words that survive the test. Then

    L(w) is regular
        iff w halts, sweeps or has bounded recursion on an infinite run.

A live orbit with unbounded gaps would give an infinite language
containing **no infinite regular subset**. Even two of its words
cannot differ by the insertion of a single nonempty block.

For a proof, a finite run contributes only finitely many words.
For a bounded live run each sufficiently late residue class of
indices modulo a fixed period contributes a regular expression
u (z)* v by the prefix lemma. Conversely any regular language
containing a sufficiently long word has a pair related by a single
insertion. This follows by induction on regular expressions. For
concatenation use either sufficiently long factor. For a star use
the empty word and any nonempty word. Apply the pair criterion above.

Thus it suffices to prove regularity separately for each fixed input.
No uniform state bound or algorithm constructing finite automata is
needed. The [gap decider](TriGap.md) can then decide M7 on all tapes.
The hypothesis is open.

## Verification

* [TriInsert](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriInsert.lean) proves insertion, certificate, repeated
  and insert_iff at all lengths.
* [TriLanguage](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriLanguage.lean) uses union, concatenation and star
  and proves the insertion property and the regularity of finite
  unions of u (z)* v.
* [TriRegular](../../../../lean/Decidability/M4N2/Gliders/T19M7/Programs/TriRegular.lean) proves regular_iff, wild_language,
  immune, all_regular and machine. The conditional decider and its
  correctness use only propext and Quot.sound. The reverse implication
  from NoWild to regularity uses classical logic.
* [check_insert.py](../checks/check_insert.py) takes all inputs through length
  15 and the [19-restart input](T19Common.md). It checks every
  insertion in the first 32 restarts and tests the resulting shorter
  words with a fresh suffix. The 46 surviving inputs all have a
  certificate. See [the log](../checks/check-insert.log).

    bash check-lean.sh
    python3 check_insert.py

[Iterating P with no deletion](TriWhole.md) gives two exact reductions.
Reaching a leading zero is equivalent to M7 halting. Eventual failure
is equivalent to B reaching zero. An infinite orbit avoiding both exits
is a sample of a live M7 orbit after at most two steps.
