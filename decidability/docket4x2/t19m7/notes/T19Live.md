# The return language has the full difficulty of T19

[Overview](../README.md) · Run commands from [checks](../checks/).

[Repeated reading and an unbounded counter](T19Counter.md) gives a
nonregular family for both T19 halting and J returns.

Use the [two rules](T19Power.md) for J. Let L consist of the words w on
which J returns a word. Both a certified stop and a computation with no
finite result lie outside L. The following three problems admit effective
reductions to one another.

1. Decide halting of T19, code 3854597411, for any starting state and
   any finite tape.
2. Decide membership in L.
3. Give any computable function b of w such that, whenever J(w) = y
   returns a word, |y| ≤ |w| + 2 + b(w).

[T19Live.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Live.lean) implements the reductions. No part assumes
totality of the scan. The existence of such a computable bound is open.

## Two fixed markers

Start in A. The following are in physical tape order, with the head in
brackets and blanks outside the display.

    111  [1] 11 w
    1110 [1] 11 w

Then w belongs to L iff **at least one** of these runs halts. In particular
a test on just these two families suffices for arbitrary starting tapes.
See `two` and `checks_of_decided`.

A on the bracketed one starts a scan S on 11w. A halting run must
finish that scan and return in either A or D. This follows by induction
on the remaining time until a halt. On 10^k1x, the first scan on x
has fewer steps available. If it returns in A the second scan has even
fewer. The initial lone-one case glides forever. This proves `necessary_at`.
For a scan on 10^k1x a proper return is equivalent to x in L, independent
of k, by `chunk_returns`.

A D return at the three ones halts after two steps. An A return needs
another scan. Of the returning word and that word with one extra leading
one, one has even initial run length. That one always gives D on the
next scan, leaving two ones to halt on. The zero in the second marker
provides the extra one. The initial scan itself sees the same word for
both markers.

## How to use a membership test

Given a Boolean test f for L, `returns?` decides whether a scan on any
word has a proper return. Empty words and words starting with zero return.
An initial one without a second one glides. On 10^k1x consult f(x).

The function `decider` simulates T19, recognizing the known escapes
and gliders as well as a scan whose proper-return test failed. Such a
scan cannot halt by `necessary_at`. Otherwise it eventually reaches the
next cell to the left in A or D. Induction on the remaining left word
handles both, and individual transitions cover all four initial states.
The theorem `decided` proves termination and correctness. Whether a
failed scan ever reaches one of the previously known gliders is immaterial.

## An exact blank count

The evaluator `Space.probe w k` runs on w followed by k explicit zeros.
It reports failure if it needs to inspect past those cells. The recursion
depth used as fuel is |w|+k. Each ordinary rule adds two bits to its
argument in total, counting the nested calls with their pending stack.
An implicit blank adds one more. A successful evaluation on an explicit
prefix is valid with every suffix unchanged.

For every successful J(w) = y there is a unique i = |y| − |w| − 2 such
that for every suffix t

    J(w 0^i t) = y t.

For k < i the probe fails. For k ≥ i its exact answer is y 0^(k−i).
Conversely, any successful probe implies w belongs to L. The proofs
are `calibrated`, `minimum`, `least_gap` and `limit` in
[T19Space.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Space.lean).

A proposed bound b thus needs to work only for successful returns. One
probe at b(w) decides L. Conversely a test for L lets us safely search
upwards from zero for the first successful probe on members, and return
zero immediately on nonmembers. This is implemented by `bound` with
`exact_bound`. Together `decided_of_bound` and `bound_of_decided` give
the two executable conversions for the machine. One can equivalently
ask for a bound in terms of length alone by maximizing over the finite
set of words of each length.

The following 67-bit example needs exactly nine extra blanks and returns
78 bits. See `Space.nine`. This is a lower bound on worst-case demand.

    1011011110111101111000001100011111111000110000110111111000110111101
    111000010100010001000101011000001011100100010001010000101100001000100000001011

## Verification

Run `bash check-lean.sh` here. The conversions, including the unbounded
search with a termination proof, use only propext and Quot.sound. In
particular no classical choice is used to select a Boolean test or bound.
The existence of a decider would still require an explicit implementation
with a proof of its specification.

[Two M7 experiments](T19Relay.md) give the exact blank threshold
for arbitrary T19 returns. Two fixed prefixes at (1,0) suffice.

[TriTen.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/TriTen.lean) raises the checked lower bound to ten blanks
on a 98-bit word. [TriCross.md](TriCross.md) explains the trit version.
