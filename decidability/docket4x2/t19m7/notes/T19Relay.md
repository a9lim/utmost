# Two M7 experiments that measure a T19 return

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the [shared family](T19Common.md) at the single pair (1,0).
Take these two headers, differing by one inserted zero.

    h₀ = 111000010101101001
    h₁ = 1110000101011010001

For a finite word x and a nonnegative integer k, start **M7** in A
on each of the tapes below. Brackets mark the head.

    1[1] complement(h₀ x) 1^k
    1[1] complement(h₁ x) 1^k

The following three conditions are equivalent.

* At least one of the two machines halts.
* J(x) returns an ordinary word, using at most k fresh blanks.
* Both J(x) and J(x 0^k 1) return ordinary words.

Moreover, in the positive case **one of the tapes halts after a single
restart**. Thus even when no global M7 decision procedure is available,
the experiment has a finite test. Check both first returns for the
marker below. The first k for which the experiment succeeds is exactly
the number of extra blanks needed by J on x.

On **T19** itself use the two tapes in A

    11100[1]11 h₀ x
    11100[1]11 h₁ x.

At least one halts if and only if J(x) returns an ordinary word. The
same equivalence holds for the two J inputs h₀ x and h₁ x. This shows
how much power remains in an arbitrary suffix of the common family.

By [Live.decided](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Live.lean), deciding whether **some k** gives a
positive M7 experiment suffices to decide T19 on arbitrary finite
starts. Conversely a T19 decider solves that existence problem. Each
individual k already admits a decision procedure. The unbounded
existence question remains open.

## Why these headers work

Here instructions execute left to right. A plus prepends a one and
J invokes the two rules. Ignoring spaces, the first header runs

    J J ++ J ++++ JJ + J +

on x. The second runs the same script with another plus inserted
between the first two J calls. The prefix calculation is reversible
for ordinary answers. If it returns, its very first instruction must
have returned on x. Each J contributes at least two cells and each
plus contributes one. Thus any budget that allows a return from a
wrapped word is large enough for x.

Conversely every ordinary answer from J starts with a run of ones
followed by a zero. The run can be empty. Choose h₀ for even length
and h₁ for odd length, so the second J sees an even run. Its answer
begins with 00. The rest of the script rewrites those two zeros to

    111111100001000101

and preserves everything after them. No further fresh blanks are
needed. The marker has seven leading ones. M7 removes one at the
restart and sees an even run, so the next call halts it. The indicated
left side of the T19 tape also halts on this marker.

See [T19Relay.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/T19Relay.lean) for submit, send, t19, m7,
both, rays and decided_of_rays. The proofs use propext and Quot.sound.

## Reproducing the example

    bash check-lean.sh
    python3 check_relay.py

The script checks every x through length 11, then runs the 67-bit
example of [Space.nine](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Space.lean). The original M7 transition
table gives two right sweeps at each k from 0 to 8. At k = 9 it
halts after 10,890 and 9,618 steps. Appending further ones leaves
both halting times unchanged.

[Two optimal prefix tests](TriSeedHalt.md) give the converse and a
shorter encoding, including an exact bound on the necessary padding.
