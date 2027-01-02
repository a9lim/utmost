# Common inputs for T19 and M7

[Overview](../README.md) · Run commands from [checks](../checks/).

Write everything in the bit coordinates of [T19](T19Power.md).
Use J for the two rules with implicit right blanks, and P for
[the same rules on explicit bits only](T19Sister.md). For either
operation K define

    w(a,i,x) = 1^(2a+1) 00001 0^(2i+1) 10110 x
    plain    = K^n(w(a,i,x))
    extra    = K^n(1 K(w(a,i,x))).

The integers a,i,n are nonnegative and x is any finite word. Only
**(0,0), (1,0), (1,1)** need the extra test. The tests have different
meanings on the two machines.

* **T19.** With K = J, require a finite evaluation, including a
  certified stop. For plain one can skip n = 0. This is equivalent
  to scan totality by [Transfer.seeds_iff](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/T19Level.lean).
* **M7.** With K = P, evaluating the expression always finishes.
  Ignore failures. On every word it produces, including n = 0 in
  plain, run the restart loop. If P fails, returns a word beginning
  in 0, or the current input matches the known drift, finish. Otherwise
  strip the leading 1 from the result and continue. Require that this
  procedure finishes. This is equivalent to termination outside
  the known drift by [Common.tests_iff](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/T19Common.lean).

Each condition suffices to decide the corresponding machine. Neither
condition is proved here. Having identical test inputs gives no
implication between the two termination claims. The free suffix is
important. Even a single test can make an arbitrary nested call.

## The M7 calculation

Use the notation of [§§24–27](../../../targets/4x2-gliders2.md)
for this paragraph. Write L for the inner operation of M7, R for its
frontier return and Z for prepending 00. In these coordinates the common
input is

    frame(w)       = 0 complement(w)
    frame(w(a,i,x)) = single(a,i,complement(x))
    frame(P(v))     = L(frame(v)).

The optional 1 here prepends 0 in M7. The previous reduction needs
single and triple. [M7Single.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/M7Single.lean) removes triple by
tracing its powers. The first return from triple(a,i,j,m,t) has form

    L^(a+1)(Z core)
    core = 0^(2i) E(1) D(j) D(0) 1^(2m) 0 t.

For m = 0 and t = 1x, Z core is already single(i,j,x). In the
remaining cases i = 1 and j ≠ 3. Use L(Z u) = Z R²(u) whenever
the pair of returns exists. The restrictions of §27 guarantee the
pair and give the following possibilities. Here C(i,j,x) denotes
triple(0,i,j,0,1x).

| j | Residual after the pair |
|---|---|
| 0 | single(2,0,x) or inconsistent with the required returns |
| 1 | reaches the drift |
| 2 | C(1,1,x) |
| 4 | reaches C(1,0,x) with one more L, or has at most one more return |
| ≥ 5 | C(0,0,x) |

The two identities R(C(i,j,x)) = L(single(i,j,x)) and
L(C(i,j,x)) = 0 L(single(i,j,x)) now account for the ordinary and
extra tests. The proof uses the identities when the needed returns
exist, never assuming any unproved termination.

## Transporting the invariant back to T19

The former T19 test allowed an arbitrary odd run at the end of the
fixed prefix. The level 3 invariant from M7 rules out lengths ≥ 3.
Apply it to frame(v 0^k) for **all sufficiently large** k. If J(v)
returns y and reads b fresh blanks, then for every k

    P(v 0^(b+k)) = y 0^k.

This follows from [Space.one](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Space.lean). It transfers the
level invariant across successful J calls. Prepending ones and
shortening the first run to any positive length also preserve it.
The initial block answers have the invariant after two padding zeros.
At the critical position level 3 forbids 000 in the complemented
word, hence forbids 111 here. When the input ends just before the
final 0 of the common prefix there is a direct certified stop.

[T19Ready.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/T19Ready.lean) sharpens the block calculation in
difference coordinates at the one place that requests an extra bit.
There the next two indices belong to the three listed pairs, or the
following bit is 0 and the extra computation is explicit.
[T19Level.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Shared/T19Level.lean) combines the two invariants.

## Checking and following an orbit

    bash check-lean.sh
    python3 check_common.py

The second command compares H, J and the two forms of P on 12,065
tests. It checks the restart predictions on all 2,242 distinct M7
outputs of the explicit tests against the original transition table.
It then prints a 72-bit example from its first frontier, in T19 bits.

    100111011101010100100000001000100000000101010101111011001000000000100100

M7 on 1[1] followed by the complement of this word makes **19**
restarts and halts after 17,332 transitions. Numbering the initial
visit 0, it has common inputs at visits 3, 9, 12 and 16 with indices
(0,1), (1,0), (1,1) and (1,0), respectively. Starting from the first
such input on a fresh tape takes 17,045 transitions. The two visits
to (1,0) have different suffixes and the run halts. Repeating the
indices alone does not establish a loop.

[Two M7 experiments](T19Relay.md) give the exact blank threshold
for arbitrary T19 returns. Two fixed prefixes at (1,0) suffice.
