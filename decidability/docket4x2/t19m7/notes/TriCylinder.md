# How often a continuing T19 orbit needs a deep call

[Overview](../README.md) · Run commands from [checks](../checks/).

Use [the trit orbit](TriJoint.md) on the negative endpoint. Say an
orbit step on w has depth j if j is the length of the shortest prefix
u of w with H(u) a data result. If H(w) hits, there is no such j.
For this experiment a continuing step means a D result whose data do
not start with 2. A leading 2 is a permanent trap.

**No seven consecutive continuing steps all have depth at most 18.**
The bound six is attained, for example on 100120001100022. The depths
of the six steps are 5, 4, 15, 5, 13 and 5, followed by hit.
Consequently any infinite orbit outside the trap must make a step
deeper than 18 at least once in every seven steps.

This is an exhaustive finite computation with arbitrary suffixes. The
suffix propagation law is proved in Lean. The enumeration and rule
composition here are separate executable checks.

## Test

For each minimal continuing u with H(u) = D(v), take k = |u|+1−|v|
using trit weights 2,2,3. [TriSuffix.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/TriSuffix.lean) gives

    u x  →  v q^k(x)          for every finite x.

This keeps the entire suffix symbolically. For a second rule
p x → r q^l(x) there are three possibilities.

* If v = p t, act on the known t by q^l. Any leftover carries reach
  the unknown suffix, in addition to the k already pending.
* If p = v t with t nonempty, impose the condition that q^k(x) starts
  with t. For k = 0 this just peels t off x. For positive k, branch
  on the first trit c of x. Compute q^k(c) with its leftover carry
  count. If the output starts with t this branch is ready, with its
  surplus trits and carries. If the output is a proper prefix of t
  continue with the rest of t. Otherwise discard this branch. The
  empty x fails the nonempty condition. Each branch consumes at least
  one trit of t, since q never deletes the last known trit.
* Incomparable prefixes have no composition.

These are disjoint cases on actual input. At composition length j the
weight check is |v|+k = |u|+j.

| Consecutive steps within the depth bound | Rules |
|---:|---:|
| 1 | 296054 |
| 2 | 147600 |
| 3 | 62009 |
| 4 | 10862 |
| 5 | 824 |
| 6 | 100 |
| 7 | 0 |

## Reproduce

    g++ -std=c++20 -O3 trirules.cpp -o trirules
    ./trirules 18 plainrules18.txt plain
    g++ -std=c++20 -O3 prefixH.cpp -o prefixH
    ./prefixH 18 >pH18.txt
    cmp pH18.txt plainrules18.txt
    python3 check_cylinder.py pH18.txt

[trirules.cpp](../checks/trirules.cpp) extends the pending stack one symbol at
a time. [prefixH.cpp](../checks/prefixH.cpp) computes the original recursive H
equations independently on 37,949,293 prefixes. Both implementations
emit byte-identical rule files. [check_cylinder.py](../checks/check_cylinder.py)
rechecks each domain by ordinary recursion and uses
[tricylinder.py](../checks/tricylinder.py) to compose them. The program also
checks uniqueness of the listed domains at each length. See
[cylinder-validate.log](../checks/cylinder-validate.log).
