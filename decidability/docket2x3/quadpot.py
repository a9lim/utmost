"""The potential of `walkpot.py` in the form the Lean proof of
`1LB1LA---_2LA0RB1RB` uses (`lean/Decidability/M2N3/Quadratic1.lean`).

    python3 quadpot.py [check-length]

Differences from `walkpot.py`, all to make the Lean statement local:

- the sum runs over every cell of the left half-tape as it is written out,
  not from the leftmost nonzero cell, so a path of the automaton may end at
  any state in which walk 1 has turned;
- the function `h` of the programme is in the naturals;
- the constraints are asked of every state of the 4-walk automaton that a
  word can produce, and the set of those states is printed, since the Lean
  proof carries it as an invariant (over all 81 states the programme has no
  solution);
- a walk that halts (phase A on a 2) counts as one that has turned and left
  the cell alone, for walk 1 too, so the Lean statement needs no hypothesis
  that walk 1 does not halt.

With `w` the weights (of the phases of walks 1 to 3 at a cell, and its
value), `x'` the value of a cell after walk 1 and `s'` the state left of the
cell, the programme asks for

    w(s[0:3], x) + h(s') >= w(s[1:4], x') + h(s)       on every edge,
    h(start) >= h(s) + 1 + w(AAB, 1)                   when walk 1 has turned in s,

and minimises the weights. Summed along a word whose first walk turns, that
is: the potential falls by at least 1 in a round. The output is the Lean
tables; the solution is checked here on every word up to the given length.
"""
import itertools
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

from rounds import round1
from walkpot import A, B, D, act, start, step

K = 3


def states():
    init = start(K + 1)
    seen, todo = {init}, [init]
    while todo:
        s = todo.pop()
        for x in range(3):
            t = step(s, x)
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return init, sorted(seen)


def solve():
    init, sts = states()
    short = sorted({s[:K] for s in sts} | {s[1:] for s in sts})
    wi = {(t, x): i for i, (t, x) in enumerate((t, x) for t in short for x in range(3))}
    hi = {s: len(wi) + i for i, s in enumerate(sts)}
    nvar = len(wi) + len(sts)
    rows, lows = [], []
    for s in sts:
        for x in range(3):
            r = np.zeros(nvar)
            r[wi[(s[:K], x)]] += 1
            r[hi[step(s, x)]] += 1
            r[wi[(s[1:], act(s[0], x))]] -= 1
            r[hi[s]] -= 1
            rows.append(r)
            lows.append(0)
        if s[0] == D:
            r = np.zeros(nvar)
            r[hi[init]] += 1
            r[hi[s]] -= 1
            r[wi[(init[:K], 1)]] -= 1
            rows.append(r)
            lows.append(1)
    cost = np.concatenate([np.ones(len(wi)), 0.01 * np.ones(len(sts))])
    res = milp(cost, constraints=LinearConstraint(np.array(rows), np.array(lows), np.inf),
               integrality=np.ones(nvar), bounds=Bounds(0, np.inf))
    if res.status != 0:
        return None
    val = [int(round(v)) for v in res.x]
    return ({key: val[i] for key, i in wi.items()}, {s: val[i] for s, i in hi.items()}, sts)


def potential(weights, w):
    state, total = start(K), 0
    for x in reversed(w):
        total += weights.get((state, x), 0)
        state = step(state, x)
    return total


def code(s):
    """A state as a number, walk 1 the most significant digit."""
    n = 0
    for p in s:
        n = 3 * n + p
    return n


if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    got = solve()
    if got is None:
        sys.exit("no potential")
    weights, h, sts = got
    print(f"{len(sts)} states, weights up to {max(weights.values())}, h up to {max(h.values())}")
    wt = [0] * 81
    for (t, x), v in weights.items():
        wt[code(t) * 3 + x] = v
    hh = [0] * 81
    good = [0] * 81
    for s in sts:
        hh[code(s)] = h[s]
        good[code(s)] = 1
    # Indices: a state is its phases as base-3 digits (A, B, D = 0, 1, 2),
    # walk 1 first; a weight is at 3 * (the three phases) + the value.
    for name, table in (("wtT", wt), ("hhT", hh), ("goodT", good)):
        rows = [", ".join(map(str, table[i:i + 27])) for i in range(0, 81, 27)]
        print(f"def {name} : List Nat := [\n  " + ",\n  ".join(rows) + "]")
    rounds, least = 0, None
    for n in range(1, top + 1):
        for w in itertools.product(range(3), repeat=n):
            nxt = round1(w)
            if isinstance(nxt, str):
                continue
            rounds += 1
            drop = potential(weights, w) - potential(weights, nxt)
            least = drop if least is None else min(least, drop)
    print(f"checked on {rounds} rounds of words up to length {top}: least drop {least}")
