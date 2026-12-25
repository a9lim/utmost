"""A potential for the rounds of `1LB1LA---_2LA0RB1RB`, by an exact linear
programme.

    python3 walkpot.py [k] [check-length]

The k-walk lookahead of a cell is the tuple of phases (A, B, or D for a walk
that has turned or halted further right) in which the next k walks reach it;
it is the state of an automaton that reads the word from the right, started
at (A, A, B, A, A, B, ...), the phases in which the walks enter a word whose
right is blank. The potential of a word is the sum over its cells, from the
leftmost nonzero one, of a weight of (lookahead, value).

One round is walk 1, so the potential after it is the same sum with the
lookahead (walks 2..k+1) over the new values: both sums run over one path of
the (k+1)-walk automaton. The programme asks for weights and a function h on
the states of that automaton with  old - new + h(next) - h(state) >= 0  on
every edge, h <= old - new at the leftmost nonzero cell of a word whose walk
turned, and h(start) >= 1 + the weight of the appended cell. That is exact:
it holds on every word, with no sampling. k = 2 has no solution, k = 3 has.
"""
import itertools
import sys

import numpy as np
from scipy.optimize import linprog

from rounds import round1

A, B, D = 0, 1, 2


def step(state, x):
    """The lookahead left of a cell of value x, from the one right of it."""
    out = []
    for ph in state:
        if ph == D:
            out.append(D)
        elif ph == A:
            if x == 2:
                out.append(D)
            elif x == 1:
                x = 0
                out.append(A)
            else:
                out.append(B)
        elif x == 0:
            x = 1
            out.append(A)
        else:
            x -= 1
            out.append(D)
    return tuple(out)


def act(ph, x):
    """The value of a cell after one walk in phase ph."""
    if ph == D:
        return x
    if ph == A:
        return 0 if x == 1 else x
    return 1 if x == 0 else x - 1


def start(k):
    return tuple((A, A, B)[i % 3] for i in range(k))


def solve(k):
    init = start(k + 1)
    seen, todo = {init}, [init]
    while todo:
        s = todo.pop()
        for x in range(3):
            if s[0] == A and x == 2:
                continue  # walk 1 halts: no round
            t = step(s, x)
            if t not in seen:
                seen.add(t)
                todo.append(t)
    states = sorted(seen)
    short = sorted({s[:k] for s in states} | {s[1:] for s in states})
    wi = {(t, x): i for i, (t, x) in enumerate((t, x) for t in short for x in range(3))}
    hi = {s: len(wi) + i for i, s in enumerate(states)}
    rows = []

    def edge(s, x, last):
        r = np.zeros(len(wi) + len(states))
        r[hi[s]] += 1
        if not last:
            r[hi[step(s, x)]] -= 1
        r[wi[(s[:k], x)]] -= 1
        r[wi[(s[1:], act(s[0], x))]] += 1
        rows.append(r)

    for s in states:
        for x in range(3):
            if s[0] == A and x == 2:
                continue
            edge(s, x, False)
            if x and step(s, x)[0] == D:
                edge(s, x, True)
    goal = np.zeros(len(wi) + len(states))
    goal[hi[init]], goal[wi[(init[:k], 1)]] = -1, 1
    cost = np.concatenate([np.ones(len(wi)), np.zeros(len(states))])
    res = linprog(cost, A_ub=np.array(rows + [goal]), b_ub=np.array([0.0] * len(rows) + [-1.0]),
                  bounds=[(0, None)] * len(wi) + [(None, None)] * len(states), method="highs")
    if res.status != 0:
        return None
    return {key: round(res.x[i], 6) for key, i in wi.items()}, len(states)


def potential(weights, k, w):
    w = list(w)
    while w and w[0] == 0:
        w.pop(0)
    state, total = start(k), 0
    for x in reversed(w):
        total += weights[(state, x)]
        state = step(state, x)
    return total


if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    top = int(sys.argv[2]) if len(sys.argv) > 2 else 9
    got = solve(k)
    if got is None:
        sys.exit(f"k = {k}: no potential")
    weights, states = got
    print(f"k = {k}: a potential over {states} states of the {k + 1}-walk automaton; weights up to "
          f"{max(weights.values()):g}")
    for (t, x), v in sorted(weights.items()):
        if v:
            print("  " + "".join("ABD"[p] for p in t), x, f"{v:g}")
    rounds = worst = 0
    least = None
    for n in range(1, top + 1):
        for w in itertools.product(range(3), repeat=n):
            nxt = round1(w)
            if isinstance(nxt, str):
                continue
            rounds += 1
            drop = potential(weights, k, w) - potential(weights, k, nxt)
            least = drop if least is None else min(least, drop)
    print(f"checked on {rounds} rounds of words up to length {top}: least drop {least:g}")
