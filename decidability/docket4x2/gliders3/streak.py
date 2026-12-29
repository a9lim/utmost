"""Excursions inside a wake, over every read prefix (`4x2-gliders2.md` sections 9 and 10).

`python3 streak.py t20|t19 W`.  An *excursion* runs from one E visit (a turn with R = (), or
(0) for T20) to the next.  For every gap word P of at most W cells and each kind of start, put a
sentinel entry S after P and keep the starts whose first excursion returns to an E visit
without reading S (S as the `k` of a turn) and does read P's last entry (with that entry
dropped, S is read): so P is exactly its read prefix.  From the excursion's result, count the
further excursions that return without reading S (the *streak*), and how the next one ends:
S (it reads new input), cyc, glider, halt or left.  Prints counts of (streak, ending) and an
example of each.
"""
import sys
from collections import Counter, defaultdict

import t19stk
import t20stk

S0 = 10 ** 6


def comps(n):
    """the gap words of exactly n cells."""
    if n == 0:
        yield ()
        return
    for v in range(n):
        for rest in comps(n - v - 1):
            yield (v,) + rest


def excursion(machine, L, R):
    step = t20stk.step if machine == 't20' else t19stk.turn
    wall = 4 if machine == 't20' else 3
    isE = (lambda R: R == [] or R == [0]) if machine == 't20' else (lambda R: R == [])
    first = True
    while True:
        if not first and isE(R):
            return 'E', L, R
        first = False
        if R == [] and L[:2] == [1, wall]:
            return 'cyc', L, R
        m = 0
        while m < len(L) and L[m] == 1:
            m += 1
        if m < len(L) and L[m] >= S0:
            return 'S', L, R
        r = step(L, R)
        if r[0] != 'T':
            return r[0], L, R
        L, R = r[1], r[2]


def main(machine, W):
    dist = Counter(); ex = {}
    starts = [[]] if machine == 't19' else [[], [0]]
    for n in range(1, W + 1):
        for P in comps(n):
            for R0 in starts:
                L = ([1] + list(P) if R0 == [] else list(P)) + [S0]
                kind, L1, R1 = excursion(machine, list(L), list(R0))
                if kind != 'E':
                    continue
                if len(L) >= 3 and excursion(machine, L[:-2] + [S0], list(R0))[0] != 'S':
                    continue
                streak = 0; Lc, Rc = L1, R1
                while True:
                    kind, L2, R2 = excursion(machine, list(Lc), list(Rc))
                    if kind != 'E' or streak > 20:
                        break
                    streak += 1; Lc, Rc = L2, R2
                dist[(streak, kind)] += 1
                ex.setdefault((streak, kind), (L[:-1], R0))
    print(machine, W, sorted(dist.items()))
    for k in sorted(ex):
        print('  ', k, ex[k])


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]))
