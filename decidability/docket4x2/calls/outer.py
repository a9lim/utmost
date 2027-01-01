#!/usr/bin/env python3
"""Look for a window-automaton cost that falls on every restart of a hole's
digit iteration. Trees are the hand-derived digit scans of the fork's reductions
(#21 `Read` in Heavy/H21/Digits.lean, #38 `Read` in Narrow/N38/Digits.lean); the
restart phase must drop by at least one, other phases are free (negative allowed)."""
import sys
from infer import window, reachable, walk, solve

def ret(q, pre): return ('ret', q, pre, 0, True)
def call(pre, nxt): return ('call', pre, [0], 0, True, nxt)
stop = ('stop', 0)

# #21: digits X=0, Y=1; phases B=0 (restart), D=1
h21 = (2, 2, [0], ('read', {
        0: ('read', {0: call([], {0: ret(0, [1]), 1: ret(1, [1])}),
                     1: ret(1, [1, 0])}, stop),
        1: call([], {1: ret(0, [0, 0, 0]),
                     0: call([], {0: ret(1, []), 1: ret(0, [1])})})}, stop))

# #38: digits a=0, b=1, c=2; phases go=0 (restart), high=1, low=2
K = {0: ret(2, []), 1: ret(0, [2]), 2: ret(0, [0, 0])}
h38 = (3, 3, [0], ('read', {
        0: ('read', {0: call([], {0: ret(1, []), 1: ret(0, [0, 0, 1]), 2: call([], K)}),
                     1: ret(0, [0, 0, 1, 0]),
                     2: ret(0, [0, 0, 1, 1])}, stop),
        1: call([0], K),
        2: call([1], K)}, stop))

def product(n, auto, m, letter, mode):
    """auto times a counter of `letter`: mod m (mode 'mod') or capped at m - 1 ('cap')."""
    a, z0, delta = auto
    step = (lambda j: (j + 1) % m) if mode == 'mod' else (lambda j: min(j + 1, m - 1))
    d2 = [[(delta[i][c // m]) * m + (step(c % m) if i == letter else c % m)
           for c in range(a * m)] for i in range(n)]
    return a * m, z0 * m, d2

def attempt(spec, k, auto=None):
    n, p, restart, G = spec
    a, z0, delta = auto or window(n, k)
    allowed, _ = reachable(G, a, z0, delta, n)
    cons, _, _ = walk(G, a, z0, delta, n, allowed, strict=False)
    lower = {('d', q, ci, cy): 1 for (q, ci, cy) in allowed if q in restart}
    free = {('d', q, ci, cy) for (q, ci, cy) in allowed if q not in restart}
    return a, len(allowed), solve(cons, a, n, allowed, lower, free)

if __name__ == '__main__' and sys.argv[2] == 'counters':
    spec = {'21': h21, '38': h38}[sys.argv[1]]
    n = spec[0]
    for k in range(4):
        for letter in range(n):
            for m, mode in [(2, 'mod'), (3, 'mod'), (4, 'mod'), (2, 'cap'), (3, 'cap')]:
                auto = product(n, window(n, k), m, letter, mode)
                a, t, sol = attempt(spec, k, auto)
                if sol is not None:
                    print(f'#{sys.argv[1]} window {k} x {mode} {m} of {letter}: RANKED', flush=True)
                    sys.exit()
        print(f'#{sys.argv[1]} window {k} x counters: no', flush=True)
    sys.exit()

if __name__ == '__main__':
    spec = {'21': h21, '38': h38}[sys.argv[1]]
    for k in range(int(sys.argv[2])):
        a, t, sol = attempt(spec, k)
        print(f'#{sys.argv[1]} window {k}: {a} states, {t} triples,',
              'RANKED' if sol is not None else 'no', flush=True)
        if sol is not None: break
