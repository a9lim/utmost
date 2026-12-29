"""Every exempt run of T20 or T19 from an input of at most n cells, by a tree that shares prefixes.

`python3 dfs.py t20|t19 n`.  The unread rest of the input is a sentinel `S`.  A turn that reads
`S` (as the `k` after the run of 1s) or bumps it (as the entry after `k`) branches: `S` is the
blank end, or a gap `v` followed by a new `S`, within the budget of n cells.  So each leaf is a
class of inputs that share the read prefix, and the tree covers every input word.  Prints the
fates (leaves), the most E visits (turns with R = (), or (0) for T20) in a run, and the longest
run in turns, with an input reaching each.
"""
import sys
from collections import Counter

import t19stk
import t20stk

S = 'S'


def needs(L):
    m = 0
    while m < len(L) and L[m] == 1:
        m += 1
    if m < len(L) and L[m] == S:
        return True
    return m + 1 < len(L) and L[m + 1] == S and L[m] != 0


def main(machine, n):
    if machine == 't20':
        step = t20stk.step
        cyc = lambda L, R: R == [] and L[:2] == [1, 4]
        isE = lambda R: R == [] or R == [0]
        starts = [([1, S], [], ['E1']), ([S], [0], ['E0'])]
    else:
        step = t19stk.turn
        cyc = lambda L, R: R == [] and L[:2] == [1, 3]
        isE = lambda R: R == []
        # 0 1 0 alpha: the first gap is 1 + the leading zeros of alpha
        starts = [([1], [], ['.'])] + [([1, 1 + z, S], [], [z]) for z in range(n)]
    stats = Counter(); best = {}

    def fin(kind, nE, steps, word):
        stats[kind] += 1
        if nE > best.get('E', (-1,))[0]:
            best['E'] = (nE, kind, word)
        if steps > best.get('steps', (-1,))[0]:
            best['steps'] = (steps, kind, word)

    def explore(L, R, budget, nE, steps, word):
        while True:
            if cyc(L, R):
                return fin('cyc', nE, steps, word)
            if needs(L):
                j = L.index(S)
                explore(L[:j], R, 0, nE, steps, word + ['.'])
                for v in range(budget):
                    explore(L[:j] + [v, S], R, budget - v - 1, nE, steps, word + [v])
                return
            r = step(L, R)
            if r[0] != 'T':
                return fin(r[0], nE, steps, word)
            L, R = r[1], r[2]
            steps += 1
            if isE(R):
                nE += 1
            if steps > 10 ** 5:
                return fin('limit', nE, steps, word)

    for L, R, word in starts:
        budget = n
        if machine == 't19' and len(L) == 3:
            budget = n - (L[1] - 1) - 1
        explore(L, R, budget, 1, 0, word)
    print(machine, n, dict(stats), best)


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    main(sys.argv[1], int(sys.argv[2]))
