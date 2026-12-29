"""Re-screen legit neighbours on spaced Grill Tag instances.

Grill Tag universality here only needs spaced words (every 1 followed by a
0; lean/Utmost/GrillTagSpaced.lean). A neighbour that differs from Grill
Tag only on queues no spaced run reaches, with its halt near the empty
queue, would be missed by the hit test of nbhd.py. So every legit group of
the given files is run on spaced instances (both polarities: every cell a
followed by a cell b), and compared with the Grill Tag parent's own rule
table on every record.

    python3 spaced.py FOLD out/FOLD-1.json out/FOLD--two.json ...
"""
import json
import random
import sys

import infer as IF
import layouts as LY
import refs as RF
import tm
from nbhd import LAYOUT, SYMS


def spaced_word(rng, n, a, b, first_upper):
    w = []
    while len(w) < n:
        w += [a, b] if rng.random() < 0.5 else [b]
    if first_upper:
        w[0] += 2
    return w


def main():
    parent = sys.argv[1]
    L, P = LAYOUT[parent]
    syms = SYMS[L.name]
    cells = (1, 2) if L.name == '(7, 3)' else (3, 4)
    rng = random.Random(5)
    progs = [c for c, _ in LY.instances(L, 7, 200)]
    out = []
    for a, b in (cells, cells[::-1]):
        insts = [(c, spaced_word(rng, rng.randint(1, 10), a, b, L.name == '(3, 7)')) for c in progs]
        pm = tm.Machine(*tm.parse(P[parent]))
        pr, pe = [], []
        for c, w in insts:
            r, e = LY.run(pm, L, c, w)
            pr += r
            pe.append(e)
        ref = RF.from_rules(IF.infer(pr, pe, syms), syms)
        print(f'polarity {a} {b}: parent ends', {k: sum(1 for x in pe if x[0] == k) for k in set(x[0] for x in pe)})
        for path in sys.argv[2:]:
            leg = [g for g in json.load(open(path)) if g['legit']]
            found = 0
            for g in leg:
                M = tm.Machine(*tm.parse(g['example']))
                bad = long_halts = halts = 0
                for c, w in insts:
                    recs, end = LY.run(M, L, c, w)
                    bad += sum(1 for cmd, q, q2 in recs if ref(cmd, q) not in (None, q2))
                    if end[0] == 'halt':
                        halts += 1
                        long_halts += len(end[4]) > 2
                    elif end[0] == 'broken' or (end[0] == 'runaway' and len(end[3]) > 1):
                        bad += 1
                if bad == 0 and long_halts == 0:
                    found += 1
                    out.append((path, a, b, g['example'], g['edits'][:2], halts))
            print(f'   {path}: {len(leg)} legit, {found} agree on spaced runs and halt only near empty')
    for x in out:
        print('SURVIVES', *x)


if __name__ == '__main__':
    main()
