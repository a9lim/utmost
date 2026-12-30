#!/usr/bin/env python3
"""probe.py: how far does an excursion beyond the wall go past its word?

    probe.py MACHINE SIDE [-n N] [-all]

SIDE as for steppot2/region.py (L reflects first, so the region is right of the wall at cell 0).
For every word up to N cells (default 12) ending in a non-blank (in the kinv 3-factor language
unless -all) and every entry state, runs the excursion from cell 1 (region.excursion) and prints,
per entry state: outcomes, the largest overshoot (furthest cell minus |w|), the most fresh-cell
entries (steps onto a cell beyond everything visited so far and beyond |w|), the longest run, and
the largest growth of the word (|w'| - |w|).
"""
import sys, os, itertools
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region


def exc(T, q, w, N, K, closed):
    tape = {i + 1: c for i, c in enumerate(w)}
    pos, mx = 1, max(len(w), 1)
    fresh = 0
    for t in range(N):
        if closed and region.in_closed(closed, q, tape, pos):
            return 'closed', q, None, t, mx - len(w), fresh
        tr = T[q, tape.get(pos, 0)]
        if tr is None:
            return 'halt', q, None, t + 1, mx - len(w), fresh
        wr, d, q = tr
        tape[pos] = wr
        pos += d
        if pos > mx:
            mx = pos; fresh += 1
        if pos == 0:
            hi = max(list(tape) + [0])
            return 'exit', q, region.trim([tape.get(i, 0) for i in range(1, hi + 1)]), t + 1, mx - len(w), fresh
        if pos > K:
            return 'far', q, None, t + 1, mx - len(w), fresh
    return 'long', q, None, N, mx - len(w), fresh


def main():
    a = sys.argv[1:]; m = a.pop(0); side = a.pop(0)
    n, allw, K = 12, False, 3
    while a:
        x = a.pop(0)
        if x == '-n': n = int(a.pop(0))
        elif x == '-all': allw = True
        elif x == '-k': K = int(a.pop(0))
    if side == 'L':
        m = ret.reflect_machine(m)
    T = region.parse(m); closed = ret.closed_for(m)
    qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
    inlang = lambda s: True
    if not allw:
        words = {()}; todo = [()]
        while todo:
            w = todo.pop()
            for q in qin:
                r = region.excursion(T, q, w, 20000, 14 + 40, closed)
                if r[0] == 'exit' and len(r[2]) <= 14 and r[2] not in words:
                    words.add(r[2]); todo.append(r[2])
        pad = lambda s: '^' * (K - 1) + s + '$'
        facs = set()
        for w in words:
            s = pad(''.join(map(str, w)))
            for i in range(len(s) - K + 1):
                facs.add(s[i:i + K])
        def inlang(s):
            p = pad(s)
            return all(p[i:i + K] in facs for i in range(len(p) - K + 1))
    st = defaultdict(lambda: [Counter(), -99, 0, 0, -99, None])
    for L in range(n + 1):
        for bits in itertools.product('01', repeat=L):
            s = ''.join(bits)
            if (s and s[-1] == '0') or not inlang(s):
                continue
            w = tuple(int(c) for c in s)
            for q in qin:
                kind, q2, w2, t, ov, fr = exc(T, q, w, 200000, L + 80, closed)
                e = st[q]
                e[0][kind] += 1
                if ov > e[1]: e[1] = ov; e[5] = s
                e[2] = max(e[2], fr); e[3] = max(e[3], t)
                if w2 is not None: e[4] = max(e[4], len(w2) - L)
    print(m, 'Qin', ''.join('ABCD'[q] for q in qin))
    for q in qin:
        e = st[q]
        print('  %s: %s overshoot<=%d (at %s) fresh<=%d steps<=%d growth<=%d' % ('ABCD'[q], dict(e[0]), e[1], e[5] or '-', e[2], e[3], e[4]))

if __name__ == "__main__": main()
