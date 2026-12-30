#!/usr/bin/env python3
"""kinv.py: a k-testable invariant for the region beyond the frontier-side end?

    kinv.py MACHINE SIDE [-k K] [-grow M] [-test T]

SIDE as for region.py (L reflects first, so the region is right of P). The region's closure
under excursions entered in every state a right move enters is collected up to M cells
(default 14). Its words, padded with ^ and $, give a set of K-factors (default 4); the
candidate language is every word all of whose padded K-factors are in the set (a K-testable
language). The candidate is then checked on every word of it up to T cells (default 16) and
every entry state: the excursion must come back with a word of the language, or halt, or enter
a free-ended closed pattern. Printed: the factor set size, the words tested, failures by kind
(out: came back with a word outside; far/long: did not come back), and a few failures.
A candidate with no failures is an invariant for words up to T cells: if it holds for all
lengths, every excursion beyond the frontier-side end returns (hret of Utmost.HeavyReturn,
4x2-steppot.md §7.7), whatever feeds the region.
"""
import sys, os, itertools
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ret, region

def main():
    a = sys.argv[1:]; m = a.pop(0); side = a.pop(0)
    K, M, Tl = 4, 14, 16
    while a:
        x = a.pop(0)
        if x == '-k': K = int(a.pop(0))
        elif x == '-grow': M = int(a.pop(0))
        elif x == '-test': Tl = int(a.pop(0))
    if side == 'L':
        m = ret.reflect_machine(m)
    T = region.parse(m); closed = ret.closed_for(m)
    qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
    words = {()}; todo = [()]
    while todo:
        w = todo.pop()
        for q in qin:
            r = region.excursion(T, q, w, 20000, M + 40, closed)
            if r[0] == 'exit' and len(r[2]) <= M and r[2] not in words:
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
    res = Counter(); bad = []; ntest = 0
    for n in range(Tl + 1):
        for bits in itertools.product('01', repeat=n):
            s = ''.join(bits)
            if (s and s[-1] == '0') or not inlang(s):
                continue
            ntest += 1
            w = tuple(int(c) for c in s)
            for q in qin:
                kind, q2, w2, t, mx = region.excursion(T, q, w, 200000, n + 60, closed)
                if kind == 'exit':
                    s2 = ''.join(map(str, w2))
                    if inlang(s2):
                        res['ok'] += 1
                    else:
                        res['out'] += 1
                        if len(bad) < 4: bad.append(('out', 'ABCD'[q], s, s2))
                elif kind in ('halt', 'closed'):
                    res[kind] += 1
                else:
                    res[kind] += 1
                    if len(bad) < 4: bad.append((kind, 'ABCD'[q], s, t))
    print('%s side=%s K=%d closure=%d factors=%d words<=%d:%d %s' % (m, side, K, len(words), len(facs), Tl, ntest, dict(res)))
    for b in bad:
        print('  ', b)

main()
