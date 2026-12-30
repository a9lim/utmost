#!/usr/bin/env python3
"""advx.py: do excursions from every adversarially reachable region word come back?

    advx.py MACHINE SIDE [-maxlen M] [-N STEPS]

As region.py (SIDE L reflects first), but the closure is kept to words of at most M cells
(default 24), and what is reported is whether any excursion from a word of the closure fails
to come back (runs STEPS steps or more than M + 40 cells out without an exit, a halt or a
closed-set configuration). A closure with no such excursion is the hypothesis "every
excursion returns" of 4x2-steppot.md §7.2, sampled to M cells. Printed: words kept, words
dropped for length, failures (with the run), and the longest excursion.
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ret, region

def main():
    a = sys.argv[1:]
    m = a.pop(0); side = a.pop(0)
    M, N = 24, 5000
    while a:
        x = a.pop(0)
        if x == '-maxlen': M = int(a.pop(0))
        elif x == '-N': N = int(a.pop(0))
    if side == 'L':
        m = ret.reflect_machine(m)
    T = region.parse(m)
    closed = ret.closed_for(m)
    qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
    words = {(): None}; todo = [()]; dropped = 0; fails = []; longest = (0, None)
    while todo:
        w = todo.pop()
        for q in qin:
            kind, q2, w2, t, mx = region.excursion(T, q, w, N, M + 40, closed)
            if t > longest[0]: longest = (t, ('ABCD'[q], ''.join(map(str, w)), kind))
            if kind == 'exit':
                if len(w2) > M:
                    dropped += 1
                elif w2 not in words:
                    words[w2] = (q, w); todo.append(w2)
            elif kind not in ('halt', 'closed'):
                fails.append((kind, 'ABCD'[q], ''.join(map(str, w)) or '-', t, mx))
    print('%s qin=%s words=%d dropped=%d fails=%d longest=%s' % (m, ''.join('ABCD'[q] for q in qin), len(words), dropped, len(fails), longest))
    for f in fails[:5]:
        print('  fail', f)

main()
