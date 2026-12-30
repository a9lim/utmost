#!/usr/bin/env python3
"""congr.py: is the excursion behaviour of region words finite-state (read from the far end)?

    congr.py MACHINE SIDE [-n N] [-all]

For every word up to N cells (ending in 1, or empty; in the kinv 3-factor language unless -all)
and every entry state, the excursion from cell 1 (region.excursion, closed set from evtc). The
behaviour of a word is, per entry state, the outcome kind, the exit state and the class of the
word it leaves. Partition refinement for the coarsest congruence under prepending a symbol at the
wall (a.w), with the left-behind words' classes as part of the behaviour, missing words (longer
than N) as unknown. Printed: the class count among words of length <= k for each k <= N; a count
that stops growing is a sign of a finite summary.
"""
import sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region

def main():
    a = sys.argv[1:]; m = a.pop(0); side = a.pop(0)
    n = int(a[a.index('-n') + 1]) if '-n' in a else 12
    allw = '-all' in a
    if side == 'L': m = ret.reflect_machine(m)
    T = region.parse(m); closed = ret.closed_for(m)
    qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
    words = []
    for L in range(n + 1):
        for bits in itertools.product((0, 1), repeat=L):
            if L and bits[-1] == 0: continue
            words.append(bits)
    idx = {w: i for i, w in enumerate(words)}
    beh = {}
    for w in words:
        row = []
        for q in qin:
            kind, q2, w2, t, mx = region.excursion(T, q, w, 200000, len(w) + 80, closed)
            row.append((kind, q2 if kind == 'exit' else None, w2 if kind == 'exit' else None))
        beh[w] = row
    reach = set()
    # words reachable from the blank word by excursions (within the sample)
    todo = [()]; reach.add(())
    while todo:
        w = todo.pop()
        for k, q2, w2 in beh[w]:
            if k == 'exit' and w2 in idx and w2 not in reach:
                reach.add(w2); todo.append(w2)
    trim = lambda w: tuple(region.trim(list(w)))
    cls = {w: (tuple((k, q2) for k, q2, _ in beh[w]),) for w in words}
    for it in range(40):
        key = {}
        for w in words:
            ext = tuple(cls.get(trim((s,) + w), '?') if len(w) < n else '?' for s in (0, 1))
            res = tuple(cls.get(w2, '?') if w2 is not None else None for _, _, w2 in beh[w])
            key[w] = (cls[w], ext, res)
        ids = {}
        new = {w: ids.setdefault(key[w], len(ids)) for w in words}
        if len(set(new.values())) == len(set(cls.values())):
            cls = new; break
        cls = new
    out = []
    for k in range(n + 1):
        out.append(len({cls[w] for w in words if len(w) <= k}))
    outr = [len({cls[w] for w in words if len(w) <= k and w in reach}) for k in range(n + 1)]
    print(m, 'classes', out, 'reach', len(reach), outr)

main()
