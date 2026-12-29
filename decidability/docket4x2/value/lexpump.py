"""Trace how lexcert's weight bounds pump: run the table fixpoint with the clip raised and
record, for each outcome, its bound after each round; print the outcomes whose bound keeps rising
and the cell-process derivation of one of them.
lexpump.py SPEC SIDE K WT [SIM]"""
import os, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
sys.path.insert(0, os.path.join(HERE, '..', 'catd'))
import extcert as E
import lexcert as LX
from walkabs import mirror
from why import fmt, key_s
from cg import Side
spec, side, K = sys.argv[1], sys.argv[2], int(sys.argv[3])
wt = sys.argv[4] if sys.argv[4] in ('ones', 'zeros', 'ext') else eval(sys.argv[4])
sim = int(sys.argv[5]) if len(sys.argv) > 5 else 0
E.CLIP = 10 ** 6
LX.dadd = E.dadd
sd = Side(spec, side)
rows, tl = sd.dfa
M = LX.Machine(mirror(spec) if side == 'R' else spec, K, dfa=tuple(tuple(r) for r in rows), R=frozenset(tl | {0}), wt=wt, sim=sim, cap=4)
# run the fixpoint a bounded number of rounds by hand
M.base, M.found = M.blank_visits()
M.fullkeys = [(q, f) for q in M.lent for l in sorted(M.R - {0}) for f in M.allref(K, (), l)]
vstarts = [(q, x, a0) for q, f in M.fullkeys for x, a0 in M.heads(f)]
hist = collections.defaultdict(list)
for rnd in range(12):
    steps = 0
    while M.work and steps < 20000:
        k = M.work.pop(); steps += 1
        ch = False
        for o, d in M.evaluate(k).items():
            if o not in M.S[k]:
                M.S[k].add(o); M.D[(k, o)] = d; ch = True
            elif o is not None:
                nd = E.dmax(M.D[(k, o)], d)
                if nd != M.D[(k, o)]: M.D[(k, o)] = nd; ch = True
        if ch:
            for k2 in M.deps[k]: M.work.append(k2)
    for q, x, a in vstarts:
        try: M.proc(q, x, a, 0)
        except E.Fail: pass
    for (k, o), d in M.D.items():
        hist[(k, o)].append(d)
    if not M.work: break
rising = [(ko, h) for ko, h in hist.items() if ko[1] is not None and len(set(x for x in h if x is not None)) > 3]
print('outcomes:', len(hist), 'rising:', len(rising), 'work left', len(M.work))
for (k, o), h in sorted(rising, key=lambda t: key_s(t[0][0]))[:12]:
    print('  %-14s -> %s:%s g%d  %s' % (key_s(k), 'ABCDEFGH'[o[0]], fmt(o[1]), o[2], h[-6:]))
