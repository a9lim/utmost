"""Which rules a new type brings break T2's order-2 potential: one elastic
LP.  T2's 1,000 rules keep lp3.py's rows (own <= -1, spectators <= 0); each
rule the new type X brings gets one slack t_r >= 0 added to all of its rows,
and the LP minimises the sum of the slacks.  The rules with t_r > 0 in the
optimum are a blocking set: T2 plus every other rule of X is strictly
ranked by one potential (re-checked exactly at the end), and those rules
are what a certificate has to pay for some other way.

    python3 -I elastic.py X CAT.pkl ...
"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
sys.path.insert(0, HERE)
import numpy as np                       # noqa: E402
from scipy.optimize import linprog       # noqa: E402
from scipy.sparse import coo_matrix      # noqa: E402
import lp3                               # noqa: E402
import lexcore                           # noqa: E402

if __name__ == '__main__':
    X = sys.argv[1]
    pk = sys.argv[2:]
    base = lexcore.model_rules(pk, lexcore.T2)
    both = lexcore.model_rules(pk, lexcore.T2 + [X])
    heads = {r[0] for r in base}
    extra = [r for r in both if r[0] not in heads]
    print('T2: %d rules; %s brings %d more' % (len(base), X, len(extra)), flush=True)
    var, rows = lp3.build(base + extra, 2)
    nx = len(var)
    slack = {r[0]: nx + i for i, r in enumerate(extra)}
    I, J, V = [], [], []
    b = np.zeros(len(rows))
    for i, (co, rhs, lab) in enumerate(rows):
        b[i] = rhs
        for k, v in co.items():
            I.append(i); J.append(var[k]); V.append(v)
        if lab[1] in slack:
            I.append(i); J.append(slack[lab[1]]); V.append(-1.0)
    n = nx + len(extra)
    A = coo_matrix((V, (I, J)), shape=(len(rows), n)).tocsr()
    c = np.zeros(n)
    c[nx:] = 1.0
    c[:nx] = 1e-6
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * n, method='highs')
    print('LP:', res.message, 'sum of slacks %.4f' % res.x[nx:].sum())
    block = [r for r in extra if res.x[slack[r[0]]] > 1e-7]
    print('blocking rules (%d):' % len(block))
    for r in block:
        print('   t = %.4f  %s' % (res.x[slack[r[0]]], r[0]))
    kept = [r for r in extra if r not in block]
    var2, rows2 = lp3.build(base + kept, 2)
    res2 = lp3.solve(var2, rows2)
    ok = res2.status == 0 and lp3.verify(var2, rows2, res2.x)[0]
    print('T2 + the other %d rules of %s: exact potential %s' % (len(kept), X, 'VERIFIED' if ok else 'not found'))
