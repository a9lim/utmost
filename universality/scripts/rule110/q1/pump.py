"""Why no order-2 potential can be non-increasing everywhere and strict on
one rule: the Farkas certificate, read as a pump.

Phi with weights >= 0, rows A x <= b (lp3.py's rows: own and spectator
terms), b = -1 on the chosen rule's own row and 0 elsewhere, is infeasible
iff some y >= 0 has y^T A >= 0 and y^T b < 0: a nonnegative combination of
rule applications (own rows) and of rule applications seen by a spectator
(L/R rows) whose net change of every potential term is >= 0, the chosen
rule among them.  Its support is the type-level cycle or pump the rule sits
in.  The LP below minimises sum y with y_rule = 1.

    python3 -I pump.py X 'RULE HEAD' CAT.pkl ...
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
sys.path.insert(0, HERE)
import numpy as np                       # noqa: E402
from scipy.optimize import linprog       # noqa: E402
from scipy.sparse import coo_matrix      # noqa: E402
import lp3                               # noqa: E402
import lexcore                           # noqa: E402

if __name__ == '__main__':
    X, head = sys.argv[1], sys.argv[2]
    pk = sys.argv[3:]
    rules = lexcore.model_rules(pk, lexcore.T2 + [X])
    var, rows = lp3.build(rules, 2)
    nr = len(rows)
    # variables y_i >= 0; constraints: for every potential variable k,
    # -(sum_i y_i A_ik) <= 0; and y_target = 1
    I, J, V = [], [], []
    for i, (co, rhs, lab) in enumerate(rows):
        for k, v in co.items():
            I.append(var[k]); J.append(i); V.append(-v)
    A = coo_matrix((V, (I, J)), shape=(len(var), nr)).tocsr()
    tgt = [i for i, (co, rhs, lab) in enumerate(rows) if lab[0] == 'S' and lab[1] == head]
    assert len(tgt) == 1, (head, tgt)
    Aeq = coo_matrix(([1.0], ([0], [tgt[0]])), shape=(1, nr)).tocsr()
    res = linprog(np.ones(nr), A_ub=A, b_ub=np.zeros(len(var)), A_eq=Aeq, b_eq=[1.0],
                  bounds=[(0, None)] * nr, method='highs')
    print(res.message)
    if res.x is None:
        sys.exit(0)
    sup = sorted(((res.x[i], rows[i][2]) for i in range(nr) if res.x[i] > 1e-9), key=lambda t: -t[0])
    print('support: %d rows, total weight %.3f' % (len(sup), res.x.sum()))
    for w, lab in sup:
        print('  %8.4f  %s' % (w, ' | '.join(str(a) for a in lab)))
