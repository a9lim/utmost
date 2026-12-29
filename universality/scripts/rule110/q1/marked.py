"""T2 + Bbar_w10n19 with the C3 cavity's objects marked by provenance.

The cavity is the type-level cycle
    C3 A_w4n12 Ebar -> C3 Bbar_w10n19 F -> C3 A_w4n12 A F -> C3 A_w4n12 Ebar
(r1 = A_w4n12 + Ebar -> Bbar_w10n19 F, r2 = C3 + Bbar_w10n19 -> C3 A_w4n12 A,
r3 = A + F -> Ebar).  A type-level potential has to be neutral on all three
shapes in every context, and r3's shape is T2's A + F -> Ebar, which T2's
potential needs strict.  Marks separate the cavity's own A + F from the rest:

  r2 (C3 + any Bbar_w10n19, class (0, 25)) emits A_w4n12* and A*;
  r1 with A_w4n12* emits Bbar_w10n19* and F*;
  r3 with A* and F* emits Ebar*;
  every other rule, marked inputs or not, emits unmarked products.

Every evolution of T2 + Bbar_w10n19 lifts to exactly one marked evolution
(marks are read off history), so a certificate here is one there.  Psi:
strict on every rule except the marked cycle r1(A_w4n12*, Ebar*), r2(Bbar*),
r3(A*, F*), which only have to be non-increasing; an elastic slack on the
other rules that involve Bbar_w10n19 or a mark finds what blocks (B).
Phi: every rule non-increasing, B strict.

    python3 -I marked.py CAT.pkl ...
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
sys.path.insert(0, HERE)
import lp3                               # noqa: E402
import lexcore                           # noqa: E402
import numpy as np                       # noqa: E402
from scipy.optimize import linprog       # noqa: E402
from scipy.sparse import coo_matrix      # noqa: E402

def lp(var, rows, rhs_of, slack_of=None):
    nx = len(var)
    ns = 0 if slack_of is None else max(slack_of.values(), default=-1) + 1
    I, J, V = [], [], []
    b = np.zeros(len(rows))
    for i, (co, rhs, lab) in enumerate(rows):
        b[i] = rhs_of(lab, rhs)
        for k, v in co.items():
            I.append(i); J.append(var[k]); V.append(v)
        if slack_of is not None and lab[1] in slack_of:
            I.append(i); J.append(nx + slack_of[lab[1]]); V.append(-1.0)
    A = coo_matrix((V, (I, J)), shape=(len(rows), nx + ns)).tocsr()
    c = np.concatenate([np.full(nx, 1e-6), np.ones(ns)])
    return linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * (nx + ns), method='highs')


def exact(var, rows, rhs_of, xs):
    rows2 = [(co, rhs_of(lab, rhs), lab) for co, rhs, lab in rows]
    return lp3.verify(var, rows2, xs)


MARK = {'A': 'A*', 'A_w4n12': 'A_w4n12*', 'F': 'F*', 'Ebar': 'Ebar*', 'Bbar_w10n19': 'Bbar_w10n19*'}
UNMARK = {v: k for k, v in MARK.items()}


def shape(r):
    return (r[1], r[2], tuple(r[3]))


R1 = ('A_w4n12', 'Ebar', ('Bbar_w10n19', 'F'))
R2 = ('C3', 'Bbar_w10n19', ('C3', 'A_w4n12', 'A'))
R3 = ('A', 'F', ('Ebar',))


def lift(rules):
    out, cyc = [], set()
    for name, x, y, prods in rules:
        sh = (x, y, tuple(prods))
        xs = [x] + ([MARK[x]] if x in MARK else [])
        ys = [y] + ([MARK[y]] if y in MARK else [])
        for xx in xs:
            for yy in ys:
                p = list(prods)
                if sh == R2 and '(0, 25)' in name:
                    p = ['C3', 'A_w4n12*', 'A*']
                elif sh == R1 and xx == 'A_w4n12*':
                    p = ['Bbar_w10n19*', 'F*']
                elif sh == R3 and xx == 'A*' and yy == 'F*':
                    p = ['Ebar*']
                nm = '%s [%s %s]' % (name, xx, yy) if (xx != x or yy != y or p != list(prods)) else name
                out.append((nm, xx, yy, p))
                if (sh == R1 and xx == 'A_w4n12*' and yy == 'Ebar*') or \
                   (sh == R2 and '(0, 25)' in name and yy == 'Bbar_w10n19*') or \
                   (sh == R3 and xx == 'A*' and yy == 'F*'):
                    cyc.add(nm)
    return out, cyc


if __name__ == '__main__':
    pk = sys.argv[1:]
    base = lexcore.model_rules(pk, lexcore.T2)
    rules0 = lexcore.model_rules(pk, lexcore.T2 + ['Bbar_w10n19'])
    rules, cyc = lift(rules0)
    t2heads = {r[0] for r in base}
    print('%d rules unmarked, %d marked; the marked cycle (%d):' % (len(rules0), len(rules), len(cyc)))
    for c in sorted(cyc):
        print('   ', c)
    cand = [r for r in rules if r[0] not in t2heads and r[0] not in cyc]
    var, rows = lp3.build(rules, 2)
    slack = {r[0]: i for i, r in enumerate(cand)}

    def rhs_psi(lab, rhs):
        return 0 if (lab[0] == 'S' and lab[1] in cyc) else rhs
    res = lp(var, rows, rhs_psi, slack)
    print('Psi elastic LP:', res.message)
    if res.x is None:
        sys.exit(1)
    nx = len(var)
    B = [r for r in cand if res.x[nx + slack[r[0]]] > 1e-7]
    print('blocking set B (%d), slack sum %.3f:' % (len(B), res.x[nx:].sum()))
    for r in B:
        print('   t = %8.3f  %s' % (res.x[nx + slack[r[0]]], r[0]))
    Bn = {r[0] for r in B}
    rowsP = [(co, rhs, lab) for co, rhs, lab in rows if lab[1] not in Bn]
    r1 = lp(var, rowsP, rhs_psi)
    ok1 = r1.status == 0 and exact(var, rowsP, rhs_psi, r1.x)[0]
    print('Psi on all but B (marked cycle non-increasing, the rest strict):', 'VERIFIED exactly' if ok1 else 'FAILED')

    def rhs_phi(lab, rhs):
        if lab[0] == 'S':
            return -1 if lab[1] in Bn else 0
        return 0
    r2 = lp(var, rows, rhs_phi)
    ok2 = r2.status == 0 and exact(var, rows, rhs_phi, r2.x)[0]
    print('Phi (all non-increasing, B strict):', 'VERIFIED exactly' if ok2 else 'not found (%s)' % r2.message)
    if not ok2 and B:
        for r in B:
            def rhs1(lab, rhs, nm=r[0]):
                if lab[0] == 'S':
                    return -1 if lab[1] == nm else 0
                return 0
            rr = lp(var, rows, rhs1)
            print('   Phi strict on this one alone: %-60s %s' % (r[0], rr.status == 0))
