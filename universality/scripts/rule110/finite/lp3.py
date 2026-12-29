"""Two- and three-body potentials, with W folded in, and an exact check.

Psi = sum e(g) + sum_{g<h} w(g, h) + [order 3] sum_{g<h<k} u(g, h, k)
over the objects of a configuration in left-to-right order, all weights
>= 0.  An event X Y -> P_1 .. P_m (adjacent X, Y) changes Psi by
    own + sum_{z left} dL(z) + sum_{z right} dR(z)
        + sum_{z1<z2 left} LL + sum_{z1 left, z2 right} LR + sum_{z1<z2 right} RR,
each term a linear form in the weights (lp2.py has the order-2 case).
W sits once at the right end of every configuration, so for a non-wall
event the terms that involve W are always present and are added to the
term they ride with: own += dR(W), dL(z) += LR(z, W), dR(z) += RR(z, W).
Feasible means own <= -1 and every other term <= 0 for every type choice,
so Psi >= 0 drops by >= 1 per event and every evolution of the model
is finite.  This is more permissive than lp2.py (which asks dR(W) <= 0 on
its own) and still sound.

The solution is rationalised (denominators <= 10^4) and every row is
re-checked in exact arithmetic, so a 'VERIFIED' line is a checked
certificate, not a floating-point verdict.

python3 -I lp3.py 2|3 strict|compound CAT.pkl ... [--allow T1,T2,...]
"""
import os
import sys
from collections import Counter
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np                       # noqa: E402
from scipy.optimize import linprog       # noqa: E402
from scipy.sparse import coo_matrix      # noqa: E402
import lp2                               # noqa: E402
import lex                               # noqa: E402


def own_terms(x, y, prods, order):
    co = Counter()
    for p in prods:
        if p != 'W':
            co[('e', p)] += 1
    for q in (x, y):
        if q != 'W':
            co[('e', q)] -= 1
    m = len(prods)
    for i in range(m):
        for j in range(i + 1, m):
            co[('w', prods[i], prods[j])] += 1
    co[('w', x, y)] -= 1
    if order == 3:
        for i in range(m):
            for j in range(i + 1, m):
                for k in range(j + 1, m):
                    co[('u', prods[i], prods[j], prods[k])] += 1
    return co


def dL(z, x, y, prods, order):
    co = Counter()
    for p in prods:
        co[('w', z, p)] += 1
    co[('w', z, x)] -= 1
    co[('w', z, y)] -= 1
    if order == 3:
        m = len(prods)
        for i in range(m):
            for j in range(i + 1, m):
                co[('u', z, prods[i], prods[j])] += 1
        co[('u', z, x, y)] -= 1
    return co


def dR(z, x, y, prods, order):
    co = Counter()
    for p in prods:
        co[('w', p, z)] += 1
    co[('w', x, z)] -= 1
    co[('w', y, z)] -= 1
    if order == 3:
        m = len(prods)
        for i in range(m):
            for j in range(i + 1, m):
                co[('u', prods[i], prods[j], z)] += 1
        co[('u', x, y, z)] -= 1
    return co


def tri(a, b, x, y, prods, slot):
    """u-terms with two spectators a, b; slot 0: a<b<event, 1: a<event<b,
    2: event<a<b."""
    co = Counter()
    for p in prods:
        k = (a, b, p) if slot == 0 else (a, p, b) if slot == 1 else (p, a, b)
        co[('u',) + k] += 1
    for q in (x, y):
        k = (a, b, q) if slot == 0 else (a, q, b) if slot == 1 else (q, a, b)
        co[('u',) + k] -= 1
    return co


def clean(co):
    return Counter({k: v for k, v in co.items() if v != 0 and not (k[0] == 'w' and k[1] == 'W')
                    and not (k[0] == 'u' and 'W' in k[1:3])})


def build(rules, order):
    types = sorted({t for _, x, y, p in rules for t in [x, y] + p})
    nw = [t for t in types if t != 'W']
    rows = []
    for name, x, y, prods in rules:
        wall = (y == 'W')
        own = own_terms(x, y, prods, order)
        if not wall:
            own.update(dR('W', x, y, prods, order))
        rows.append((clean(own), -1, ('S', name)))
        for z in nw:
            co = dL(z, x, y, prods, order)
            if order == 3 and not wall:
                co.update(tri(z, 'W', x, y, prods, 1))
            co = clean(co)
            if co:
                rows.append((co, 0, ('L', name, z)))
            if wall:
                continue
            co = dR(z, x, y, prods, order)
            if order == 3:
                co.update(tri(z, 'W', x, y, prods, 2))
            co = clean(co)
            if co:
                rows.append((co, 0, ('R', name, z)))
        if order == 3:
            for a in nw:
                for b in nw:
                    for slot in ((0, 1, 2) if not wall else (0,)):
                        co = clean(tri(a, b, x, y, prods, slot))
                        if co:
                            rows.append((co, 0, ('T%d' % slot, name, a, b)))
    var = {}
    for co, _, _ in rows:
        for k in co:
            if k not in var:
                var[k] = len(var)
    return var, rows


def solve(var, rows):
    I, J, V = [], [], []
    b = np.zeros(len(rows))
    for i, (co, rhs, _) in enumerate(rows):
        b[i] = rhs
        for k, v in co.items():
            I.append(i)
            J.append(var[k])
            V.append(v)
    A = coo_matrix((V, (I, J)), shape=(len(rows), len(var))).tocsr()
    res = linprog(np.ones(len(var)), A_ub=A, b_ub=b, bounds=[(0, None)] * len(var), method='highs')
    return res


def verify(var, rows, xs):
    """Rationalise and check every row exactly.  Several roundings are tried
    (nearest fraction with denominator <= 10^4, then onto a fixed
    denominator: the LP's vertices here tend to live on multiples of 1/14),
    and the first that passes every row is returned; any that passes is a
    certificate."""
    first = None
    for mode in [('limit', 10 ** 4), ('grid', 14), ('grid', 84), ('grid', 420), ('grid', 2520),
                 ('limit', 10 ** 6)]:
        if mode[0] == 'limit':
            q = {k: Fraction(xs[i]).limit_denominator(mode[1]) for k, i in var.items()}
        else:
            q = {k: Fraction(round(xs[i] * mode[1]), mode[1]) for k, i in var.items()}
        q = {k: (v if v > 0 else Fraction(0)) for k, v in q.items()}
        worst, bad = None, None
        for co, rhs, lab in rows:
            s = sum(v * q[k] for k, v in co.items())
            if s > rhs:
                bad = (lab, s)
                break
            if lab[0] == 'S' and (worst is None or s > worst):
                worst = s
        if bad is None:
            return True, worst, q
        first = first or bad
    return False, first[0], first[1]


if __name__ == '__main__':
    order = int(sys.argv[1])
    mode = sys.argv[2]
    allow = None
    pk = []
    for a in sys.argv[3:]:
        if a.startswith('--allow='):
            allow = set(a[8:].split(',')) | {'W'}
        else:
            pk.append(a)
    rules = lex.compound_rules(pk) if mode == 'compound' else lp2.rules_of(mode, pk)
    if allow:
        rules = [r for r in rules if {r[1], r[2]} | set(r[3]) <= allow]
    var, rows = build(rules, order)
    print('order %d %s: %d rules, %d vars, %d rows' % (order, mode, len(rules), len(var), len(rows)), flush=True)
    res = solve(var, rows)
    if res.status != 0:
        print('NO POTENTIAL (%s)' % res.message)
        sys.exit(1)
    ok, a, b = verify(var, rows, res.x)
    if ok:
        print('VERIFIED exactly: every own term <= %s, every spectator term <= 0' % a)
        nz = sorted(((v, k) for k, v in b.items() if v > 0), reverse=True)
        print('  %d nonzero weights; largest:' % len(nz), ', '.join('%s=%s' % ('/'.join(k), v) for v, k in nz[:12]))
    else:
        print('LP feasible but rationalised check failed at', a, b)
