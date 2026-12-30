"""T2 + Bbar_w10n19 with the messenger eliminated, and an order-2 potential
on the result.

Bbar_w10n19 (b) is the fastest left-mover and nothing crosses it; it is
always the leftmost product of the rule that makes it, and no rule with b
as an input has b among its products.  So each b has one birth M = P Q ->
b R and at most one death D = Y b -> Y', with Y its left neighbour when it
arrives.  While b travels, the parts of the row on either side of it are
causally independent (nothing crosses it), so any time-ordered history can
be relinearised with M put just before D: the left side's events up to the
one that makes Y first, then M D, then the right side's events that use
R.  Just before M, Y and P are adjacent (anything between them would have
been met by b first).  So the history is one of the b-free system whose
events are the rules without b plus the fused three-body events

    Y P Q -> Y' R            for each maker M and destroyer D,
    P Q -> R                 when b never dies (it escapes left),

and its number of events is at most twice the fused system's.  (An
escaping b stays where it is in the history; dropping it only lets the
fused system do more than the row can, which is safe for a bound.)  The marked
C3 cavity's b* fuses the same way (its fused turn is the cycle, allowed
to be non-increasing).  An order-2 potential strict on every fused and
b-free rule other than the cycle then bounds the history: Q1 for T2 + b.

    python3 -I fuse.py BASE.pkl FAM.pkl COMP.pkl COMPFAM.pkl
"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
sys.path.insert(0, os.path.join(HERE, '..', 'q1'))
sys.path.insert(0, HERE)
import numpy as np                    # noqa: E402
from scipy.optimize import linprog    # noqa: E402
from scipy.sparse import coo_matrix   # noqa: E402
import lp3                            # noqa: E402
import adj                            # noqa: E402

BETA = {'Bbar_w10n19', 'Bbar_w10n19*'}
BFAM = {'B', 'B_w10n7', 'B_w12n6', 'B_w2n8', 'Bbar', 'Bbar_w8n25', 'Bhat'}


def fused_rules(rules, cyc):
    makers = [r for r in rules if any(p in BETA for p in r[3])]
    killers = [r for r in rules if r[2] in BETA]
    plain = [r for r in rules if r not in makers and r not in killers]
    assert not [r for r in rules if r[1] in BETA], 'b caught something on its right'
    for r in makers:
        assert r[3][0] in BETA and sum(p in BETA for p in r[3]) == 1, r
        assert r[1] not in BETA and r[2] not in BETA, r
    for r in killers:
        assert not any(p in BETA for p in r[3]), r
    out = []          # (name, inputs, prods, cycle?, left-spectators)
    for r in plain:
        out.append((r[0], (r[1], r[2]), list(r[3]), r[0] in cyc, None))
    nfu = 0
    for m in makers:
        b = m[3][0]
        for d in killers:
            if d[2] != b:
                continue
            nm = '%s  <=  %s' % (m[0], d[0])
            out.append((nm, (d[1], m[1], m[2]), list(d[3]) + list(m[3][1:]),
                        m[0] in cyc and d[0] in cyc, None))
            nfu += 1
        out.append(('%s  (escapes)' % m[0], (m[1], m[2]), list(m[3][1:]), False, None))
    return out, len(makers), len(killers), nfu


def own(inp, prods):
    co = Counter()
    for p in prods:
        if p != 'W':
            co[('e', p)] += 1
    for q in inp:
        if q != 'W':
            co[('e', q)] -= 1
    for i in range(len(prods)):
        for j in range(i + 1, len(prods)):
            co[('w', prods[i], prods[j])] += 1
    for i in range(len(inp)):
        for j in range(i + 1, len(inp)):
            co[('w', inp[i], inp[j])] -= 1
    return co


def dL(z, inp, prods):
    co = Counter()
    for p in prods:
        co[('w', z, p)] += 1
    for q in inp:
        co[('w', z, q)] -= 1
    return co


def dR(z, inp, prods):
    co = Counter()
    for p in prods:
        co[('w', p, z)] += 1
    for q in inp:
        co[('w', q, z)] -= 1
    return co


def build(frules):
    types = sorted({t for _, inp, p, _, _ in frules for t in list(inp) + p})
    nw = [t for t in types if t != 'W']
    rows, seen = [], set()
    for name, inp, prods, cy, lspec in frules:
        wall = inp[-1] == 'W'
        co = own(inp, prods)
        if not wall:
            co.update(dR('W', inp, prods))
        rows.append((lp3.clean(co), 0 if cy else -1, ('S', name)))
        for z in nw:
            if lspec != 'B' or z in BFAM:
                c = lp3.clean(dL(z, inp, prods))
                key = ('L', tuple(sorted(c.items())))
                if c and key not in seen:
                    seen.add(key)
                    rows.append((c, 0, ('L', name, z)))
            if not wall:
                c = lp3.clean(dR(z, inp, prods))
                key = ('R', tuple(sorted(c.items())))
                if c and key not in seen:
                    seen.add(key)
                    rows.append((c, 0, ('R', name, z)))
    var = {}
    for co, _, _ in rows:
        for k in co:
            var.setdefault(k, len(var))
    return var, rows


def elastic(var, rows):
    """Strict rows may buy slack t_name; minimise the total."""
    names = sorted({lab[1] for _, rhs, lab in rows if lab[0] == 'S' and rhs < 0})
    ni = {n: i for i, n in enumerate(names)}
    nv = len(var)
    I, J, V, b = [], [], [], []
    for k, (co, rhs, lab) in enumerate(rows):
        for kk, v in co.items():
            I.append(k); J.append(var[kk]); V.append(v)
        if lab[1] in ni:
            I.append(k); J.append(nv + ni[lab[1]]); V.append(-1.0)
        b.append(rhs)
    A = coo_matrix((V, (I, J)), shape=(len(rows), nv + len(names))).tocsr()
    c = np.concatenate([np.full(nv, 1e-6), np.ones(len(names))])
    res = linprog(c, A_ub=A, b_ub=np.array(b, float), bounds=[(0, None)] * (nv + len(names)), method='highs')
    return res, names


if __name__ == '__main__':
    pk = [a for a in sys.argv[1:] if not a.startswith('--')]
    rules, cyc = adj.load(pk)
    fr, nm, nk, nfu = fused_rules(rules, cyc)
    print('%d marked rules: %d makers, %d killers -> %d fused, %d rules in all (%d cycle)'
          % (len(rules), nm, nk, nfu, len(fr), sum(r[3] for r in fr)), flush=True)
    for r in fr:
        if r[3]:
            print('   cycle:', r[0], ' '.join(r[1]), '->', ' '.join(r[2]))
    var, rows = build(fr)
    print('%d vars, %d rows' % (len(var), len(rows)), flush=True)
    res = lp3.solve(var, rows)
    print('strict LP:', res.message, flush=True)
    if res.status == 0:
        ok, worst, q = lp3.verify(var, rows, res.x)
        print('exact check:', 'VERIFIED' if ok else 'failed', worst)
        if ok:
            with open('fuse_cert.tsv', 'w') as f:
                for k, v in sorted(q.items(), key=lambda t: str(t[0])):
                    if v:
                        f.write('%s\t%s\n' % ('\t'.join(k), v))
        sys.exit(0)
    res, names = elastic(var, rows)
    print('elastic LP:', res.message)
    if res.status == 0:
        sl = sorted(((res.x[len(var) + i], n) for i, n in enumerate(names) if res.x[len(var) + i] > 1e-7),
                    reverse=True)
        print('blocking set (%d), slack sum %.3f:' % (len(sl), sum(t for t, _ in sl)))
        for t, n in sl:
            print('   t = %8.3f  %s' % (t, n))
