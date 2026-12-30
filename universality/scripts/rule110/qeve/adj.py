"""Order-2 potentials plus adjacent-pair terms, on T2 + Bbar_w10n19 marked.

lp3.py's potential Psi = sum e(g) + sum over ordered pairs w(g, h) sees a
configuration as a multiset of ordered pairs, which is blind to what sits
between two objects.  Here a third part reads neighbours:

    Phi = sum e(g) + sum_{g < h} w(g, h) + sum_{g, h adjacent} a(g, h),

with the left boundary (the null front) as a type `^` and W as the right
end.  An event L [X Y] R -> L [P_1 .. P_m] R changes the adjacent part by
    a(L, P_1) - a(L, X) + sum a(P_i, P_i+1) - a(X, Y) + a(P_m, R) - a(Y, R),
which depends on the event's two neighbours and nothing further, so it
joins the own row as  own + alpha_r + beta_r <= rhs  with
alpha_r >= a(L, P_1) - a(L, X) for every L and beta_r >= a(P_m, R) - a(Y, R)
for every R (an annihilation couples L and R: one row per pair).  Far
spectators see only the all-pairs part, as in lp3.py.  Sound for the same
reason: every change is a sum of row values, each <= its rhs.

Rules are marked.py's lift (the C3 cavity's objects marked by provenance).

    python3 -I adj.py MODE CAT.pkl ...
MODE  full: every rule strict (own <= -1) except the marked cycle (<= 0).
      phi:  every rule non-increasing, the 15 B rules strict.
      lex:  lexicographic levels (each a Phi non-increasing everywhere,
            strict on as many remaining rules as it can), the core printed.
"""
import os
import sys
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
sys.path.insert(0, os.path.join(HERE, '..', 'q1'))
import numpy as np                       # noqa: E402
from scipy.optimize import linprog       # noqa: E402
from scipy.sparse import coo_matrix      # noqa: E402
import lp3                               # noqa: E402
import lexcore                           # noqa: E402
import marked                            # noqa: E402

B_HEADS = [
    'F + E1 (0, 1) -> Bbar_w10n19 F C2 A',
    'F + E2 (2, 21) -> Bbar_w10n19 F C2',
    'F + E3 (0, 1) -> Bbar_w10n19 F D1',
    'D2 + Bbar_w10n19 (1, 15) -> B Bbar Ebar A A A A',
    'C3 + Bbar_w10n19 (0, 11) -> B E1 A_w4n12 A A A',
    'C3 + Bbar_w10n19 (0, 25) -> C3 A_w4n12 A [C3 Bbar_w10n19]',
    'F + Bbar_w10n19 (4, 13) -> G1 C1 A',
    'Ebar + Bbar_w10n19 (1, 3) -> B G1 Ebar A',
    'Ebar + Bbar_w10n19 (3, 9) -> B G1 Ebar A',
    'Ebar + Bbar_w10n19 (5, 1) -> B G1 C1 A_w4n12',
    'Ebar + Bbar_w10n19 (5, 1) -> B G1 C1 A_w4n12 [Ebar Bbar_w10n19*]',
    'A_w4n12 + Ebar (0, 4) -> Bbar_w10n19 F',
    'A_w4n12 + Ebar (0, 4) -> Bbar_w10n19 F [A_w4n12* Ebar]',
    'A_w4n12 + Ebar (2, 10) -> Bbar_w10n19 F',
    'A_w4n12 + Ebar (2, 10) -> Bbar_w10n19 F [A_w4n12* Ebar]',
]
LEFT = '^'


def load(pk, g1=False):
    rules0 = lexcore.model_rules(pk, lexcore.T2 + ['Bbar_w10n19'])
    rules, cyc = marked.lift(rules0)
    if g1:
        rules, cyc2 = lift_g1(rules)
        cyc = cyc | cyc2
    return rules, cyc


G1MARK = {'A': 'A^', 'A_w4n12': 'A_w4n12^', 'F': 'F^', 'Ebar': 'Ebar^', 'Bbar_w10n19': 'Bbar_w10n19^'}


def lift_g1(rules):
    """A second provenance mark for the G1 cavity
        G1 A_w4n12 Ebar -> G1 Bbar_w10n19 F -> G1 A_w4n12 A F -> G1 A_w4n12 Ebar,
    whose every turn fires an unmarked A_w4n12 + Ebar (a B rule): G1 + any
    Bbar_w10n19 emits A_w4n12^ and A^; A_w4n12^ + any Ebar emits
    Bbar_w10n19^ and F^; A^ + F^ emits Ebar^.  A ^ input of any other rule
    acts as its unmarked type, with unmarked products.  The ^ cycle is
    G1 + Bbar_w10n19^, A^ + F^, A_w4n12^ + Ebar^."""
    out, cyc = [], set()
    for name, x, y, prods in rules:
        bx = marked.UNMARK.get(x, x)
        by = marked.UNMARK.get(y, y)
        xs = [x] + ([G1MARK[x]] if x in G1MARK else [])
        ys = [y] + ([G1MARK[y]] if y in G1MARK else [])
        for xx in xs:
            for yy in ys:
                p = list(prods)
                core = (bx, by, tuple(marked.UNMARK.get(q, q) for q in prods))
                if xx == 'G1' and by == 'Bbar_w10n19' and core[2] == ('G1', 'A_w4n12', 'A'):
                    p = ['G1', 'A_w4n12^', 'A^']
                elif xx == 'A_w4n12^' and by == 'Ebar' and core[2] == ('Bbar_w10n19', 'F'):
                    p = ['Bbar_w10n19^', 'F^']
                elif xx == 'A^' and yy == 'F^' and core[2] == ('Ebar',):
                    p = ['Ebar^']
                elif xx != x or yy != y:
                    # a ^ input elsewhere: same products as the unmarked rule
                    p = list(prods)
                nm = name if (xx == x and yy == y and p == list(prods)) else '%s {%s %s}' % (name, xx, yy)
                if p != list(prods) and xx == x and yy == y:
                    nm = '%s {->^}' % name
                out.append((nm, xx, yy, p))
                if (xx == 'G1' and yy == 'Bbar_w10n19^' and p[1:] == ['A_w4n12^', 'A^']) or \
                   (xx == 'A_w4n12^' and yy == 'Ebar^' and p == ['Bbar_w10n19^', 'F^']) or \
                   (xx == 'A^' and yy == 'F^' and p == ['Ebar^']):
                    cyc.add(nm)
    return out, cyc


def build(rules, adjacent=True):
    """lp3's order-2 rows plus the adjacent part.  Returns var, rows, free
    (variables allowed negative), own (rule name -> own-row indices).

    A row is (co, rhs, lab, names): names is the set of rules the row
    speaks for.  Spectator rows that several rules share (same inputs and
    product multiset) are kept once.  alpha depends only on (X, P_1) and
    beta only on (Y, P_m), so they are shared too; their rows only define
    a max, so they are always in play."""
    var, rows0 = lp3.build(rules, 2)
    rows, seen = [], {}
    for co, rhs, lab in rows0:
        co = dict(co)
        if lab[0] == 'S':
            rows.append((co, rhs, lab, {lab[1]}))
            continue
        key = (frozenset(co.items()), rhs)
        if key in seen:
            rows[seen[key]][3].add(lab[1])
        else:
            seen[key] = len(rows)
            rows.append((co, rhs, lab, {lab[1]}))
    free = set()
    if adjacent:
        types = sorted({t for _, x, y, p in rules for t in [x, y] + p} - {'W'})
        Ls = types + [LEFT]
        Rs = types + ['W']
        srow = {lab[1]: i for i, (co, rhs, lab, nm) in enumerate(rows) if lab[0] == 'S'}
        new = []
        akeys, bkeys = set(), set()

        def add(co, k, v):
            co[k] = co.get(k, 0) + v
            if co[k] == 0:
                del co[k]

        for name, x, y, prods in rules:
            i = srow[name]
            co = rows[i][0]
            seq = list(prods)
            for a, b in zip(seq, seq[1:]):
                add(co, ('g', a, b), 1)
            add(co, ('g', x, y), -1)
            wall = (y == 'W')
            if not prods:
                base = rows[i]
                rows[i] = None
                for L in Ls:
                    for R in Rs:
                        c2 = dict(base[0])
                        add(c2, ('g', L, R), 1)
                        add(c2, ('g', L, x), -1)
                        add(c2, ('g', y, R), -1)
                        new.append((c2, base[1], ('S', name, L, R), {name}))
                continue
            al = ('al', x, seq[0])
            add(co, al, 1)
            akeys.add(al)
            if not wall:
                be = ('be', y, seq[-1])
                add(co, be, 1)
                bkeys.add(be)
        for al in sorted(akeys):
            _, x, p1 = al
            for L in Ls:
                c2 = {}
                add(c2, ('g', L, p1), 1)
                add(c2, ('g', L, x), -1)
                add(c2, al, -1)
                new.append((c2, 0, ('A', al, L), set()))
        for be in sorted(bkeys):
            _, y, pm = be
            for R in Rs:
                c2 = {}
                add(c2, ('g', pm, R), 1)
                add(c2, ('g', y, R), -1)
                add(c2, be, -1)
                new.append((c2, 0, ('B', be, R), set()))
        free = akeys | bkeys
        rows = [r for r in rows if r is not None] + new
    for row in rows:
        for k in row[0]:
            if k not in var:
                var[k] = len(var)
    own = {}
    for i, row in enumerate(rows):
        if row[2][0] == 'S':
            own.setdefault(row[2][1], []).append(i)
    return var, rows, free, own


def solve(var, rows, rhs, free, extra_cols=None):
    """min sum of nonneg weights s.t. rows <= rhs (rhs: list)."""
    I, J, V = [], [], []
    for i, (co, _, lab, _n) in enumerate(rows):
        for k, v in co.items():
            I.append(i); J.append(var[k]); V.append(v)
    nv = len(var)
    A = coo_matrix((V, (I, J)), shape=(len(rows), nv)).tocsr()
    c = np.zeros(nv)
    bounds = []
    for k, j in sorted(var.items(), key=lambda t: t[1]):
        if k in free:
            bounds.append((None, None))
        else:
            bounds.append((0, None))
            c[j] = 1.0
    return linprog(c, A_ub=A, b_ub=np.array(rhs, dtype=float), bounds=bounds, method='highs')


def verify(var, rows, rhs, free, xs):
    """Rationalise the nonneg weights, recompute every free alpha/beta
    exactly as the max its rows need, and check every row exactly."""
    inv = {j: k for k, j in var.items()}
    for mode in [('limit', 10 ** 4), ('grid', 84), ('grid', 2520), ('limit', 10 ** 6)]:
        q = {}
        for k, j in var.items():
            if k in free:
                continue
            v = Fraction(xs[j]).limit_denominator(mode[1]) if mode[0] == 'limit' else \
                Fraction(round(xs[j] * mode[1]), mode[1])
            q[k] = v if v > 0 else Fraction(0)
        need = {}
        for (co, _, lab, _n), r in zip(rows, rhs):
            if lab[0] in ('A', 'B'):
                fk = [k for k in co if k in free][0]
                s = sum(v * q[k] for k, v in co.items() if k not in free)
                need[fk] = max(need.get(fk, s), s)
        for k in free:
            q[k] = need.get(k, Fraction(0))
        bad = None
        for (co, _, lab, _n), r in zip(rows, rhs):
            s = sum(v * q[k] for k, v in co.items())
            if s > r:
                bad = (lab, s, r)
                break
        if bad is None:
            return True, q
    return False, bad


def farkas(var, rows, rhs, free, target_rows):
    """y >= 0 with y A >= 0 on nonneg columns, y A = 0 on free columns,
    sum of y over target_rows = 1, minimising sum y: why no Phi exists."""
    from scipy.sparse import coo_matrix as cm
    nr = len(rows)
    I, J, V = [], [], []
    Ie, Je, Ve = [], [], []
    nonneg = {k: j for k, j in var.items() if k not in free}
    fr = {k: j for k, j in var.items() if k in free}
    ni = {k: t for t, k in enumerate(nonneg)}
    nf = {k: t for t, k in enumerate(fr)}
    for i, (co, _, lab, _n) in enumerate(rows):
        for k, v in co.items():
            if k in free:
                Ie.append(nf[k]); Je.append(i); Ve.append(v)
            else:
                I.append(ni[k]); J.append(i); V.append(-v)
    Aub = cm((V, (I, J)), shape=(len(ni), nr)).tocsr()
    Ie.append(len(nf)); 
    rowsT = list(target_rows)
    Aeq = cm((Ve + [1.0] * len(rowsT), (Ie[:-1] + [len(nf)] * len(rowsT), Je + rowsT)),
             shape=(len(nf) + 1, nr)).tocsr()
    beq = np.zeros(len(nf) + 1)
    beq[-1] = 1.0
    res = linprog(np.ones(nr), A_ub=Aub, b_ub=np.zeros(len(ni)), A_eq=Aeq, b_eq=beq,
                  bounds=[(0, None)] * nr, method='highs')
    return res


if __name__ == '__main__':
    mode = sys.argv[1]
    g1 = '--g1' in sys.argv
    pk = [a for a in sys.argv[2:] if not a.startswith('--')]
    rules, cyc = load(pk, g1)
    names = {r[0] for r in rules}
    missing = [h for h in B_HEADS if h not in names]
    assert not missing, missing
    var, rows, free, own = build(rules, adjacent="--pairs" not in sys.argv)
    print('%d rules (%d in the marked cycle), %d vars, %d rows' % (len(rules), len(cyc), len(var), len(rows)),
          flush=True)
    if mode == 'elastic':
        # every rule strict except the cycles (non-increasing); rules outside
        # T2 may buy slack t_r on all their rows; minimise sum t_r: the
        # rules left with t_r > 0 are what a Phi of this form can't rank
        t2 = {r[0] for r in lexcore.model_rules(pk, lexcore.T2)}
        cand = sorted({r[0] for r in rules} - t2 - cyc)
        ci = {n: i for i, n in enumerate(cand)}
        nv = len(var)
        I, J, V, b = [], [], [], []
        k = 0
        for co, r, lab, nm in rows:
            if lab[0] == 'S':
                n = lab[1]
                rhs = 0 if n in cyc else -1
                reps = [n] if n in ci else [None]
            elif lab[0] in ('A', 'B'):
                rhs, reps = 0, [None]
            else:
                rhs = 0
                reps = sorted(nm) if nm and nm <= set(ci) else [None]
            for n in reps:
                for kk, v in co.items():
                    I.append(k); J.append(var[kk]); V.append(v)
                if n is not None:
                    I.append(k); J.append(nv + ci[n]); V.append(-1.0)
                b.append(rhs)
                k += 1
        A = coo_matrix((V, (I, J)), shape=(k, nv + len(cand))).tocsr()
        c = np.zeros(nv + len(cand))
        bounds = []
        for kk, j in sorted(var.items(), key=lambda t: t[1]):
            if kk in free:
                bounds.append((None, None))
            else:
                bounds.append((0, None))
                c[j] = 1e-6
        c[nv:] = 1.0
        bounds += [(0, None)] * len(cand)
        print('elastic LP: %d rows, %d candidates' % (k, len(cand)), flush=True)
        res = linprog(c, A_ub=A, b_ub=np.array(b, dtype=float), bounds=bounds, method='highs')
        print(res.message)
        if res.status == 0:
            sl = sorted(((res.x[nv + i], n) for n, i in ci.items() if res.x[nv + i] > 1e-7), reverse=True)
            print('blocking set (%d), slack sum %.3f:' % (len(sl), sum(t for t, _ in sl)))
            for t, n in sl:
                print('   t = %8.3f  %s' % (t, n))
    if mode in ('full', 'phi'):
        rhs = []
        for co, r, lab, _n in rows:
            if lab[0] == 'S':
                if mode == 'full':
                    rhs.append(0 if lab[1] in cyc else -1)
                else:
                    rhs.append(-1 if lab[1] in B_HEADS else 0)
            else:
                rhs.append(0)
        res = solve(var, rows, rhs, free)
        print(mode, res.message)
        if res.status == 0:
            ok, q = verify(var, rows, rhs, free, res.x)
            print('exact check:', 'VERIFIED' if ok else 'failed at %s' % (q,))
            if ok:
                top = sorted(((v, k) for k, v in q.items() if k not in free and v), reverse=True)[:40]
                for v, k in top:
                    print('   %-50s %s' % (k, v))
