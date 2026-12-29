"""The pipeline of `../h5counter.py`, for any machine and with a closed set given as patterns.

A parse is a pair of side automata written by hand (each a list `d[a*2+x]`, state 0 fixed on
blanks) with feature rules over them (`rules(F)` adding named features to an `lplevels.Feats`).
`run()` takes the product of each parse with a window of the last W cells, hands it to
`utmost rank --sweep` as UTMOST_RANK_SIDES (the rank tool refines it by the closed set's own
side automata), reads back the partial certificate, maps each of its side states to the parse
state it refines (by a word reaching it), and then adds levels by `lplevels.py`'s LP over the
parse features (mapped) and the standard ones.
"""
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import lplevels as LPL  # noqa: E402

U = os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost')


def product(d, W):
    """The parse times a window of the last W cells read; BFS order from the blank state."""
    s0 = (0, (0,) * W)
    states = [s0]
    idx = {s0: 0}
    i = 0
    while i < len(states):
        a, win = states[i]
        for x in (0, 1):
            t = (d[a * 2 + x], (win + (x,))[1:] if W else ())
            if t not in idx:
                idx[t] = len(states)
                states.append(t)
        i += 1
    trans = [idx[(d[a * 2 + x], (win + (x,))[1:] if W else ())] for (a, win) in states for x in (0, 1)]
    return states, trans


def words(k, d):
    """A shortest word reaching each state of an automaton (BFS), as a list of symbols."""
    w = {0: []}
    order = [0]
    i = 0
    while i < len(order):
        a = order[i]
        for x in (0, 1):
            b = d[a * 2 + x]
            if b not in w:
                w[b] = w[a] + [x]
                order.append(b)
        i += 1
    return [w.get(a) for a in range(k)]


def follow(d, word):
    a = 0
    for x in word:
        a = d[a * 2 + x]
    return a


def mapped(k, d, pi, rules, which):
    """Features over the certificate's side automaton (k states, transitions d): the parse's
    features read through pi (certificate state -> parse state), plus std_feats(which)."""
    F = LPL.Feats(k, 2, d) if not which else LPL.std_feats(k, 2, d, which)
    base = LPL.Feats(max(pi) + 1, 2, None)
    rules(base)
    for nm, rule in zip(base.names[1:], base.rules):
        F.add(nm, lambda a, x, a2, I, rule=rule: rule(pi[a], x, pi[a2], I))
    return Canon(F)


def sweep(spec, closed, kl, dl, kr, dr, seconds=600, extra=()):
    with tempfile.TemporaryDirectory() as tmp:
        sides = os.path.join(tmp, 'sides.txt')
        part = os.path.join(tmp, 'partial.txt')
        open(sides, 'w').write('%d\t%d\t%s\t%s\n' % (kl, kr, ','.join(map(str, dl)), ','.join(map(str, dr))))
        env = dict(os.environ, UTMOST_RANK_SIDES=sides, UTMOST_RANK_PARTIAL=part)
        args = [U, 'rank', spec, '--sweep', '--threads', '1', '--time-limit', str(seconds)]
        if closed:
            args += ['--closed', '@' + closed]
        r = subprocess.run(args + list(extra), env=env, capture_output=True, text=True)
        if not os.path.exists(part):
            sys.exit('no partial certificate:\n' + r.stdout + r.stderr)
        return LPL.Cert(open(part).read().strip('\n').split('\n')[-1]), r.stdout + r.stderr


def frontier_level(c):
    """`rank::frontier_level` in Python: (1, seen, ext) a side; strict on every sweep_ok transition."""
    import numpy as np
    m1 = [1, 0, 0, 1, 0, 0, 1, 0, 1]
    m0 = [1, 0, 0, 0, 1, 0, 0, 1, 1]
    tr = lambda a: [a[j * 3 + i] for i in range(3) for j in range(3)]
    d, n = 3, c.n
    al = [0] * (c.kl * n * 9)
    ar = [0] * (c.kr * n * 9)
    for b in range(c.kr):
        for x in range(n):
            ar[(b * n + x) * 9:(b * n + x) * 9 + 9] = m0 if (x == 0 and b == 0) else m1
    for a in range(c.kl):
        for x in range(n):
            al[(a * n + x) * 9:(a * n + x) * 9 + 9] = tr(m0) if (x == 0 and a == 0) else tr(m1)
    w = [0] * (c.ncls * 9)
    for cl in range(c.ncls):
        a, q, s, b = c.decode(cl)
        act = c.T[(q, s)]
        if act is None:
            continue
        off = cl * 9
        if act[1]:
            w[off:off + 3] = [0, 1, 1] if (s == 0 and b == 0) else [1, 0, 1]
        else:
            col = [0, 1, 1] if (s == 0 and a == 0) else [1, 0, 1]
            for i in range(3):
                w[off + i * 3] = col[i]
    return dict(d=3, l0=[1, 0, 0], r0=[1, 0, 0], al=al, ar=ar, w=w)


def sweep_ok(c, t):
    right, src, dst = t[0], t[1], t[2]
    a, q, s, b = c.decode(src)
    a2, q2, x, b2 = c.decode(dst)
    act = c.T[(q2, x)]
    same = True if act is None else (act[1] == right)
    frontier = s == 0 and (b == 0 if right else a == 0)
    return same and not frontier


def live_of(c):
    trans = c.transitions()
    return trans, [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]


def easy(c, FL, FR, live, verbose=True, max_levels=80):
    while live and len(c.levels) < max_levels:
        got = LPL.build_level(c, live, FL, FR, verbose=False)
        if got is None:
            break
        lev, st = got
        lev = LPL.compress(c, lev)
        before = len(live)
        live = [t for t in live if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        if verbose:
            print('  level %d: d=%d max %d strict %d left %d' % (len(c.levels), lev['d'], max(lev['w']),
                                                                 before - len(live), len(live)), flush=True)
    return live


def show(c, t, wl, wr):
    """A transition with example half-tapes (the shortest words to its side states)."""
    a, q, s, b = c.decode(t[1])
    a2, q2, s2, b2 = c.decode(t[2])
    return '%s %s:%s[%d]%s -> %s:%s[%d]%s' % ('R' if t[0] else 'L', chr(65 + q), ''.join(map(str, wl[a])), s,
                                              ''.join(map(str, reversed(wr[b]))), chr(65 + q2),
                                              ''.join(map(str, wl[a2])), s2, ''.join(map(str, reversed(wr[b2]))))


def run(spec, closed, left, right, lrules, rrules, wl=2, wr=3, seconds=600, stages=(set(), {'ones'}),
        out=None, extra=(), verbose=True):
    """left, right: (k, d) of the parses. Returns (cert, live)."""
    L, pdl = product(left[1], wl)
    R, pdr = product(right[1], wr)
    c, log = sweep(spec, closed, len(L), pdl, len(R), pdr, seconds, extra)
    trans, live = live_of(c)
    if verbose:
        print('%s: %d x %d sides (parse %d x %d), %d sweep levels, %d of %d transitions live' % (
            spec, c.kl, c.kr, left[0], right[0], len(c.levels), len(live), len(trans)), flush=True)
    wL = words(c.kl, c.dl)
    wR = words(c.kr, c.dr)
    piL = [follow(left[1], w) for w in wL]
    piR = [follow(right[1], w) for w in wR]
    for which in stages:
        if live:
            live = easy(c, mapped(c.kl, c.dl, piL, lrules, which), mapped(c.kr, c.dr, piR, rrules, which), live,
                        verbose)
    ok = not live and LPL.check(c, trans)
    if ok and out:
        open(out, 'a').write(c.line() + '\n')
        print('rank of %d levels appended to %s' % (len(c.levels), out))
    c.wl, c.wr, c.piL, c.piR = wL, wR, piL, piR
    return c, live


# ---------------------------------------------------------------- a faster LP, strict only where needed

def _kron_tables(FL, FR):
    import numpy as np
    import scipy.sparse as sp
    AL = FL.matrices()
    AR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    aL = {k: np.array(v.T, dtype=float) for k, v in AL.items()}   # left row update
    aR = {k: np.array(v, dtype=float) for k, v in AR.items()}     # right column update
    Il, Ir = sp.identity(dl, format='csr'), sp.identity(dr, format='csr')
    KX_R = {k: sp.kron(Il, sp.csr_matrix(P.T), format='csr') for k, P in aR.items()}   # W . P
    KY_R = {k: sp.kron(sp.csr_matrix(Q), Ir, format='csr') for k, Q in aL.items()}     # Q . W
    KX_L = {k: sp.kron(sp.csr_matrix(P), Ir, format='csr') for k, P in aL.items()}     # P . W
    KY_L = {k: sp.kron(Il, sp.csr_matrix(Q.T), format='csr') for k, Q in aR.items()}   # W . Q
    return AL, AR, dl, dr, KX_R, KY_R, KX_L, KY_L


def lp_level(c, live, need, FL, FR, verbose=True, time_limit=None):
    """A level over FL, FR weak on every live transition and strict on as many of `need` (a set) as
    possible. Returns (level, strict transitions) or None."""
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import linprog
    from fractions import Fraction
    from math import lcm
    n = c.n
    AL, AR, dl, dr, KX_R, KY_R, KX_L, KY_L = _kron_tables(FL, FR)
    D = dl * dr
    classes = sorted({t[1] for t in live} | {t[2] for t in live})
    cix = {cl: i for i, cl in enumerate(classes)}
    nw = len(classes) * D
    tl = list(live)
    nl = [i for i, t in enumerate(tl) if t in need]
    sidx = {ti: k for k, ti in enumerate(nl)}
    blocks_r, blocks_c, blocks_v = [], [], []
    row0 = 0
    strict_rows = []
    for ti, t in enumerate(tl):
        right, src, dst, near, far = t
        if right:
            X = KX_R[divmod(far, n)]
            Y = KY_R[divmod(near, n)]
        else:
            X = KX_L[divmod(far, n)]
            Y = KY_L[divmod(near, n)]
        Xc = X.tocoo()
        Yc = Y.tocoo()
        blocks_r += [Xc.row + row0, Yc.row + row0]
        blocks_c += [Xc.col + cix[src] * D, Yc.col + cix[dst] * D]
        blocks_v += [Xc.data, -Yc.data]
        if ti in sidx:
            strict_rows.append((row0, sidx[ti]))
        row0 += D
    ns = len(nl)
    for r, k in strict_rows:
        blocks_r.append(np.array([r]))
        blocks_c.append(np.array([nw + k]))
        blocks_v.append(np.array([-1.0]))
    A = sp.csr_matrix((np.concatenate(blocks_v), (np.concatenate(blocks_r), np.concatenate(blocks_c))),
                      shape=(row0, nw + ns))
    # drop empty rows
    nz = np.diff(A.indptr) > 0
    A = A[nz]
    nvar = nw + ns
    if ns == 0:
        return None
    cobj = np.zeros(nvar)
    cobj[nw:] = -1.0
    bounds = [(0, None)] * nw + [(0, 1)] * ns
    opts = {'time_limit': time_limit} if time_limit else {}
    res = linprog(cobj, A_ub=-A, b_ub=np.zeros(A.shape[0]), bounds=bounds, method='highs', options=opts)
    if res.status != 0:
        if verbose:
            print('  LP status', res.status, res.message, flush=True)
        return None
    s = res.x[nw:]
    strict = [k for k in range(ns) if s[k] > 1e-7]
    if verbose:
        print('  LP: %d of %d needed can be strict (%d vars, %d rows)' % (len(strict), ns, nvar, A.shape[0]),
              flush=True)
    if not strict:
        return None
    sset = set(strict)
    bounds2 = [(0, None)] * nw + [((1.0, 1.0) if k in sset else (0.0, 0.0)) for k in range(ns)]
    cobj2 = np.zeros(nvar)
    cobj2[:nw] = 1.0
    res = linprog(cobj2, A_ub=-A, b_ub=np.zeros(A.shape[0]), bounds=bounds2, method='highs', options=opts)
    if res.status != 0:
        return None
    fr = [Fraction(v).limit_denominator(1000) for v in res.x[:nw]]
    den = 1
    for f in fr:
        den = lcm(den, f.denominator)
    sol = [int(f * den) for f in fr]
    aL = {k: v.T for k, v in AL.items()}
    lev = LPL.make_level(c, FL, FR, aL, AR, classes, cix, dl, dr, sol)
    bad = [t for t in tl if LPL.fall(lev, t) == 'F']
    st = [t for t in tl if LPL.fall(lev, t) == 'S']
    if bad or not st:
        if verbose:
            print('  rounded level fails on %d (strict %d)' % (len(bad), len(st)), flush=True)
        return None
    return LPL.compress(c, lev), st


def finish(c, FL, FR, live, need, verbose=True, max_levels=200):
    """LP levels until no needed transition is left; then the frontier level, if that closes it."""
    while any(t in need for t in live) and len(c.levels) < max_levels:
        got = lp_level(c, live, need, FL, FR, verbose)
        if got is None:
            break
        lev, st = got
        sset = set(st)
        live = [t for t in live if t not in sset]
        c.levels.append(lev)
        if verbose:
            print('  level %d: d=%d max %d strict %d, live %d, needed %d' % (
                len(c.levels), lev['d'], max(lev['w']), len(sset), len(live), sum(t in need for t in live)),
                flush=True)
    return live


def close(c, trans, live, need):
    """Append the frontier level if no needed transition is left; True if the rank checks."""
    if any(t in need for t in live):
        return False
    c.levels.append(frontier_level(c))
    return LPL.check(c, trans)


def run2(spec, closed, left, right, lrules, rrules, wl=2, wr=3, seconds=600, stages=(set(), {'ones'}),
         out=None, extra=(), verbose=True, cache=None):
    """As run(), with the LP strict only where the sweep needs it and the frontier level last. The
    sweep's partial certificate is kept in `cache` (a path) and reused if it is there."""
    L, pdl = product(left[1], wl)
    R, pdr = product(right[1], wr)
    if cache and os.path.exists(cache):
        c = LPL.Cert(open(cache).read().strip('\n').split('\n')[-1])
    else:
        c, log = sweep(spec, closed, len(L), pdl, len(R), pdr, seconds, extra)
        if cache:
            open(cache, 'w').write(c.line() + '\n')
    trans, live = live_of(c)
    need = {t for t in trans if not sweep_ok(c, t)}
    if verbose:
        print('%s: %d x %d sides (parse %d x %d), %d sweep levels, %d live, %d needed, of %d' % (
            spec, c.kl, c.kr, left[0], right[0], len(c.levels), len(live), sum(t in need for t in live),
            len(trans)), flush=True)
    wL = words(c.kl, c.dl)
    wR = words(c.kr, c.dr)
    piL = [follow(left[1], w) for w in wL]
    piR = [follow(right[1], w) for w in wR]
    c.wl, c.wr, c.piL, c.piR = wL, wR, piL, piR
    for which in stages:
        if any(t in need for t in live):
            live = finish(c, mapped(c.kl, c.dl, piL, lrules, which), mapped(c.kr, c.dr, piR, rrules, which),
                          live, need, verbose)
    ok = close(c, trans, live, need)
    if ok and out:
        open(out, 'a').write(c.line() + '\n')
        print('rank of %d levels appended to %s' % (len(c.levels), out))
    return c, [t for t in live if t in need], ok


def slack_diag(c, live, targets, FL, FR, top=40):
    """Which live transitions stop a level over FL, FR that is strict (by 1) on every target: an LP
    with a slack on every entry of every live transition, the total slack minimised. Prints the
    transitions with slack, most first; returns them."""
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import linprog
    n = c.n
    AL, AR, dl, dr, KX_R, KY_R, KX_L, KY_L = _kron_tables(FL, FR)
    D = dl * dr
    classes = sorted({t[1] for t in live} | {t[2] for t in live})
    cix = {cl: i for i, cl in enumerate(classes)}
    nw = len(classes) * D
    tl = list(live)
    rows, cols, vals = [], [], []
    rhs = []
    row0 = 0
    for ti, t in enumerate(tl):
        right, src, dst, near, far = t
        if right:
            X, Y = KX_R[divmod(far, n)], KY_R[divmod(near, n)]
        else:
            X, Y = KX_L[divmod(far, n)], KY_L[divmod(near, n)]
        Xc, Yc = X.tocoo(), Y.tocoo()
        rows += [Xc.row + row0, Yc.row + row0, np.arange(D) + row0]
        cols += [Xc.col + cix[src] * D, Yc.col + cix[dst] * D, nw + ti * D + np.arange(D)]
        vals += [Xc.data, -Yc.data, np.ones(D)]
        r = np.zeros(D)
        if t in targets:
            r[0] = 1.0
        rhs.append(r)
        row0 += D
    nvar = nw + len(tl) * D
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(row0, nvar))
    b = np.concatenate(rhs)
    cobj = np.zeros(nvar)
    cobj[nw:] = 1.0
    res = linprog(cobj, A_ub=-A, b_ub=-b, bounds=[(0, None)] * nvar, method='highs')
    print('slack LP status %d, total slack %.4g' % (res.status, res.fun if res.status == 0 else -1))
    if res.status != 0:
        return []
    sl = res.x[nw:].reshape(len(tl), D).sum(axis=1)
    order = sorted(range(len(tl)), key=lambda i: -sl[i])
    out = [(sl[i], tl[i]) for i in order if sl[i] > 1e-7]
    for v, t in out[:top]:
        print('  %.3g %s %s' % (v, 'T' if t in targets else ' ', show(c, t, c.wl, c.wr)))
    return out


def lift(fine, coarse, levels):
    """Levels over `coarse`'s side automata read over `fine`'s, which refine them (each fine state
    projects to the coarse state a word reaching it reaches)."""
    pl = [follow(coarse.dl, w) for w in words(fine.kl, fine.dl)]
    pr = [follow(coarse.dr, w) for w in words(fine.kr, fine.dr)]
    n = fine.n
    out = []
    for L in levels:
        d = L['d']
        al = [0] * (fine.kl * n * d * d)
        ar = [0] * (fine.kr * n * d * d)
        for a in range(fine.kl):
            for x in range(n):
                src = (pl[a] * n + x) * d * d
                al[(a * n + x) * d * d:(a * n + x + 1) * d * d] = L['al'][src:src + d * d]
        for b in range(fine.kr):
            for x in range(n):
                src = (pr[b] * n + x) * d * d
                ar[(b * n + x) * d * d:(b * n + x + 1) * d * d] = L['ar'][src:src + d * d]
        w = [0] * (fine.ncls * d * d)
        for cl in range(fine.ncls):
            a, q, s, b = fine.decode(cl)
            src = coarse.cls(pl[a], q, s, pr[b]) * d * d
            w[cl * d * d:(cl + 1) * d * d] = L['w'][src:src + d * d]
        out.append(dict(d=d, l0=list(L['l0']), r0=list(L['r0']), al=al, ar=ar, w=w))
    return out


class Canon:
    """Feats with every term that reads a coordinate identically 0 in the source state dropped
    (support propagation from the blank state over the side automaton), so that no coefficient
    sits on a coordinate that is 0 there (Rank.check compares coefficients)."""

    def __init__(self, F):
        self.F = F
        self.names = F.names
        self.k, self.n, self.d = F.k, F.n, F.d

    def matrices(self):
        M = self.F.matrices()
        D = len(self.names)
        k, n, d = self.k, self.n, self.d
        sup = [set() for _ in range(k)]
        sup[0] = {0}
        reach = {0}
        changed = True
        while changed:
            changed = False
            for a in list(reach):
                for x in range(n):
                    a2 = d[a * n + x]
                    C = M[(a, x)]
                    new = {f for f in range(D) if any(C[f, g] for g in sup[a])}
                    if a2 not in reach:
                        reach.add(a2)
                        changed = True
                    if not new <= sup[a2]:
                        sup[a2] |= new
                        changed = True
        out = {}
        for (a, x), C in M.items():
            C = C.copy()
            for g in range(D):
                if g not in sup[a]:
                    C[:, g] = 0
            C[0, 0] = 1
            out[(a, x)] = C
        self.support = sup
        return out
