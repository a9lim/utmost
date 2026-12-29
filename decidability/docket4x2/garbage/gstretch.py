#!/usr/bin/env python3
"""Stretch side automata with weighted garbage features, then sweep + LP levels.

    gstretch.py SPEC [--u U] [--ur UR] [--K K] [--E E] [--closed FILE] [--limit S] [--out FILE]

Side automaton: bdom.block_sides(u, K, E) without the flag -- the half-tape read from its far end
is cut greedily into stretches that are factors of u u u ...; the state keeps the phases of the
current stretch, its length class (exact to E, then mod |u|) and the classes of the K - 1 stretches
before it.  Features (canonical): G = support cells before the K tracked stretches, m_i = whole
periods of stretch i beyond E + 1 + r_i (0 while the length is exact).  So every count "cells
before the last k stretches" (k <= K) is affine in (G, m).
"""
import os, sys, subprocess, tempfile, time, argparse
from collections import deque
D = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
sys.path.insert(0, D + '/decidability/docket4x2')
import lplevels as LPL
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from fractions import Fraction
from math import lcm
U = D + '/target/release/utmost'


def stretch_sides(u, K, E):
    p = len(u); allp = frozenset(range(p))
    def adv(ph, x): return frozenset((o + 1) % p for o in ph if int(u[o]) == x)
    def inc(c): return c + 1 if c <= E else E + 1 + (c - E) % p
    order = [None]; idx = {None: 0}; d = []; i = 0
    while i < len(order):
        st = order[i]
        for x in (0, 1):
            if st is None:
                nxt = None if x == 0 else (adv(allp, x), 1, ('B',) * (K - 1))
            else:
                ph, cur, prev = st
                nph = adv(ph, x)
                if nph: nxt = (nph, inc(cur), prev)
                else: nxt = (adv(allp, x), 1, (prev[1:] + (cur,)) if K > 1 else ())
            if nxt not in idx: idx[nxt] = len(order); order.append(nxt)
            d.append(idx[nxt])
        i += 1
    return order, d


def window_product(states, d, W):
    """Product of a side automaton with the last W cells."""
    s0 = (0, (0,) * W); st = [s0]; ix = {s0: 0}; i = 0
    while i < len(st):
        a, w = st[i]
        for x in (0, 1):
            t = (d[a * 2 + x], (w + (x,))[1:] if W else ())
            if t not in ix: ix[t] = len(st); st.append(t)
        i += 1
    dd = [ix[(d[a * 2 + x], (w + (x,))[1:] if W else ())] for (a, w) in st for x in (0, 1)]
    return st, dd


def stretch_feats(Fe, info, u, K, E, pi, tag):
    """Add G, m1..mK features (names suffixed by tag) to Feats Fe over states with projection pi
    into the stretch automaton's states `info`."""
    p = len(u)
    names = ['G' + tag] + ['m%d%s' % (i, tag) for i in range(1, K + 1)]
    def lenexpr(cls, mname, I):
        if cls == 'B': return {}
        if cls <= E: return {0: cls}
        return {0: E + 1 + (cls - E - 1), I[mname]: p}
    def brk(s, x):
        ph, cur, prev = s
        return not frozenset((o + 1) % p for o in ph if int(u[o]) == x)
    def rule_for(fi):
        def r(a, x, a2, I):
            s = info[pi[a]]
            if s is None:
                return {I[names[fi]]: 1} if x == 0 else {}
            ph, cur, prev = s
            tracked = [cur] + list(reversed(prev))   # index 0 = stretch 1 (current)
            if not brk(s, x):
                if fi == 0: return {I[names[0]]: 1}
                if fi == 1:
                    out = {I[names[1]]: 1}
                    if cur == E + p: out[0] = 1
                    return out
                return {I[names[fi]]: 1}
            # break: oldest tracked (index K-1) leaves into G
            if fi == 0:
                out = {I[names[0]]: 1}
                for k, v in lenexpr(tracked[K - 1], names[K], I).items(): out[k] = out.get(k, 0) + v
                return out
            if fi == 1: return {}
            return {I[names[fi - 1]]: 1}
        return r
    for fi, nm in enumerate(names):
        Fe.add(nm, rule_for(fi))
    return names


def projection(c_kl, c_dl, my_d):
    """Map cert side states to my side states (cert = reachable product of something and mine)."""
    pi = {0: 0}; dq = deque([0])
    while dq:
        a = dq.popleft()
        for x in (0, 1):
            b = c_dl[a * 2 + x]; m = my_d[pi[a] * 2 + x]
            if b in pi:
                assert pi[b] == m, 'cert sides are not a product with mine'
            else:
                pi[b] = m; dq.append(b)
    return [pi[a] for a in range(c_kl)]


def sweep(spec, sides_line, closed=None, limit=60, extra=(), plain=False, exempt=None):
    with tempfile.TemporaryDirectory() as tmp:
        part = os.path.join(tmp, 'partial.txt'); sf = os.path.join(tmp, 'sides.txt')
        open(sf, 'w').write(sides_line + '\n')
        env = dict(os.environ, UTMOST_RANK_PARTIAL=part, UTMOST_RANK_SIDES=sf)
        cmd = [U, 'rank', spec, '--threads', '1', '--time-limit', str(limit)] + ([] if plain else ['--sweep'])
        if closed: cmd += ['--closed', closed]
        if exempt: cmd += ['--exempt', exempt]
        cmd += list(extra)
        r = subprocess.run(cmd, env=env, capture_output=True, text=True)
        if not os.path.exists(part):
            return None, r.stdout + r.stderr
        return LPL.Cert(open(part).read().strip('\n')), r.stdout


def build_level_masked(c, live, FL, FR, allowed, verbose=False, weights=None, tied=False):
    """lplevels.build_level with W restricted to the (i, j) in `allowed` (others fixed 0).
    tied: W[i][j] for (i, j) != (0, 0) shared by every class, W[0][0] per class."""
    n = c.n
    AL = FL.matrices(); AR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    aL = {k: v.T for k, v in AL.items()}; aR = AR
    classes = sorted({t[1] for t in live} | {t[2] for t in live})
    cix = {cl: i for i, cl in enumerate(classes)}
    pairs = sorted(allowed); pix = {pr: i for i, pr in enumerate(pairs)}
    npair = len(pairs)
    if tied:
        nv_w = len(classes) + npair
        def wvar(cl, i, j):
            k = pix.get((i, j))
            if k is None: return None
            return cix[cl] if (i, j) == (0, 0) else len(classes) + k
    else:
        nv_w = len(classes) * npair
        def wvar(cl, i, j):
            k = pix.get((i, j))
            return None if k is None else cix[cl] * npair + k
    rows, cols, vals = [], [], []
    nrow = 0; strict_vars = []
    tlist = list(live)
    for ti, t in enumerate(tlist):
        right, src, dst, near, far = t
        if right:
            b2, x = divmod(far, n); a, w = divmod(near, n)
            P = aR[(b2, x)]; Q = aL[(a, w)]
        else:
            a2, x = divmod(far, n); b, w = divmod(near, n)
            P = aL[(a2, x)]; Q = aR[(b, w)]
        for i in range(dl):
            for j in range(dr):
                coefs = {}
                if right:
                    for k in range(dr):
                        if P[k, j]:
                            v = wvar(src, i, k)
                            if v is not None: coefs[v] = coefs.get(v, 0) + P[k, j]
                    for k in range(dl):
                        if Q[i, k]:
                            v = wvar(dst, k, j)
                            if v is not None: coefs[v] = coefs.get(v, 0) - Q[i, k]
                else:
                    for k in range(dl):
                        if P[i, k]:
                            v = wvar(src, k, j)
                            if v is not None: coefs[v] = coefs.get(v, 0) + P[i, k]
                    for k in range(dr):
                        if Q[k, j]:
                            v = wvar(dst, i, k)
                            if v is not None: coefs[v] = coefs.get(v, 0) - Q[k, j]
                coefs = {v: cf for v, cf in coefs.items() if cf}
                if not coefs and not (i == 0 and j == 0): continue
                for v, cf in coefs.items():
                    rows.append(nrow); cols.append(v); vals.append(float(cf))
                if i == 0 and j == 0: strict_vars.append((ti, nrow))
                nrow += 1
    ns = len(tlist); nvar = nv_w + ns
    for ti, r in strict_vars:
        rows.append(r); cols.append(nv_w + ti); vals.append(-1.0)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(nrow, nvar))
    cobj = np.zeros(nvar); cobj[nv_w:] = -1.0 if weights is None else -np.array(weights, dtype=float)
    lb = np.zeros(nvar); ub = np.full(nvar, np.inf); ub[nv_w:] = 1.0
    res = linprog(cobj, A_ub=-A, b_ub=np.zeros(nrow), bounds=list(zip(lb, ub)), method='highs')
    if res.status != 0:
        if verbose: print('LP status', res.status, res.message)
        return None
    s = res.x[nv_w:]
    strict = [ti for ti in range(ns) if s[ti] > 1e-7]
    if weights is not None and not any(weights[ti] >= 1 for ti in strict): return None
    if verbose: print('  LP: %d of %d live can be strict (%d vars, %d rows)' % (len(strict), ns, nvar, nrow), flush=True)
    if not strict: return None
    lb = np.zeros(nvar); ub = np.full(nvar, np.inf); sset = set(strict)
    for ti in range(ns):
        v = 1.0 if ti in sset else 0.0
        lb[nv_w + ti] = v; ub[nv_w + ti] = v
    cobj = np.zeros(nvar); cobj[:nv_w] = 1.0
    def to_level(xs):
        W = np.zeros((len(classes), dl, dr), dtype=object)
        for cl, ci in cix.items():
            for (i, j), k in pix.items():
                W[ci, i, j] = int(xs[wvar(cl, i, j)])
        sol = list(W.reshape(-1))
        return LPL.make_level(c, FL, FR, aL, aR, classes, cix, dl, dr, sol)
    res = linprog(cobj, A_ub=-A, b_ub=np.zeros(nrow), bounds=list(zip(lb, ub)), method='highs')
    if res.status == 0:
        fr = [Fraction(v).limit_denominator(1000) for v in res.x[:nv_w]]
        den = 1
        for f in fr: den = lcm(den, f.denominator)
        lev = to_level([int(f * den) for f in fr])
        st = [t for t in tlist if LPL.fall(lev, t) == 'S']
        if st and not any(LPL.fall(lev, t) == 'F' for t in tlist):
            return lev, st
        if verbose: print('  rounded LP fails; MILP', flush=True)
    integ = np.zeros(nvar); integ[:nv_w] = 1
    ub2 = ub.copy(); ub2[:nv_w] = 10 ** 6
    res = milp(cobj, constraints=LinearConstraint(A, lb=np.zeros(nrow), ub=np.full(nrow, np.inf)),
               bounds=Bounds(lb, ub2), integrality=integ, options={'time_limit': 120})
    if res.x is None: return None
    lev = to_level([int(round(v)) for v in res.x[:nv_w]])
    st = [t for t in tlist if LPL.fall(lev, t) == 'S']
    if any(LPL.fall(lev, t) == 'F' for t in tlist) or not st: return None
    return lev, st


def additive(FL, FR):
    return {(0, 0)} | {(i, 0) for i in range(1, len(FL.names))} | {(0, j) for j in range(1, len(FR.names))}


def lp_loop(c, live, FL, FR, allowed=None, verbose=True, maxlev=40, tag=''):
    while live and maxlev:
        maxlev -= 1
        al = allowed if allowed is not None else {(i, j) for i in range(len(FL.names)) for j in range(len(FR.names))}
        got = build_level_masked(c, live, FL, FR, al, verbose=False)
        if got is None: break
        lev, st = got; lev = LPL.compress(c, lev)
        before = len(live); live = [t for t in live if LPL.fall(lev, t) != 'S']; c.levels.append(lev)
        if verbose: print('  %slevel %d: d=%d max %d strict %d left %d' % (tag, len(c.levels), lev['d'], max(lev['w']), before - len(live), len(live)), flush=True)
    return live


def samples(k, d, n=2):
    w = {0: ''}; dq = deque([0])
    while dq:
        a = dq.popleft()
        for x in range(n):
            b = d[a * n + x]
            if b not in w: w[b] = w[a] + str(x); dq.append(b)
    return w


def show_live(c, live, lim=40, out=sys.stdout):
    wl = samples(c.kl, c.dl); wr = samples(c.kr, c.dr)
    def cfg(cl):
        a, q, s, b = c.decode(cl)
        return '%s:%s[%d]%s (%d,%d)' % (chr(65 + q), wl.get(a, '?'), s, wr.get(b, '?')[::-1], a, b)
    for t in live[:lim]:
        print('  %s %s -> %s' % ('R' if t[0] else 'L', cfg(t[1]), cfg(t[2])), file=out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spec'); ap.add_argument('--u', default='1'); ap.add_argument('--ur')
    ap.add_argument('--K', type=int, default=2); ap.add_argument('--E', type=int, default=2)
    ap.add_argument('--KR', type=int); ap.add_argument('--ER', type=int)
    ap.add_argument('--W', type=int, default=0); ap.add_argument('--WR', type=int)
    ap.add_argument('--closed'); ap.add_argument('--limit', type=int, default=60)
    ap.add_argument('--out'); ap.add_argument('--plain', action='store_true')
    ap.add_argument('--full', action='store_true', help='full W, not additive')
    ap.add_argument('--std', default='', help='std feats added to the garbage features')
    ap.add_argument('--show', type=int, default=0)
    a = ap.parse_args()
    ur = a.ur or a.u; KR = a.KR or a.K; ER = a.ER if a.ER is not None else a.E
    WR = a.WR if a.WR is not None else a.W
    t0 = time.time()
    infoL, dL0 = stretch_sides(a.u, a.K, a.E); infoR, dR0 = stretch_sides(ur, KR, ER)
    stL, dL = window_product(list(range(len(infoL))), dL0, a.W)
    stR, dR = window_product(list(range(len(infoR))), dR0, WR)
    line = '%d\t%d\t%s\t%s' % (len(stL), len(stR), ','.join(map(str, dL)), ','.join(map(str, dR)))
    c, out = sweep(a.spec, line, a.closed, a.limit, plain=a.plain)
    if c is None:
        print('no partial:', out[-1500:]); sys.exit(1)
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    print('%s u=%s/%s K=%d/%d E=%d/%d W=%d/%d: my sides %dx%d, cert %dx%d, %d transitions, %d sweep levels, %d left (%.0fs)' % (
        a.spec, a.u, ur, a.K, KR, a.E, ER, a.W, WR, len(stL), len(stR), c.kl, c.kr, len(trans), len(c.levels), len(live), time.time() - t0), flush=True)
    if live:
        piL0 = projection(c.kl, c.dl, dL); piR0 = projection(c.kr, c.dr, dR)
        piL = [stL[s][0] for s in piL0]; piR = [stR[s][0] for s in piR0]
        std = set(x for x in a.std.split(',') if x)
        FL = LPL.std_feats(c.kl, c.n, c.dl, std) if std else LPL.Feats(c.kl, c.n, c.dl)
        FR = LPL.std_feats(c.kr, c.n, c.dr, std) if std else LPL.Feats(c.kr, c.n, c.dr)
        stretch_feats(FL, infoL, a.u, a.K, a.E, piL, 'L')
        stretch_feats(FR, infoR, ur, KR, ER, piR, 'R')
        allowed = None if a.full else additive(FL, FR)
        live = lp_loop(c, live, FL, FR, allowed)
        print(' after garbage LP: %d left (%.0fs)' % (len(live), time.time() - t0), flush=True)
        if live:
            F2L = LPL.std_feats(c.kl, c.n, c.dl, {'ones', 'states'}); F2R = LPL.std_feats(c.kr, c.n, c.dr, {'ones', 'states'})
            live = lp_loop(c, live, F2L, F2R, additive(F2L, F2R), tag='std ')
            print(' after std LP: %d left (%.0fs)' % (len(live), time.time() - t0), flush=True)
        if live and a.show:
            show_live(c, live, a.show)
    if not live and LPL.check(c, trans):
        print('RANK %d levels (%.0fs)' % (len(c.levels), time.time() - t0))
        if a.out: open(a.out, 'a').write(c.line() + '\n')


if __name__ == '__main__':
    main()
