#!/usr/bin/env python3
"""A garbage level for a frontier-exempt rank (decidability/targets/4x2-garbage.md).

    garbage.py SPEC FRONTIER [--u U] [--ur UR] [--K K] [--KR KR] [--W W] [--WR WR]
               [--closed FILE] [--limit S] [--out FILE]

Side automata: the half-tape, read from its far end, cut greedily into stretches that are
factors of u u u ... (bdom.block_sides' cut); the state keeps the current stretch's phases and
whether it is longer than one cell, times a window of the last W cells. Features per side:
S = support cells before the K tracked stretches, X1 = length of the current stretch - 1, and
L2 .. LK the lengths of the K - 1 before it. Every count "cells before the last k stretches"
is a nonnegative combination of them.

1. Phi: an LP level over my sides alone (no closed set), weak on every class transition, strict
   on as many as it can, additive (each W entry pairs one side's feature with the other's
   constant).
2. The exempt rank: utmost rank --sweep --exempt FRONTIER over the product with my sides,
   written out through UTMOST_RANK_EXEMPT_OUT.
3. Phi lifted to that product; the frontier transitions (into or out of the exempt classes) must
   lie on no cycle of Phi-weak live transitions; then h = the most frontier transitions on a
   Phi-weak path is a class-constant level, and [Phi, h, exempt levels] is an ordinary rank.
"""
import os, sys, subprocess, tempfile, time, argparse
from collections import deque, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gstretch as GS
LPL = GS.LPL
U = GS.U


def blocks_adv(u):
    """u: one block or several joined by ','. Phases are (block, offset)."""
    bl = u.split(',')
    allp = frozenset((i, o) for i, b in enumerate(bl) for o in range(len(b)))
    def adv(ph, x): return frozenset((i, (o + 1) % len(bl[i])) for (i, o) in ph if int(bl[i][o]) == x)
    return allp, adv


def sides2(u, W):
    """(stretch state info list, transitions) for phases x long-flag, times a window of W cells."""
    allp, adv = blocks_adv(u)
    order = [None]; idx = {None: 0}; d = []; i = 0
    while i < len(order):
        st = order[i]
        for x in (0, 1):
            if st is None: nxt = None if x == 0 else (adv(allp, x), False)
            else:
                ph, lg = st; nph = adv(ph, x)
                nxt = (nph, True) if nph else (adv(allp, x), False)
            if nxt not in idx: idx[nxt] = len(order); order.append(nxt)
            d.append(idx[nxt])
        i += 1
    st, dd = GS.window_product(None, d, W)
    return order, d, st, dd


def feats2(Fe, info, u, K, pi, tag):
    allp, adv = blocks_adv(u)
    names = ['S' + tag, 'X1' + tag] + ['L%d%s' % (i, tag) for i in range(2, K + 1)]
    def brk(ph, x): return not adv(ph, x)
    def rule(fi):
        def r(a, x, a2, I):
            s = info[pi[a]]
            nm = names[fi]
            if s is None:
                return {I[nm]: 1} if x == 0 else {}
            ph, lg = s
            if not brk(ph, x):
                if fi == 1: return {I[nm]: 1, 0: 1} if lg else {0: 1}
                return {I[nm]: 1}
            L1 = {I[names[1]]: 1, 0: 1} if lg else {0: 1}
            if fi == 0:
                out = {I[names[0]]: 1}
                add = {I[names[K]]: 1} if K >= 2 else L1
                for k, v in add.items(): out[k] = out.get(k, 0) + v
                return out
            if fi == 1: return {}
            if fi == 2: return dict(L1)
            return {I[names[fi - 1]]: 1}
        return r
    for fi, nm in enumerate(names): Fe.add(nm, rule(fi))
    return names


def phi_over_mine(spec, u, ur, K, KR, W, WR, verbose=True, levels=1):
    infoL, d0L, stL, dL = sides2(u, W); infoR, d0R, stR, dR = sides2(ur, WR)
    line = '\t'.join([spec, str(len(stL)), str(len(stR)), ','.join(map(str, dL)), ','.join(map(str, dR)), '0x0', ''])
    c = LPL.Cert(line)
    trans = c.transitions()
    piL = [s[0] for s in stL]; piR = [s[0] for s in stR]
    FL = LPL.Feats(c.kl, c.n, c.dl); FR = LPL.Feats(c.kr, c.n, c.dr)
    feats2(FL, infoL, u, K, piL, 'L'); feats2(FR, infoR, ur, KR, piR, 'R')
    live = list(trans)
    if verbose: print('my sides %dx%d, %d transitions' % (c.kl, c.kr, len(trans)), flush=True)
    got = GS.build_level_masked(c, live, FL, FR, GS.additive(FL, FR), verbose=verbose)
    if got is None: return None, (stL, dL, stR, dR), c
    lev, st = got
    return lev, (stL, dL, stR, dR), c


def exempt_cert(spec, frontier, sides_line, closed=None, limit=60, plain=False, extra=()):
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, 'ex.txt'); sf = os.path.join(tmp, 'sides.txt')
        open(sf, 'w').write(sides_line + '\n')
        env = dict(os.environ, UTMOST_RANK_EXEMPT_OUT=out, UTMOST_RANK_SIDES=sf)
        cmd = [U, 'rank', spec, '--threads', '1', '--time-limit', str(limit)] + sum([['--exempt', f] for f in frontier.split(';')], []) + ([] if plain else ['--sweep'])
        if closed: cmd += ['--closed', closed]
        cmd += list(extra)
        r = subprocess.run(cmd, env=env, capture_output=True, text=True)
        if not os.path.exists(out): return None, None, False, r.stdout + r.stderr
        f = open(out).read().strip('\n').split('\t')
        c = LPL.Cert('\t'.join(f[:7]))
        v = int(f[7], 16); ex = [(v >> i) & 1 == 1 for i in range(c.ncls)]
        return c, ex, f[8] == 'true', r.stdout


def lift(c, lev, piL, piR, kl0, kr0):
    """A level over sides (kl0, kr0) lifted to cert c's sides by projections piL, piR."""
    d, n, m = lev['d'], c.n, c.m
    al = []
    for a in range(c.kl):
        for x in range(n):
            base = (piL[a] * n + x) * d * d; al += lev['al'][base:base + d * d]
    ar = []
    for b in range(c.kr):
        for x in range(n):
            base = (piR[b] * n + x) * d * d; ar += lev['ar'][base:base + d * d]
    w = []
    for cl in range(c.ncls):
        a, q, s, b = c.decode(cl)
        cl0 = ((piL[a] * m + q) * n + s) * kr0 + piR[b]
        w += lev['w'][cl0 * d * d:(cl0 + 1) * d * d]
    return dict(d=d, l0=lev['l0'], r0=lev['r0'], al=al, ar=ar, w=w)


def scc(nodes, edges):
    """Tarjan, iterative. edges: dict node -> list of nodes. Returns comp id per node."""
    index = {}; low = {}; onst = set(); st = []; comp = {}; ctr = [0]; ncomp = [0]
    for v0 in nodes:
        if v0 in index: continue
        work = [(v0, iter(edges.get(v0, ())))]
        index[v0] = low[v0] = ctr[0]; ctr[0] += 1; st.append(v0); onst.add(v0)
        while work:
            v, it = work[-1]
            adv = False
            for w in it:
                if w not in index:
                    index[w] = low[w] = ctr[0]; ctr[0] += 1; st.append(w); onst.add(w)
                    work.append((w, iter(edges.get(w, ())))); adv = True; break
                elif w in onst:
                    low[v] = min(low[v], index[w])
            if adv: continue
            work.pop()
            if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                while True:
                    w = st.pop(); onst.discard(w); comp[w] = ncomp[0]
                    if w == v: break
                ncomp[0] += 1
    return comp


def h_level(c, live, phi, ex):
    """The class-constant level h, or the frontier transitions on Phi-weak cycles."""
    weak = [t for t in live if LPL.fall(phi, t) == 'W']
    edges = defaultdict(list); nodes = set()
    for t in weak: edges[t[1]].append(t[2]); nodes.add(t[1]); nodes.add(t[2])
    comp = scc(sorted(nodes), edges)
    front = [t for t in weak if ex[t[1]] or ex[t[2]]]
    bad = [t for t in front if comp[t[1]] == comp[t[2]]]
    if bad: return None, bad, weak
    # longest path counting frontier edges over the condensation (a DAG)
    cedges = defaultdict(set)
    for t in weak:
        a, b = comp[t[1]], comp[t[2]]
        if a != b: cedges[a].add((b, 1 if (ex[t[1]] or ex[t[2]]) else 0))
    memo = {}
    def H(x):
        stack = [(x, False)]
        while stack:
            y, done = stack.pop()
            if y in memo: continue
            if done:
                memo[y] = max([wt + memo[z] for z, wt in cedges[y]] or [0]); continue
            stack.append((y, True))
            for z, wt in cedges[y]:
                if z not in memo: stack.append((z, False))
        return memo[x]
    hv = [0] * c.ncls
    for cl in nodes: hv[cl] = H(comp[cl])
    n = c.n
    lev = dict(d=1, l0=[1], r0=[1], al=[1] * (c.kl * n), ar=[1] * (c.kr * n), w=hv)
    return lev, [], weak



def gap_sides(T, W):
    """Run-length class of the current zero run: None (blank sea), 0..T-1 exact, T meaning >= T."""
    order = [None]; idx = {None: 0}; d = []; i = 0
    while i < len(order):
        st = order[i]
        for x in (0, 1):
            if st is None: nxt = None if x == 0 else 0
            else: nxt = 0 if x == 1 else min(st + 1, T)
            if nxt not in idx: idx[nxt] = len(order); order.append(nxt)
            d.append(idx[nxt])
        i += 1
    st, dd = GS.window_product(None, d, W)
    return order, d, st, dd


def gap_feats(Fe, info, T, pi, tag):
    """Z = zeros in closed runs of length >= T, Zc = current run's length - T + 1 when >= T."""
    names = ['Z' + tag, 'Zc' + tag]
    def rz(a, x, a2, I):
        s = info[pi[a]]
        if s is None or x == 0 or s < T: return {I[names[0]]: 1}
        return {I[names[0]]: 1, I[names[1]]: 1, 0: T - 1}
    def rzc(a, x, a2, I):
        s = info[pi[a]]
        if s is None or x == 1: return {}
        if s >= T: return {I[names[1]]: 1, 0: 1}
        return {0: 1} if s + 1 == T else {}
    Fe.add(names[0], rz); Fe.add(names[1], rzc)
    return names

def my_cert(spec, stL, dL, stR, dR):
    line = '\t'.join([spec, str(len(stL)), str(len(stR)), ','.join(map(str, dL)), ','.join(map(str, dR)), '0x0', ''])
    return LPL.Cert(line)


def project(c, c0, piL, piR, t):
    right, src, dst, near, far = t
    n = c.n
    def pc(cl):
        a, q, s, b = c.decode(cl); return c0.cls(piL[a], q, s, piR[b])
    if right:
        a, w = divmod(near, n); b2, x = divmod(far, n)
        return (True, pc(src), pc(dst), piL[a] * n + w, piR[b2] * n + x)
    b, w = divmod(near, n); a2, x = divmod(far, n)
    return (False, pc(src), pc(dst), piR[b] * n + w, piL[a2] * n + x)


def bad_sccs(R, ex):
    edges = defaultdict(list); nodes = set()
    for t in R: edges[t[1]].append(t[2]); nodes.add(t[1]); nodes.add(t[2])
    comp = scc(sorted(nodes), edges)
    bad = [t for t in R if (ex[t[1]] or ex[t[2]]) and comp[t[1]] == comp[t[2]]]
    bc = {comp[t[1]] for t in bad}
    inside = [t for t in R if comp[t[1]] == comp[t[2]] and comp[t[1]] in bc]
    return bad, inside


def show_cycle(c, R, t):
    """A shortest cycle through transition t in the graph R."""
    adj = defaultdict(list)
    for e in R: adj[e[1]].append(e)
    prev = {t[2]: None}; dq = deque([t[2]])
    while dq:
        v = dq.popleft()
        if v == t[1]: break
        for e in adj[v]:
            if e[2] not in prev: prev[e[2]] = e; dq.append(e[2])
    path = []; v = t[1]
    while prev.get(v) is not None:
        e = prev[v]; path.append(e); v = e[1]
    path = [t] + path[::-1]
    print(' a cycle of %d transitions:' % len(path))
    GS.show_live(c, path, 200)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spec'); ap.add_argument('frontier')
    ap.add_argument('--u', default='1'); ap.add_argument('--ur')
    ap.add_argument('--K', type=int, default=3); ap.add_argument('--KR', type=int)
    ap.add_argument('--W', type=int, default=2); ap.add_argument('--WR', type=int)
    ap.add_argument('--closed'); ap.add_argument('--limit', type=int, default=60)
    ap.add_argument('--plain', action='store_true'); ap.add_argument('--out')
    ap.add_argument('--show', type=int, default=20); ap.add_argument('--maxphi', type=int, default=8)
    ap.add_argument('--full', action='store_true')
    ap.add_argument('--gap', type=int, default=0, help='gap features with threshold T in place of stretches')
    a = ap.parse_args()
    ur = a.ur or a.u; KR = a.KR or a.K; WR = a.WR if a.WR is not None else a.W
    t0 = time.time()
    if a.gap:
        infoL, d0L, stL, dL = gap_sides(a.gap, a.W); infoR, d0R, stR, dR = gap_sides(a.gap, WR)
    else:
        infoL, d0L, stL, dL = sides2(a.u, a.W); infoR, d0R, stR, dR = sides2(ur, WR)
    line = '%d\t%d\t%s\t%s' % (len(stL), len(stR), ','.join(map(str, dL)), ','.join(map(str, dR)))
    c, ex, complete, out = exempt_cert(a.spec, a.frontier, line, a.closed, a.limit, a.plain)
    if c is None: print('no exempt cert:', out[-800:]); return
    print('%s %s u=%s/%s K=%d/%d W=%d/%d: my sides %dx%d, exempt cert %dx%d, %d levels, complete %s (%.0fs)' % (
        a.spec, a.frontier, a.u, ur, a.K, KR, a.W, WR, len(stL), len(stR), c.kl, c.kr, len(c.levels), complete, time.time() - t0), flush=True)
    if not complete: print(out[-600:]); return
    piL = GS.projection(c.kl, c.dl, dL); piR = GS.projection(c.kr, c.dr, dR)
    c0 = my_cert(a.spec, stL, dL, stR, dR)
    FL = LPL.Feats(c0.kl, c0.n, c0.dl); FR = LPL.Feats(c0.kr, c0.n, c0.dr)
    if a.gap:
        gap_feats(FL, infoL, a.gap, [s[0] for s in stL], 'L'); gap_feats(FR, infoR, a.gap, [s[0] for s in stR], 'R')
    else:
        feats2(FL, infoL, a.u, a.K, [s[0] for s in stL], 'L'); feats2(FR, infoR, ur, KR, [s[0] for s in stR], 'R')
    allowed = {(i, j) for i in range(len(FL.names)) for j in range(len(FR.names))} if a.full else GS.additive(FL, FR)
    live = c.transitions()
    proj = {t: project(c, c0, piL, piR, t) for t in live}
    R = list(live); phis = []
    while True:
        bad, inside = bad_sccs(R, ex)
        print(' %d left, %d frontier transitions on cycles, %d transitions in their components (%.0fs)' % (len(R), len(bad), len(inside), time.time() - t0), flush=True)
        if not bad: break
        if len(phis) >= a.maxphi: GS.show_live(c, bad, a.show); return
        R0 = sorted({proj[t] for t in R}); T0 = {proj[t] for t in inside}
        wts = [1.0 if t in T0 else 1e-3 for t in R0]
        got = GS.build_level_masked(c0, R0, FL, FR, allowed, verbose=True, weights=wts)
        if got is None:
            print(' no level strict inside the components'); GS.show_live(c, bad, a.show)
            show_cycle(c, R, bad[0]); return
        lev, st = got; phis.append(lev)
        print(' Phi%d: d=%d max %d, strict on %d of %d projected (%d inside)' % (len(phis), lev['d'], max(lev['w']), len(st), len(R0), len(set(st) & T0)), flush=True)
        R = [t for t in R if LPL.fall(lev, proj[t]) != 'S']
    h, hb, weak = h_level(c, R, dict(d=1, l0=[1], r0=[1], al=[1] * (c.kl * c.n), ar=[1] * (c.kr * c.n), w=[0] * c.ncls), ex)
    lifted = [lift(c, lv, piL, piR, len(stL), len(stR)) for lv in phis]
    c.levels = lifted + [h] + c.levels
    ok = LPL.check(c, live)
    print('RANK check %s: %d Phi levels + h + %d exempt levels (%.0fs)' % (ok, len(phis), len(c.levels) - len(phis) - 1, time.time() - t0), flush=True)
    if ok and a.out: open(a.out, 'a').write(c.line() + '\n'); print('appended to', a.out)


if __name__ == '__main__':
    main()
