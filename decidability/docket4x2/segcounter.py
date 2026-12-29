"""segcounter.py --lift PARTIAL [--k0 3] [--k1 7] [--cap 6] [--types 4,6] [--out OUT]
    segcounter.py [--wl 2] [--wr 3] [--tl 300] [...] -- SPEC

A generic counter level for gap-separated binary counters. Each side is cut into segments
at every 0-run of length K0 and every 1-run of length K1 (an *event*, seen when the run
reaches that length, reading from the far end toward the head), and a segment's type is the
number of 1s it holds (capped at CAP). Left features (far left first): phi_t <- 2 phi_t +
[event of type t] for every t; right features (far right first): p <- 2p + 1 at events
(p + 1 = 2^events) and psi_t <- psi_t + [type t] (p + 1). The LP then chooses which types are
the unset digits, through W. The segmenter is producted with a window of the last WL / WR
cells and handed to `utmost rank --sweep` as UTMOST_RANK_SIDES; the cert's side states are
mapped back to the segmenter's by a walk over pairs. That sweep is slow (the product is large),
so `--lift` instead takes the partial of a plain `--sweep` (UTMOST_RANK_PARTIAL), refines its side
automata by the segmenter (reachable pairs), lifts its levels and closed set, and adds LP levels
over the counter features there. `--types` keeps the features of those segment types only."""
import os, sys, copy, subprocess, tempfile, argparse
HERE = os.path.dirname(os.path.abspath(__file__))
DOCK = os.environ.get('DOCKET', HERE)
sys.path.insert(0, DOCK)
import lplevels as LPL
U = os.path.join(DOCK, '..', '..', 'target', 'release', 'utmost')

def segmenter(k0, k1, cap):
    """states (s, run, o): s the current run's symbol, run its length (capped at k0 / k1), o the
    1s in the segment so far (capped). State 0 = (0, k0, 0), the blank background. A K of 0
    turns that kind of event off (its runs are then not counted)."""
    kk = {0: k0 if k0 else 1, 1: k1 if k1 else 1}; on = {0: bool(k0), 1: bool(k1)}
    st = [(0, kk[0], 0)]; idx = {st[0]: 0}; ev = {}  # ev[(a, x)] = type emitted, if an event
    i = 0; d = {}
    while i < len(st):
        s, r, o = st[i]
        for x in (0, 1):
            r2 = min(r + 1, kk[x]) if x == s else 1
            hit = on[x] and r2 == kk[x] and (x != s or r < kk[x])
            o2 = min(o + x, cap)
            if hit:
                ev[(i, x)] = o2 if x == 1 else o
                o2 = 0
            t = (x, r2, o2)
            if t not in idx: idx[t] = len(st); st.append(t)
            d[(i, x)] = idx[t]
        i += 1
    dl = [d[(a, x)] for a in range(len(st)) for x in (0, 1)]
    return st, dl, ev


def product(k, d, W):
    s0 = (0, (0,) * W); states = [s0]; idx = {s0: 0}; i = 0
    while i < len(states):
        a, win = states[i]
        for x in (0, 1):
            t = (d[a * 2 + x], (win + (x,))[1:] if W else ())
            if t not in idx: idx[t] = len(states); states.append(t)
        i += 1
    trans = [idx[(d[a * 2 + x], (win + (x,))[1:] if W else ())] for (a, win) in states for x in (0, 1)]
    return states, trans

def walkmap(kc, dc, dmine):
    """cert side automaton (kc states, dc) refines mine: map each cert state to my state."""
    m = {0: 0}; todo = [0]
    while todo:
        a = todo.pop()
        for x in (0, 1):
            a2 = dc[a * 2 + x]; b2 = dmine[m[a] * 2 + x]
            if a2 in m:
                if m[a2] != b2: return None
            else:
                m[a2] = b2; todo.append(a2)
    return [m.get(a, 0) for a in range(kc)]

def feats(side, kc, dc, pi, ev, cap, which, types=None):
    F = LPL.std_feats(kc, 2, dc, which) if which else LPL.Feats(kc, 2, dc)
    types = types if types is not None else range(cap + 1)
    if side == 'L':
        for t in types:
            def rule(a, x, a2, I, t=t):
                e = ev.get((pi[a], x))
                if e is None: return {I['phi%d' % t]: 1}
                return {I['phi%d' % t]: 2, 0: 1} if e == t else {I['phi%d' % t]: 2}
            F.add('phi%d' % t, rule)
    else:
        def prule(a, x, a2, I):
            return {I['p']: 2, 0: 1} if (pi[a], x) in ev else {I['p']: 1}
        F.add('p', prule)
        for t in types:
            def rule(a, x, a2, I, t=t):
                e = ev.get((pi[a], x))
                if e == t: return {I['psi%d' % t]: 1, I['p']: 1, 0: 1}
                return {I['psi%d' % t]: 1}
            F.add('psi%d' % t, rule)
    return F


def pairs(k, d, ds, n=2):
    st = [(0, 0)]; idx = {st[0]: 0}; i = 0
    while i < len(st):
        a, s = st[i]
        for x in range(n):
            t = (d[a * n + x], ds[s * n + x])
            if t not in idx: idx[t] = len(st); st.append(t)
        i += 1
    dd = [idx[(d[a * n + x], ds[s * n + x])] for (a, s) in st for x in range(n)]
    return st, dd

def lift(c, dsL, dsR):
    n, m = c.n, c.m
    Ls, dl2 = pairs(c.kl, c.dl, dsL); Rs, dr2 = pairs(c.kr, c.dr, dsR)
    e = copy.copy(c)
    e.kl, e.kr, e.dl, e.dr = len(Ls), len(Rs), dl2, dr2
    e.ncls = e.kl * m * n * e.kr
    old = lambda a2, q, s, b2: ((Ls[a2][0] * m + q) * n + s) * c.kr + Rs[b2][0]
    omap = [0] * e.ncls
    for a2 in range(e.kl):
        for q in range(m):
            for s in range(n):
                for b2 in range(e.kr):
                    omap[((a2 * m + q) * n + s) * e.kr + b2] = old(a2, q, s, b2)
    e.nonhalt = [c.nonhalt[o] for o in omap]
    e.levels = []
    for L in c.levels:
        d = L['d']; dd = d * d
        al = []; ar = []; w = []
        for a2 in range(e.kl):
            for x in range(n):
                b = (Ls[a2][0] * n + x) * dd; al += L['al'][b:b + dd]
        for b2 in range(e.kr):
            for x in range(n):
                b = (Rs[b2][0] * n + x) * dd; ar += L['ar'][b:b + dd]
        for cl in range(e.ncls):
            b = omap[cl] * dd; w += L['w'][b:b + dd]
        e.levels.append(dict(d=d, l0=L['l0'], r0=L['r0'], al=al, ar=ar, w=w))
    pL = [s for (_, s) in Ls]; pR = [s for (_, s) in Rs]
    return e, pL, pR


def easy(c, FL, FR, live, tag):
    while live:
        got = LPL.build_level(c, live, FL, FR, verbose=False)
        if got is None: break
        lev, st = got; lev = LPL.compress(c, lev)
        before = len(live); live = [t for t in live if LPL.fall(lev, t) != 'S']; c.levels.append(lev)
        print('  %s level %d: d=%d max %d strict %d left %d' % (tag, len(c.levels), lev['d'], max(lev['w']), before - len(live), len(live)), flush=True)
    return live

def show(c, t):
    a, q, s, b = c.decode(t[1]); a2, q2, s2, b2 = c.decode(t[2])
    return '%s (%d,%s,%d,%d) -> (%d,%s,%d,%d)' % ('R' if t[0] else 'L', a, chr(65 + q), s, b, a2, chr(65 + q2), s2, b2)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spec', nargs='?'); ap.add_argument('--k0', type=int, default=3); ap.add_argument('--k1', type=int, default=7)
    ap.add_argument('--cap', type=int, default=8); ap.add_argument('--wl', type=int, default=2); ap.add_argument('--wr', type=int, default=3)
    ap.add_argument('--out'); ap.add_argument('--tl', type=int, default=300); ap.add_argument('--partial')
    ap.add_argument('--std', default='ones,states'); ap.add_argument('--lift'); ap.add_argument('--types')
    ap.add_argument('--asym', action='store_true', help='left: 0-run events and types; right: 1-run events, one type')
    a = ap.parse_args()
    st, dseg, ev = segmenter(a.k0, a.k1, a.cap)
    types = [int(t) for t in a.types.split(',')] if a.types else None
    if a.lift:
        c = LPL.Cert(open(a.lift).read().strip('\n'))
        if a.asym:
            _, dsl, evl = segmenter(a.k0, 0, a.cap); _, dsr, evr = segmenter(0, a.k1, 0)
        else:
            dsl, evl, dsr, evr = dseg, ev, dseg, ev
        e, pL, pR = lift(c, dsl, dsr)
        return finish(e, pL, pR, (evl, evr), a, types)
    L, pdl = product(len(st), dseg, a.wl); R, pdr = product(len(st), dseg, a.wr)
    piL = [s[0] for s in L]; piR = [s[0] for s in R]
    print('segmenter %d states; sides %d x %d' % (len(st), len(L), len(R)), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        sides = os.path.join(tmp, 'sides.txt'); part = a.partial or os.path.join(tmp, 'partial.txt')
        if not (a.partial and os.path.exists(a.partial)):
            open(sides, 'w').write('%d\t%d\t%s\t%s\n' % (len(L), len(R), ','.join(map(str, pdl)), ','.join(map(str, pdr))))
            env = dict(os.environ, UTMOST_RANK_SIDES=sides, UTMOST_RANK_PARTIAL=part)
            r = subprocess.run([U, 'rank', a.spec, '--sweep', '--threads', '1', '--time-limit', str(a.tl)], env=env,
                               capture_output=True, text=True)
            print('sweep:', (r.stdout + r.stderr).strip().splitlines()[-1:] , flush=True)
        c = LPL.Cert(open(part).read().strip('\n'))
    # map cert side states -> product states -> segmenter states
    mL = walkmap(c.kl, c.dl, pdl); mR = walkmap(c.kr, c.dr, pdr)
    if mL is None or mR is None:
        sys.exit('cert sides do not refine the segmenter (L %s, R %s)' % (mL is None, mR is None))
    pL = [piL[x] for x in mL]; pR = [piR[x] for x in mR]
    return finish(c, pL, pR, (ev, ev), a, types)


def finish(c, pL, pR, evs, a, types):
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    print('cert sides %d x %d, %d sweep levels, %d transitions left' % (c.kl, c.kr, len(c.levels), len(live)), flush=True)
    for which in (set(), set(a.std.split(','))):
        if live:
            live = easy(c, feats('L', c.kl, c.dl, pL, evs[0], a.cap, which, types), feats('R', c.kr, c.dr, pR, evs[1], a.cap, which, [0] if a.asym else types), live, '+'.join(sorted(which)) or 'seg')
    if live:
        print('no rank: %d transitions left' % len(live))
        for t in live[:12]: print('   ', show(c, t))
        sys.exit(1)
    ok = LPL.check(c, trans)
    print('rank of %d levels, check %s' % (len(c.levels), ok))
    if ok and a.out: open(a.out, 'a').write(c.line() + '\n')

if __name__ == '__main__':
    main()
