#!/usr/bin/env python3
"""Garbage levels from window counts: [Phi..., h, exempt levels] over the exempt cert's own sides.

    gwin.py [opts] -- SPEC FRONTIER

Phi is an LP level over counts of length-k factors on each side (the weighted automaton's own
memory: last-(k-1) indicators and k-factor counts, k <= --k), plus ones and the side states:
a local measure, a sum over cells of a function of the window around the cell, so a step can
change it only near the head. Phi is asked to be weak on every live transition and strict on as
many as it can inside the components that hold frontier transitions; repeated until no frontier
transition is on a Phi-weak cycle, then h (garbage.h_level) and the exact check.
"""
import os, sys, time, argparse, subprocess, tempfile, itertools
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gstretch as GS
import garbage as GB
LPL = GS.LPL


def win_feats(F, n, kmax):
    """last-j indicators (j < kmax) and k-factor counts (2 <= k <= kmax), as std 'pairs' does."""
    names = set(F.names)
    if 'seen' not in names:
        F.add('seen', lambda a, x, a2, I: {0: 1} if x else {I['seen']: 1})
    def lastrule(y):
        def r(a, x, a2, I):
            if x != y: return {}
            return {0: 1} if y else {I['seen']: 1}
        return r
    for y in range(n):
        if 'last%d' % y not in F.names: F.add('last%d' % y, lastrule(y))
    def lname(w): return 'last%d' % w[0] if len(w) == 1 else 'lw' + ''.join(map(str, w))
    for j in range(2, kmax):
        for w in itertools.product(range(n), repeat=j):
            F.add(lname(w), lambda a, x, a2, I, w=w: {I[lname(w[:-1])]: 1} if x == w[-1] else {})
    for k in range(2, kmax + 1):
        for w in itertools.product(range(n), repeat=k):
            nm = 'fc' + ''.join(map(str, w))
            F.add(nm, lambda a, x, a2, I, w=w, nm=nm: {I[nm]: 1, I[lname(w[:-1])]: 1} if x == w[-1] else {I[nm]: 1})


def exempt_plain(spec, frontier, closed=None, limit=60, plain=False, sides=None, extra=()):
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, 'ex.txt'); env = dict(os.environ, UTMOST_RANK_EXEMPT_OUT=out)
        if sides:
            sf = os.path.join(tmp, 'sides.txt'); open(sf, 'w').write(sides + '\n'); env['UTMOST_RANK_SIDES'] = sf
        cmd = [GB.U, 'rank', spec, '--threads', '1', '--time-limit', str(limit)] + sum([['--exempt', f] for f in frontier.split(';')], []) + ([] if plain else ['--sweep'])
        for cl in (closed or []): cmd += ['--closed', cl]
        cmd += list(extra)
        r = subprocess.run(cmd, env=env, capture_output=True, text=True)
        if not os.path.exists(out): return None, None, False, r.stdout + r.stderr
        f = open(out).read().strip('\n').split('\n')[-1].split('\t')
        c = LPL.Cert('\t'.join(f[:7]))
        v = int(f[7], 16); ex = [(v >> i) & 1 == 1 for i in range(c.ncls)]
        return c, ex, f[8] == 'true', r.stdout


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spec'); ap.add_argument('frontier')
    ap.add_argument('--k', type=int, default=4)
    ap.add_argument('--W', type=int, default=0, help='window product sides (UTMOST_RANK_SIDES)')
    ap.add_argument('--bdom', help='bdom.py side variant, as b1.1.3.f (UTMOST_RANK_SIDES)')
    ap.add_argument('--closedfile'); ap.add_argument('--closed', action='append')
    ap.add_argument('--limit', type=int, default=60); ap.add_argument('--plain', action='store_true')
    ap.add_argument('--maxphi', type=int, default=8); ap.add_argument('--show', type=int, default=0)
    ap.add_argument('--out'); ap.add_argument('--full', action='store_true')
    ap.add_argument('--extra', default=''); ap.add_argument('--tied', action='store_true')
    ap.add_argument('--std', default='ones,states', help='lplevels std_feats families')
    a = ap.parse_args()
    t0 = time.time()
    closed = list(a.closed or [])
    if a.closedfile:
        closed += [l.strip() for l in open(a.closedfile) if l.strip() and not l.startswith('#')]
    sides = None
    if a.bdom:
        sides = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'bdom.py'), 'sides', a.bdom],
                               capture_output=True, text=True, check=True).stdout.strip()
    elif a.W:
        st, dd = GS.window_product(None, [0, 0], a.W)
        sides = '%d\t%d\t%s\t%s' % (len(st), len(st), ','.join(map(str, dd)), ','.join(map(str, dd)))
    c, ex, complete, out = exempt_plain(a.spec, a.frontier, closed, a.limit, a.plain, sides, a.extra.split() if a.extra else ())
    if c is None: print('no exempt cert:', out[-800:]); return
    print('%s %s k=%d W=%d' % (a.spec, a.frontier, a.k, a.W) + (' bdom=' + a.bdom if a.bdom else '') + ': exempt cert %dx%d, %d levels, complete %s (%.0fs)' % (
        c.kl, c.kr, len(c.levels), complete, time.time() - t0), flush=True)
    if not complete: print(out[-600:]); return
    fam = set(a.std.split(',')) if a.std else set()
    FL = LPL.std_feats(c.kl, c.n, c.dl, fam); FR = LPL.std_feats(c.kr, c.n, c.dr, fam)
    if a.k >= 2: win_feats(FL, c.n, a.k); win_feats(FR, c.n, a.k)
    allowed = {(i, j) for i in range(len(FL.names)) for j in range(len(FR.names))} if a.full else GS.additive(FL, FR)
    live = c.transitions(); R = list(live); phis = []
    while True:
        bad, inside = GB.bad_sccs(R, ex)
        print(' %d left, %d frontier transitions on cycles, %d in their components (%.0fs)' % (len(R), len(bad), len(inside), time.time() - t0), flush=True)
        if not bad: break
        if len(phis) >= a.maxphi: GS.show_live(c, bad, a.show); return
        T0 = set(inside)
        wts = [1.0 if t in T0 else 1e-3 for t in R]
        got = GS.build_level_masked(c, R, FL, FR, allowed, verbose=True, weights=wts, tied=a.tied)
        if got is None:
            print(' no level strict inside the components')
            if a.show: GB.show_cycle(c, R, bad[0])
            return
        lev, st = got; lev = LPL.compress(c, lev); phis.append(lev)
        print(' Phi%d: d=%d max %d, strict on %d of %d (%d inside)' % (len(phis), lev['d'], max(lev['w']), len(st), len(R), len(set(st) & T0)), flush=True)
        R = [t for t in R if LPL.fall(lev, t) != 'S']
    h, hb, weak = GB.h_level(c, R, dict(d=1, l0=[1], r0=[1], al=[1] * (c.kl * c.n), ar=[1] * (c.kr * c.n), w=[0] * c.ncls), ex)
    ex_levels = c.levels
    c.levels = phis + [h] + ex_levels
    ok = LPL.check(c, live)
    print('RANK check %s: %d Phi levels + h + %d exempt levels (%.0fs)' % (ok, len(phis), len(ex_levels), time.time() - t0), flush=True)
    if ok and a.out: open(a.out, 'a').write(c.line() + '\n'); print('appended to', a.out)


if __name__ == '__main__':
    main()
