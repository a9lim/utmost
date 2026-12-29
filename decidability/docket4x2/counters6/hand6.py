#!/usr/bin/env python3
"""Hand-built levels over `f6.py`'s features, checked transition by transition on real runs
(`lplevels.fall`), to see where a hand potential breaks before asking the LP.

    hand6.py PARTIAL START [--level counter]
"""
import argparse, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters5'))
import numpy as np
import lplevels as LPL, lpneed as LN, realtr as RT
import f6, t10run as TR

A_, B_, C_, D_ = range(4)


def counter_w(c, cl, FL, FR, lst, rst, pl, pr):
    """2 rem + [walk]: rem = P CVh in a sweep, (P - 1) + P CVh in a walk, CVh the complement
    from the head cell on."""
    a, q, s, b = c.decode(cl)
    ph = lst[pl[a]][0]
    seen = rst[pr[b]][0]
    L = {nm: i for i, nm in enumerate(FL.names)}; R = {nm: j for j, nm in enumerate(FR.names)}
    W = np.zeros((len(FL.names), len(FR.names)), dtype=object)
    # CVh as a dict right-feature -> coef (plus const)
    def cvh(sym):
        if ph == f6.DG:
            out = {R['CV' + ('C0' if sym == 0 else 'C1')]: 2}
            if sym == 0 and seen:
                out[0] = 1
            return out
        return {R['CV' + f6.rphase(ph, sym)]: 1}
    walk = q == A_
    sym = s
    if q == C_ and s == 0 and ph == f6.DG:
        walk = True; sym = 1
    v = cvh(sym)
    # rem = (Pt + 1) * CVh  (+ Pt if walk)
    for j, f in v.items():
        W[L['Pt'], j] += 2 * f
        W[0, j] += 2 * f
    if walk:
        W[L['Pt'], 0] += 2
        W[0, 0] += 1
    return W


def make(c, classes, FL, FR, fn, *args):
    aL = {k: v.T for k, v in FL.matrices().items()}
    aR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    cix = {cl: i for i, cl in enumerate(classes)}
    sol = []
    for cl in classes:
        W = fn(c, cl, FL, FR, *args)
        sol += [int(x) for x in W.reshape(-1)]
    return LPL.make_level(c, FL, FR, aL, aR, classes, cix, dl, dr, sol)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('start'); ap.add_argument('--steps', type=int, default=3000)
    a = ap.parse_args()
    lst, ldd = f6.left_auto(3); rst, rdd = f6.right_auto(3)
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    FL, FR, pl, pr = TR.feats(c, lst, ldd, rst, rdd, ['V', 'S', 'N', 'CV', 'PZt'])
    q, l, h, r = RT.parse(a.start)
    run = []
    for k, (t, cfg) in enumerate(RT.steps(c, q, l, h, r, a.steps)):
        if c.nonhalt[t[2]]:
            break
        run.append((k, t, cfg))
    classes = sorted({t[1] for k, t, cfg in run} | {t[2] for k, t, cfg in run})
    lev = make(c, classes, FL, FR, counter_w, lst, rst, pl, pr)
    for k, t, cfg in run:
        f = LPL.fall(lev, t)
        tag = 'NEED' if t in need else ''
        if t not in live:
            tag += ' (dead)'
        if f == 'F' or (f == 'W' and t in need and t in live):
            print('%4d %s %-6s %s' % (k, f, tag, RT.show(*cfg)))


if __name__ == '__main__':
    main()
