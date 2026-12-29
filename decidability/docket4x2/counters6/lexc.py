#!/usr/bin/env python3
"""T10: the tape read as one binary number, every cell a digit (`../../targets/4x2-counters4.md`,
counters6 section 4).

Between two moments with the head left of an excursion, the excursion's rightmost cell is
entered once, from the left, and left by `C0 -> 1LA`; so the tape right of the wall only grows
as a number with weights 2^(cell). The level here is that number's complement up to the last 1,
seen from the head: in a sweep (`B`, `C`, `D`) the cells left of the head count as 1s, in a walk
(`A`) as what they hold.

Left automaton: (a 1 has been read, the last WL cells). Features `Lc` and `Mc`, the complement and
the value of the cells since the wall (the last `11`, or the first 1), weight 1 for the first
cell after it; their sum is the head cell's weight less 1, which keeps every comparison
coefficientwise. Right automaton: (a 1 has been read, the WR cells nearest the head). Features
`CV`, the complement up to the last 1 with weight 1 for the nearest cell, and `CV1`, `CV2`, the
same with the first one or two cells skipped.

    lexc.py [--wl K] [--wr K] [--time S] [--partial FILE] [--keep FILE] [--out FILE]
"""
import argparse, os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters5'))
import lplevels as LPL, lpneed as LN
from t15lp import project
import f6, t10run as TR


def left_auto(wl):
    def step(s, x):
        seen, win = s
        return (seen or x, win[1:] + (x,))
    return f6.build_auto(step, (0, (0,) * wl))


def right_auto(wr, delays=2):
    def step(s, x):
        seen, win = s
        return (seen or x, win[1:] + (x,))
    return f6.build_auto(step, (0, (0,) * wr))


def lrules(F):
    def lc(a, x, a2, I):
        seen, win = a
        if not seen:
            return {}
        if win[-1] == 1 and x == 1:
            return {}
        if x == 0:
            return {I['Lc']: 2, I['Mc']: 1, 0: 1}
        return {I['Lc']: 1}

    def mc(a, x, a2, I):
        seen, win = a
        if not seen:
            return {0: 1} if x == 1 else {}
        if win[-1] == 1 and x == 1:
            return {}
        if x == 0:
            return {I['Mc']: 1}
        return {I['Mc']: 2, I['Lc']: 1, 0: 1}
    F.add('Lc', lc); F.add('Mc', mc)


def rrules(F, delays=2):
    def cv(b, x, b2, I):
        out = {I['CV']: 2}
        if x == 0 and b[0]:
            out[0] = 1
        return out
    F.add('CV', cv)
    for k in range(1, delays + 1):
        prev = 'CV' if k == 1 else 'CV%d' % (k - 1)
        F.add('CV%d' % k, lambda b, x, b2, I, prev=prev: {I[prev]: 1})


def feats(c, lst, ldd, rst, rdd, delays):
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    pl = project(c.kl, c.dl, ldd); pr = project(c.kr, c.dr, rdd)
    lrules(f6.Proj(FL, pl, lst))
    rrules(f6.Proj(FR, pr, rst), delays)
    return FL, FR, pl, pr


def direct_left(cells):
    """(Lc, Mc) of a left half-tape, far end first."""
    seen = False; lc = mc = 0; last = 0
    for x in cells:
        if not seen:
            if x == 1:
                seen = True; mc = 1; lc = 0
        elif last == 1 and x == 1:
            lc = mc = 0
        else:
            p = lc + mc + 1
            if x == 0:
                lc += p
            else:
                mc += p
        last = x
    return lc, mc


def direct_right(cells):
    """CV of a right half-tape, nearest cell first."""
    ones = [i for i, x in enumerate(cells) if x]
    if not ones:
        return 0
    return sum((1 - cells[i]) << i for i in range(ones[-1]))


def _test(wl=2, wr=3, delays=2):
    lst, ldd = left_auto(wl); rst, rdd = right_auto(wr)

    class C:
        pass
    c = C(); c.kl = len(lst); c.dl = ldd; c.kr = len(rst); c.dr = rdd
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    lrules(f6.Proj(FL, list(range(len(lst))), lst)); rrules(f6.Proj(FR, list(range(len(rst))), rst), delays)
    aL = FL.matrices(); aR = FR.matrices()
    import numpy as np
    rng = random.Random(3); bad = 0
    for _ in range(2000):
        cells = [rng.randint(0, 1) if rng.random() < 0.7 else 0 for _ in range(rng.randint(0, 14))]
        v = np.zeros(len(FL.names), dtype=object); v[0] = 1; s = 0
        for x in cells:
            v = aL[(s, x)].dot(v) if False else aL[(s, x)].T.dot(v) if False else v
            break
        # evaluate with the matrices: new = M . old (as in lplevels)
        v = np.zeros(len(FL.names), dtype=object); v[0] = 1; s = 0
        for x in cells:
            M = aL[(s, x)]
            v = M.dot(v)
            s = ldd[s * 2 + x]
        if (v[1], v[2]) != direct_left(cells):
            bad += 1
            if bad < 5:
                print('left', cells, v, direct_left(cells))
        w = np.zeros(len(FR.names), dtype=object); w[0] = 1; s = 0
        for x in reversed(cells):
            w = aR[(s, x)].dot(w); s = rdd[s * 2 + x]
        exp = [direct_right(cells), direct_right(cells[1:]), direct_right(cells[2:])]
        if list(w[1:]) != exp[:len(w) - 1]:
            bad += 1
            if bad < 5:
                print('right', cells, w, exp)
    print('feature mismatches:', bad)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--wl', type=int, default=2); ap.add_argument('--wr', type=int, default=3)
    ap.add_argument('--delays', type=int, default=2)
    ap.add_argument('--time', default='300'); ap.add_argument('--partial'); ap.add_argument('--keep')
    ap.add_argument('--out'); ap.add_argument('--test', action='store_true')
    ap.add_argument('--show', type=int, default=30)
    ap.add_argument('--xfront', action='store_true', help='drop right frontier steps (as if exempt)')
    a = ap.parse_args()
    if a.test:
        _test(a.wl, a.wr, a.delays); return
    lst, ldd = left_auto(a.wl); rst, rdd = right_auto(a.wr)
    line = open(a.partial).read().strip('\n').split('\n')[-1] if a.partial else TR.sweep(ldd, rdd, a.time, a.keep)
    c = LPL.Cert(line)
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    print('%d x %d, %d levels, %d live, %d needed' % (c.kl, c.kr, len(c.levels), len(live),
                                                     sum(1 for t in live if t in need)), flush=True)
    FL, FR, pl, pr = feats(c, lst, ldd, rst, rdd, a.delays)
    cm = {x: list(range(len(FR.names))) for x in range(c.kl)}
    cur = list(live)
    if a.xfront:
        def rfront(t):
            aa, q, s_, b = c.decode(t[1])
            return t[0] and s_ == 0 and b == 0
        fr = [t for t in cur if rfront(t)]
        cur = [t for t in cur if not rfront(t)]
        print('dropped %d right frontier steps' % len(fr))
    while any(t in need for t in cur):
        lev, stuck = TR.build(c, cur, need, FL, FR, cm, verbose=True)
        if lev is None:
            print('stuck: %d needed' % len(stuck))
            import t15lp as T
            for t in stuck[:a.show]:
                print('   ', T.show(c, t))
            break
        lev = LPL.compress(c, lev)
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        print('  level %d: d=%d max %d, %d needed left' % (len(c.levels), lev['d'], max(lev['w']),
                                                         sum(1 for t in cur if t in need)), flush=True)
    left = [t for t in cur if t in need]
    if left:
        print('no rank: %d needed left' % len(left)); sys.exit(1)
    c.levels.append(LN.frontier_level(c))
    assert LPL.check(c, trans)
    if a.out:
        open(a.out, 'a').write(c.line() + '\n')
    print('RANK: %d levels' % len(c.levels))


if __name__ == '__main__':
    main()
