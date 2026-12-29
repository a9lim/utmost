#!/usr/bin/env python3
"""T10: the sweep's levels, then the frontier level F (zones by height, `fpot.py`), then the
whole-tape complement (`lexc.py`), as LP levels over one pair of side automata
(`../../targets/4x2-counters4.md`, counters6 sections 4 and 5).

Left automaton: `f6.py`'s unit parse from the last `11` (phase of the next cell), whether the
current unit has a zone, the last WL cells. Right automaton: whether a 1 has been read, the WR
cells nearest the head.

F features. Left, reset at a wall: `Nz` zones, `Za` the sum over zones of the unit starts
after them, `Zu` the same counting only unit starts with a 1 at or after them, `Fd` the zones'
digits. Right, per phase of the first cell: `Up` unit starts with a 1 at or after them, `Zp`
the sum over zones of the `U` after them, `Dp` the zones' digits.

    front.py [--wl K] [--wr K] [--time S] [--partial FILE] [--keep FILE] [--out FILE]
             [--real N] [--start CFG]
"""
import argparse, os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters5'))
import lplevels as LPL, lpneed as LN
from t15lp import project
import f6, t10run as TR, lexc

BL, U, Z, W, DG, C0, C1, E = range(8)
PT = f6.PT
RPH = ('BL', 'U', 'Z', 'D', 'C0', 'C1', 'E', 'W')
RN = dict(f6.RNEXT); RN['BL'] = ('BL', 'Z')
LMAP = {BL: 'BL', U: 'U', Z: 'Z', W: 'W', DG: 'D', C0: 'C0', C1: 'C1', E: 'E'}


def left_auto(wl):
    def step(s, x):
        ph, uz, win = s
        ph2 = PT[ph][x]
        if ph == Z and x == 0:
            uz2 = 1
        elif ph2 in (U, E, W, BL, Z):
            uz2 = 0
        else:
            uz2 = uz
        return (ph2, uz2, win[1:] + (x,))
    return f6.build_auto(step, (BL, 0, (0,) * wl))


def right_auto(wr):
    return lexc.right_auto(wr)


def ustart(p, x):
    return p in ('U', 'E') or (p == 'W' and x == 0)


def lrules_F(F):
    def reset(a, x):
        return PT[a[0]][x] == W

    def nz(a, x, a2, I):
        if reset(a, x):
            return {}
        out = {I['Nz']: 1}
        if a[0] == Z and x == 0:
            out[0] = 1
        return out

    def za(a, x, a2, I):
        if reset(a, x):
            return {}
        out = {I['Za']: 1}
        if ustart(LMAP[a[0]], x):
            out[I['Nz']] = out.get(I['Nz'], 0) + 1
        return out

    def zu(a, x, a2, I):
        if reset(a, x):
            return {}
        if x == 1:
            return za(a, x, a2, I)
        return {I['Zu']: 1}

    def fd(a, x, a2, I):
        if reset(a, x):
            return {}
        out = {I['Fd']: 1}
        if a[0] == DG and a[1] and x == 1:
            out[0] = 1
        return out
    F.add('Nz', nz); F.add('Za', za); F.add('Zu', zu); F.add('Fd', fd)


def rrules_F(F, phases=RPH):
    for p in phases:
        def up(b, x, b2, I, p=p):
            p2 = RN[p][x]
            out = {I['U' + p2]: 1}
            if ustart(p, x) and (x == 1 or b[0]):
                out[0] = 1
            return out

        def zd(b, x, b2, I, p=p):
            p2 = RN[p][x]
            out = {I['Z' + p2]: 1}
            r0 = b[1][-1]
            if p in ('U', 'BL') and x == 1 and r0 == 0:
                out[I['U' + p2]] = out.get(I['U' + p2], 0) + 1
            return out

        def dd(b, x, b2, I, p=p):
            p2 = RN[p][x]
            out = {I['D' + p2]: 1}
            r0, r1 = b[1][-1], b[1][-2]
            if p in ('U', 'BL') and x == 1 and r0 == 0 and r1 == 1:
                out[0] = 1
            return out
        F.add('U' + p, up); F.add('Z' + p, zd); F.add('D' + p, dd)


def featsF(c, lst, ldd, rst, rdd):
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    pl = project(c.kl, c.dl, ldd); pr = project(c.kr, c.dr, rdd)
    lrules_F(f6.Proj(FL, pl, lst)); rrules_F(f6.Proj(FR, pr, rst))
    return FL, FR, pl, pr


def featsLex(c, lst, ldd, rst, rdd):
    """`lexc.py`'s features over these automata: seen = phase is not BL, last cell = window."""
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    pl = project(c.kl, c.dl, ldd); pr = project(c.kr, c.dr, rdd)
    st2 = [((s[0] != BL) and 1 or 0, s[2]) for s in lst]
    lexc.lrules(f6.Proj(FL, pl, st2)); lexc.rrules(f6.Proj(FR, pr, rst), 2)
    return FL, FR, pl, pr


def direct_F_right(cells, p):
    """Up, Zp, Dp of a right half-tape (nearest first) parsed from phase p."""
    n = len(cells); get = lambda i: cells[i] if i < n else 0
    phs = []; ph = p
    for x in cells:
        phs.append(ph); ph = RN[ph][x]
    last = max([i for i, x in enumerate(cells) if x] + [-1])
    starts = [i for i, q in enumerate(phs) if ustart(q, cells[i]) and i <= last]
    Uv = len(starts); Zv = Dv = 0
    for i, q in enumerate(phs):
        if q in ('U', 'BL') and cells[i] == 1 and get(i + 1) == 0:
            Zv += sum(1 for s in starts if s > i); Dv += get(i + 2)
    return Uv, Zv, Dv


def _test(wl=3, wr=3):
    import numpy as np
    lst, ldd = left_auto(wl); rst, rdd = right_auto(wr)

    class C: pass
    c = C(); c.kl = len(lst); c.dl = ldd; c.kr = len(rst); c.dr = rdd
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    lrules_F(f6.Proj(FL, list(range(len(lst))), lst)); rrules_F(f6.Proj(FR, list(range(len(rst))), rst))
    aR = FR.matrices(); aL = FL.matrices()
    rng = random.Random(4); bad = 0
    for _ in range(3000):
        cells = [1 if rng.random() < 0.35 else 0 for _ in range(rng.randint(0, 16))]
        w = np.zeros(len(FR.names), dtype=object); w[0] = 1; s = 0
        for x in reversed(cells):
            w = aR[(s, x)].dot(w); s = rdd[s * 2 + x]
        for p in RPH:
            exp = direct_F_right(cells, p)
            got = (w[FR.names.index('U' + p)], w[FR.names.index('Z' + p)], w[FR.names.index('D' + p)])
            if tuple(got) != exp:
                bad += 1
                if bad < 5: print('right', p, cells, got, exp)
        v = np.zeros(len(FL.names), dtype=object); v[0] = 1; s = 0
        for x in cells:
            v = aL[(s, x)].dot(v); s = ldd[s * 2 + x]
    print('right mismatches', bad, '; states', len(lst), len(rst))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--wl', type=int, default=3); ap.add_argument('--wr', type=int, default=3)
    ap.add_argument('--time', default='300'); ap.add_argument('--partial'); ap.add_argument('--keep')
    ap.add_argument('--out'); ap.add_argument('--real', type=int, default=0); ap.add_argument('--start')
    ap.add_argument('--steps', type=int, default=4000); ap.add_argument('--test', action='store_true')
    ap.add_argument('--show', type=int, default=20)
    a = ap.parse_args()
    if a.test:
        _test(a.wl, a.wr); return
    lst, ldd = left_auto(a.wl); rst, rdd = right_auto(a.wr)
    line = open(a.partial).read().strip('\n').split('\n')[-1] if a.partial else TR.sweep(ldd, rdd, a.time, a.keep)
    c = LPL.Cert(line)
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    print('%d x %d, %d levels, %d live, %d needed' % (c.kl, c.kr, len(c.levels), len(live),
                                                     sum(1 for t in live if t in need)), flush=True)
    import realtr as RT, t15lp as T
    cur = list(live)
    if a.real or a.start:
        rng = random.Random(1)
        starts = [TR.struct_start(rng) for _ in range(a.real)]
        if a.start:
            starts.append(RT.parse(a.start))
        rt = TR.real_transitions(c, set(live), starts, a.steps)
        cur = list(rt)
        print('%d real live transitions, %d needed' % (len(cur), sum(1 for t in cur if t in need)))

    def rfront(t):
        aa, q, s_, b = c.decode(t[1])
        return t[0] and s_ == 0 and b == 0
    front = set(t for t in cur if rfront(t) and t in need)
    print('%d right frontier steps' % len(front), flush=True)
    FLf, FRf, _, _ = featsF(c, lst, ldd, rst, rdd)
    cmf = {x: list(range(len(FRf.names))) for x in range(c.kl)}
    while front & set(cur):
        lev, stuck = TR.build(c, cur, front, FLf, FRf, cmf, verbose=True)
        if lev is None:
            print('F stuck: %d frontier steps' % len(stuck))
            for t in stuck[:a.show]:
                print('   ', T.show(c, t), RT.show(*rt[t]) if (a.real or a.start) else '')
            break
        lev = LPL.compress(c, lev)
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        print('  F level %d: d=%d max %d, %d frontier left' % (len(c.levels), lev['d'], max(lev['w']),
                                                              len(front & set(cur))), flush=True)
    FLx, FRx, _, _ = featsLex(c, lst, ldd, rst, rdd)
    cmx = {x: list(range(len(FRx.names))) for x in range(c.kl)}
    while any(t in need for t in cur):
        lev, stuck = TR.build(c, cur, need, FLx, FRx, cmx, verbose=True)
        if lev is None:
            print('lex stuck: %d needed' % len(stuck))
            for t in stuck[:a.show]:
                print('   ', T.show(c, t), RT.show(*rt[t]) if (a.real or a.start) else '')
            break
        lev = LPL.compress(c, lev)
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        print('  lex level %d: d=%d max %d, %d needed left' % (len(c.levels), lev['d'], max(lev['w']),
                                                              sum(1 for t in cur if t in need)), flush=True)
    left = [t for t in cur if t in need]
    if left:
        print('no rank: %d needed left' % len(left)); sys.exit(1)
    if a.real or a.start:
        print('real runs rank'); return
    c.levels.append(LN.frontier_level(c))
    assert LPL.check(c, trans)
    if a.out:
        open(a.out, 'a').write(c.line() + '\n')
    print('RANK: %d levels' % len(c.levels))


if __name__ == '__main__':
    main()
