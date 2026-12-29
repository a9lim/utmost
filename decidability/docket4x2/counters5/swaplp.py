#!/usr/bin/env python3
"""The counter level of T15 by an LP over swap features, which need no side states of their own.

    swaplp.py PARTIAL [--std TAGS] [--out FILE]

Left, read from the far end: `cc`, `co`, the complements of the cells of the parity of the last
cell read and of the other parity, as binary digits (reading `x` makes `cc' = 2 co + 1 - x`,
`co' = cc`), and `fc`, `fo`, all-ones values of as many cells. No reset: in a junk counter the
cells left of the break add a constant times `2^k`, so the difference per increment is the same.
Right: `ec`, `eo`, `2^(1s of a parity since its last 0) - 1` (reading `x`: `ec' = x (2 eo + 1)`,
`eo' = ec`), which in a carry or sweep is the trail's digits with the scratch cells.
"""
import argparse, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import lplevels as LPL
import lpneed as LN


def lfeats(F, sums=True, ldepth=0):
    def blank(a, x):
        return a == 0 and x == 0
    F.add('cc', lambda a, x, a2, I: {I['cc']: 1} if blank(a, x) else dict([(I['co'], 2)] + ([(0, 1)] if x == 0 else [])))
    F.add('co', lambda a, x, a2, I: {I['co']: 1} if blank(a, x) else ({I['cc']: 1} if x == 0 else {}))
    F.add('fc', lambda a, x, a2, I: {I['fc']: 1} if blank(a, x) else {I['fo']: 2, 0: 1})
    F.add('fo', lambda a, x, a2, I: {I['fo']: 1} if blank(a, x) else {I['fc']: 1})
    if sums:
        # S_q: the complements of the segments beyond the near one, under the hypothesis that the
        # near segment's digits have the parity q; a 1 off the grid q ends a segment, and the
        # segment beyond it has the 1's own parity.
        F.add('Sc', lambda a, x, a2, I: {I['Sc']: 1} if blank(a, x) else {I['So']: 1})
        F.add('So', lambda a, x, a2, I: {I['So']: 1} if blank(a, x) else
              ({I['So']: 1, I['co']: 1} if x == 1 else {I['Sc']: 1}))
    if ldepth:
        delayed(F, ['cc', 'co'] + (['Sc', 'So'] if sums else []), ldepth, blankfix=blank)


def delayed(F, names, depth, blankfix=None):
    """Copies of features as they were `1 .. depth` cells ago (swap convention: a feature `Xc`
    is for the parity of the last cell read, `Xo` for the other)."""
    for k in range(1, depth + 1):
        for nm in names:
            base = nm[:-1]
            src = (nm if k == 1 else 'd%d%s' % (k - 1, nm))
            # the new last cell has the parity that was `o`: the c-copy takes the old o-value
            other = base + ('o' if nm.endswith('c') else 'c')
            srco = (other if k == 1 else 'd%d%s' % (k - 1, other))
            def r(a, x, a2, I, me='d%d%s' % (k, nm), srco=srco):
                if blankfix and blankfix(a, x):
                    return {I[me]: 1}
                return {I[srco]: 1}
            F.add('d%d%s' % (k, nm), r)


def rfeats(F, depth=2):
    F.add('ec', lambda b, x, b2, I: {I['eo']: 2, 0: 1} if x == 1 else {})
    F.add('eo', lambda b, x, b2, I: {I['ec']: 1})
    if depth:
        delayed(F, ['ec', 'eo'], depth)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial')
    ap.add_argument('--std', default='')
    ap.add_argument('--out')
    ap.add_argument('--feats', default='swap2')
    ap.add_argument('--ldepth', type=int, default=0)
    ap.add_argument('--rdepth', type=int, default=0)
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    print('%d x %d, %d levels, %d live, %d needed' % (c.kl, c.kr, len(c.levels), len(live),
                                                     sum(1 for t in live if t in need)), flush=True)
    std = set(x for x in a.std.split(',') if x)
    FL = LPL.std_feats(c.kl, 2, c.dl, std) if std else LPL.Feats(c.kl, 2, c.dl)
    FR = LPL.std_feats(c.kr, 2, c.dr, std) if std else LPL.Feats(c.kr, 2, c.dr)
    if a.feats == 'swap2':
        import runsides as RS, t15lp as T
        lfeats(FL, ldepth=a.ldepth)
        rfeats2(FR, T.project(c.kr, c.dr, RS.auto('0=3.2,1=0.1')[1]), delay=a.rdepth)
    else:
        lfeats(FL); rfeats(FR)
    while any(t in need for t in live):
        lev = LN.build(c, live, need, FL, FR, verbose=True)
        if lev is None:
            break
        lev = LPL.compress(c, lev)
        live = [t for t in live if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        print('  level %d: d=%d max %d, %d needed left' % (len(c.levels), lev['d'], max(lev['w']),
                                                         sum(1 for t in live if t in need)), flush=True)
    left = [t for t in live if t in need]
    if left:
        print('no rank: %d needed left' % len(left))
        sys.exit(1)
    c.levels.append(LN.frontier_level(c))
    assert LPL.check(c, trans)
    print('RANK: %d levels' % len(c.levels))
    if a.out:
        open(a.out, 'a').write(c.line() + '\n')



def rfeats2(F, rho, delay=0):
    """Right features that count, per parity, the 1s read since the last run of two or more
    0s ended (`E2*` after a run of exactly two, `E3*` after a longer one or the blank far end),
    as `2^count - 1`, with indicators `A2`, `A3` of which kind of run came last. `rho[b]` is the
    run-length state (`runsides.auto('0=3.2,1=0.1')`) of the certificate's right state `b`."""
    def kind(b, x):
        if x != 1:
            return None
        r = rho[b]
        if r == 2:
            return 2
        if r in (0, 3, 4, 5):
            return 3
        return None
    for v in (2, 3):
        def ra(b, x, b2, I, v=v):
            k = kind(b, x)
            if k is None:
                return {I['A%d' % v]: 1}
            return {0: 1} if k == v else {}
        def rc(b, x, b2, I, v=v):
            k = kind(b, x)
            if k is not None:
                return {0: 1} if k == v else {}
            if x == 1:
                return {I['E%do' % v]: 2, I['A%d' % v]: 1}
            return {I['E%do' % v]: 1}
        def ro(b, x, b2, I, v=v):
            k = kind(b, x)
            if k is not None:
                return {}
            return {I['E%dc' % v]: 1}
        F.add('A%d' % v, ra); F.add('E%dc' % v, rc); F.add('E%do' % v, ro)
    if delay:
        delayed(F, ['E2c', 'E2o', 'E3c', 'E3o'], delay)


if __name__ == '__main__':
    main()
