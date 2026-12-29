#!/usr/bin/env python3
"""Which live class transitions do real junk-counter runs of T15 take, and is there a level over
`t15lp.py`'s features on those alone?

    diag15.py PARTIAL [--wl W --wr W] [--n N] [--seed S] [--steps K] [--std TAGS]
"""
import argparse, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
sys.path.insert(0, HERE)
import lplevels as LPL
import realtr as RT
import t15lp as T


def starts(rng, N):
    out = []
    for _ in range(N):
        y = [1] + [rng.randint(0, 1) for _ in range(rng.randint(0, 6))]
        # make the cell next to the header a break: Y ends in 1 at odd offset from the header
        k = rng.randint(0, 5)
        digs = []
        for _ in range(k):
            digs += [0, rng.randint(0, 1)]
        eng = rng.choice(['000[0]011', '0[0]01001'])
        out.append('B:' + ''.join(map(str, y)) + '1' + ''.join(map(str, digs)) + eng)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial')
    ap.add_argument('--wl', type=int, default=2)
    ap.add_argument('--wr', type=int, default=2)
    ap.add_argument('--n', type=int, default=200)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--steps', type=int, default=3000)
    ap.add_argument('--std', default='')
    ap.add_argument('--lp', action='store_true')
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    tset = set(trans)
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    rng = random.Random(a.seed)
    real = {}
    fates = {}
    for s in starts(rng, a.n):
        q, l, h, r = RT.parse(s)
        g = RT.steps(c, q, l, h, r, a.steps)
        while True:
            try:
                t, cfg = next(g)
            except StopIteration as e:
                fates[e.value] = fates.get(e.value, 0) + 1
                break
            if t in tset and t in live:
                real.setdefault(t, cfg)
    print('fates', fates)
    print('%d live transitions, %d of them taken by real runs' % (len(live), len(real)))
    if not a.lp:
        return
    Ls, dl, commit = T.left_auto(a.wl)
    Rs, dr, erule = T.right_auto(a.wr)
    piL = T.project(c.kl, c.dl, dl); piR = T.project(c.kr, c.dr, dr)
    std = set(x for x in a.std.split(',') if x)
    FL = LPL.std_feats(c.kl, 2, c.dl, std) if std else LPL.Feats(c.kl, 2, c.dl)
    T.left_feats(FL, piL, commit)
    FR = LPL.std_feats(c.kr, 2, c.dr, std) if std else LPL.Feats(c.kr, 2, c.dr)
    T.right_feats(FR, piR, erule)
    rl = list(real)
    got = LPL.build_level(c, rl, FL, FR, verbose=True)
    if got is None:
        print('no level on the real transitions')
        return
    lev, st = got
    print('a level strict on %d of %d real' % (len(st), len(rl)))
    sset = set(st)
    for t in rl:
        if t not in sset:
            cfg = real[t]
            print('  not strict', T.show(c, t), RT.show(*cfg))


if __name__ == '__main__':
    main()
