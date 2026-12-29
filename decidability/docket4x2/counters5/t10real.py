#!/usr/bin/env python3
"""T10: do the real class transitions rank over the counter features? Structured starts
(`counters3/t10ovf.py`: header `11`, units `1^a 0 d e` with random fragile and solid zones and
check cells, optional sentinel) and random short configurations; LP levels over them alone, and
single culprits among the random ones.

    t10real.py PARTIAL [--n N] [--random R] [--culprits]
"""
import argparse, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters3'))
import lplevels as LPL, lpneed as LN, realtr as RT
import t10lp as TL
import t10 as T10
from culprits import runs, ranks


def start(rng):
    n = rng.randint(1, 10)
    pf, ps, pe = rng.choice([0.05, 0.15, 0.3]), rng.choice([0, 0.05, 0.15]), rng.choice([0, 0.02, 0.1])
    t = [1, 1]
    for _ in range(n):
        r = rng.random()
        a = 1 if r < pf else (2 if r < pf + ps else 0)
        t += [1] * a + [0, rng.randint(0, 1), 1 if rng.random() < pe else 0]
    if rng.random() < 0.5:
        t += [1, 0, 1]
    return (1, [], t[0], t[1:])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('--n', type=int, default=300)
    ap.add_argument('--random', type=int, default=0); ap.add_argument('--culprits', action='store_true')
    ap.add_argument('--steps', type=int, default=6000); ap.add_argument('--std', default='')
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    FL, FR = TL.feats(c, T10.DL, T10.DR, [x for x in a.std.split(',') if x])
    rng = random.Random(1)
    base = {}
    for ts in runs(c, live, [start(rng) for _ in range(a.n)], a.steps):
        for t, v in ts.items():
            base.setdefault(t, v)
    print('%d live, %d real from structured starts, %d needed' % (len(live), len(base), sum(1 for t in base if t in need)))
    cur = list(base); k = 0
    while any(t in need for t in cur):
        lev = LN.build(c, cur, need, FL, FR, verbose=True)
        if lev is None:
            break
        k += 1
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
    stuck = [t for t in cur if t in need]
    print('structured: %d levels, %d needed stuck' % (k, len(stuck)))
    for t in stuck[:12]:
        print('   ', RT.show(*base[t]))
    if a.random:
        rng2 = random.Random(5); cfgs = []
        for _ in range(a.random):
            span = rng2.randint(4, 30); cells = [rng2.randint(0, 1) for _ in range(span)]; p = rng2.randrange(span)
            cfgs.append((rng2.randrange(4), list(reversed(cells[:p])), cells[p], cells[p + 1:]))
        rr = runs(c, live, cfgs, 20000)
        ts = dict(base)
        for r in rr:
            for t, v in r.items():
                ts.setdefault(t, v)
        print('with %d random: %d real, ranks %s' % (a.random, len(ts), ranks(c, ts, need, FL, FR)))
        if a.culprits:
            for i, r in enumerate(rr):
                if not [t for t in r if t not in base]:
                    continue
                ts = dict(base); ts.update({t: v for t, v in r.items() if t not in ts})
                if not ranks(c, ts, need, FL, FR):
                    print('culprit', RT.show(*cfgs[i]), flush=True)


if __name__ == '__main__':
    main()
