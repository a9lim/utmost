#!/usr/bin/env python3
"""Find a few random configurations whose real class transitions, with the junk counters',
leave no rank over the engine-aware features (lexicographic LP levels to the end).

    bisect.py PARTIAL [--random N]
"""
import argparse, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import lplevels as LPL, lpneed as LN, realtr as RT, swaplp as SW, t15lp as T, runsides as RS
from diag15 import starts


def runs(c, live, cfgs, steps):
    out = []
    for (q, l, h, r) in cfgs:
        ts = {}
        for t, cfg in RT.steps(c, q, l, h, r, steps):
            if t in live:
                ts.setdefault(t, cfg)
        out.append(ts)
    return out


def ranks(c, ts, need, FL, FR):
    cur = list(ts)
    for _ in range(12):
        if not any(t in need for t in cur):
            return True
        lev = LN.build(c, cur, need, FL, FR)
        if lev is None:
            return False
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
    return not any(t in need for t in cur)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('--random', type=int, default=400)
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    SW.lfeats(FL); SW.rfeats2(FR, T.project(c.kr, c.dr, RS.auto('0=3.2,1=0.1')[1]))
    rng = random.Random(1)
    junk = runs(c, live, [RT.parse(s) for s in starts(rng, 200)], 4000)
    base = {}
    for ts in junk:
        for t, v in ts.items():
            base.setdefault(t, v)
    rng2 = random.Random(5); cfgs = []
    for _ in range(a.random):
        span = rng2.randint(4, 30); cells = [rng2.randint(0, 1) for _ in range(span)]; p = rng2.randrange(span)
        cfgs.append((rng2.randrange(4), list(reversed(cells[:p])), cells[p], cells[p + 1:]))
    rr = runs(c, live, cfgs, 20000)
    def test(ix):
        ts = dict(base)
        for i in ix:
            for t, v in rr[i].items():
                ts.setdefault(t, v)
        return ranks(c, ts, need, FL, FR)
    # single culprits first
    bad = []
    for i in range(len(cfgs)):
        new = [t for t in rr[i] if t not in base]
        if not new:
            continue
        if not test([i]):
            bad.append(i)
            q, l, h, r = cfgs[i]
            print('alone breaks it: %d %s (%d new transitions)' % (i, RT.show(q, l, h, r), len(new)), flush=True)
            if len(bad) >= 6:
                break
    print('%d single culprits found' % len(bad))


if __name__ == '__main__':
    main()
