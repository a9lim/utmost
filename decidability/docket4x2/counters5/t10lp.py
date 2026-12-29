#!/usr/bin/env python3
"""T10 `0LA1LB_0RC1RB_1LA0RD_0RB---` by T15's route: side automata with windows, the sweep over
the hand closed set `triage/sets/<T10>.evctr2`, then LP levels over counter features.

    t10lp.py OUT [--wl K] [--wr K] [--time S] [--keep PARTIAL] [--partial PARTIAL]

Sides: left, the unit parse of `counters3/t10.py` (`1^a 0 d e` from the far left, reset at a
solid run) times the last `wl` cells; right, run lengths (`0=1.1,1=3.2`) times the last `wr`.
Features: `counters3/t10.py`'s (`Pt`, `L` on the left; `VZ, VD, VE`, the complement of the
digits ahead in each alignment of the unit, on the right), read through the certificate's
states.
"""
import argparse, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters3'))
import lplevels as LPL, lpneed as LN, runsides as RS, psides as P
from t15lp import product, project
import t10 as T10

SPEC = T10.SPEC
U = os.environ.get('UTMOST', os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost'))
CLOSED = T10.CLOSED
RRUNS = '0=1.1,1=3.2'


class Proj:
    """A feature set whose rules see our own automaton's states through `pi`."""
    def __init__(self, F, pi):
        self.F, self.pi = F, pi
        self.names = F.names

    def add(self, name, rule):
        pi = self.pi
        self.F.add(name, lambda a, x, a2, I: rule(pi[a], x, pi[a2], I))


def sweep(dl, dr, time, keep):
    with tempfile.TemporaryDirectory() as tmp:
        sides = os.path.join(tmp, 'sides.txt'); part = keep or os.path.join(tmp, 'partial.txt')
        open(sides, 'w').write('%d\t%d\t%s\t%s\n' % (len(dl) // 2, len(dr) // 2,
                                                     ','.join(map(str, dl)), ','.join(map(str, dr))))
        env = dict(os.environ, UTMOST_RANK_SIDES=sides, UTMOST_RANK_PARTIAL=part)
        r = subprocess.run([U, 'rank', SPEC, '--sweep', '--threads', '1', '--time-limit', str(time),
                            '--closed', '@' + CLOSED], env=env, capture_output=True, text=True)
        print('\n'.join(r.stdout.strip().split('\n')[-2:]), flush=True)
        return open(part).read().strip('\n').split('\n')[-1]


def feats(c, mine_l, mine_r, std=(), which=None):
    which = which or os.environ.get('T10FEATS', '1')
    FL = LPL.std_feats(c.kl, 2, c.dl, set(std)) if std else LPL.Feats(c.kl, 2, c.dl)
    FR = LPL.std_feats(c.kr, 2, c.dr, set(std)) if std else LPL.Feats(c.kr, 2, c.dr)
    lr, rr = (T10.lrules, T10.rrules) if which == '1' else (lrules2, rrules2)
    lr(Proj(FL, project(c.kl, c.dl, mine_l)))
    rr(Proj(FR, project(c.kr, c.dr, mine_r)))
    return FL, FR


def levels(c, FL, FR, verbose=True):
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    print('%d x %d, %d levels, %d live, %d needed' % (c.kl, c.kr, len(c.levels), len(live),
                                                     sum(1 for t in live if t in need)), flush=True)
    while any(t in need for t in live):
        lev = LN.build(c, live, need, FL, FR, verbose=verbose)
        if lev is None:
            break
        lev = LPL.compress(c, lev)
        live = [t for t in live if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        print('  level %d: d=%d max %d, %d needed left' % (len(c.levels), lev['d'], max(lev['w']),
                                                         sum(1 for t in live if t in need)), flush=True)
    return [t for t in live if t in need], trans


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out'); ap.add_argument('--wl', type=int, default=3); ap.add_argument('--wr', type=int, default=3)
    ap.add_argument('--time', default='300'); ap.add_argument('--keep'); ap.add_argument('--partial')
    ap.add_argument('--std', default='')
    a = ap.parse_args()
    mine_l = product(T10.DL, P.window_auto(a.wl)) if a.wl else T10.DL
    mine_r = product(product(T10.DR, RS.auto(RRUNS)[1]), P.window_auto(a.wr)) if a.wr else product(T10.DR, RS.auto(RRUNS)[1])
    line = open(a.partial).read().strip('\n').split('\n')[-1] if a.partial else sweep(mine_l, mine_r, a.time, a.keep)
    c = LPL.Cert(line)
    FL, FR = feats(c, T10.DL, T10.DR, [x for x in a.std.split(',') if x])
    left, trans = levels(c, FL, FR)
    if left:
        print('no rank: %d needed left' % len(left))
        sys.exit(1)
    c.levels.append(LN.frontier_level(c))
    assert LPL.check(c, trans)
    open(a.out, 'a').write(c.line() + '\n')
    print('RANK: %d levels' % len(c.levels))



def lrules2(F):
    """`t10.py`'s left features and `nf`, the fragile B-zones (a single 1, then the separator)
    since the last reset."""
    T10.lrules(F)
    F1 = {T10.Z1FC, T10.Z1FD}
    def nf(a, x, a2, I):
        if a2 == T10.Z1S:
            return {}
        if a in F1 and x == 0:
            return {I['nf']: 1, 0: 1}
        return {I['nf']: 1}
    F.add('nf', nf)


def rrules2(F):
    """`t10.py`'s right features and the fragile B-zones ahead in each alignment of the unit
    (`NZ` at a B-zone, `NZ1` after one 1 of it, `NZs` after two or more, `ND` at the digit,
    `NE` at the check; nothing counts past a check 1, where the run halts)."""
    T10.rrules(F)
    F.add('NZ', lambda b, x, b2, I: {I['NZ1']: 1} if x else {I['ND']: 1})
    F.add('NZ1', lambda b, x, b2, I: {I['NZs']: 1} if x else ({I['ND']: 1, 0: 1} if b == 1 else {I['ND']: 1}))
    F.add('NZs', lambda b, x, b2, I: {I['NZs']: 1} if x else {I['ND']: 1})
    F.add('ND', lambda b, x, b2, I: {I['NE']: 1})
    F.add('NE', lambda b, x, b2, I: {} if x else {I['NZ']: 1})


if __name__ == '__main__':
    main()
