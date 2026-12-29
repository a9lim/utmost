#!/usr/bin/env python3
"""T10: front.py's pipeline (sweep levels, then an F level for the frontier, then the number),
with a right automaton that also knows whether a sweep from the head reaches the blank
(`../../targets/4x2-counters4.md`, counters7 section 3).

Right state: (seen, last WR cells, (R0, R1, R2)) with Ri = the grammar `1 | 010` from the i-th
cell of the right half-tape passes its last 1 (true on a blank rest). With it a class knows
whether the sweep it is in will C-cross the top, so a level can hold credit for the crossing.

    reach.py [--wl K] [--wr K] [--time S] [--real N] [--partial FILE] [--keep FILE]
"""
import argparse, os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
C6 = os.path.join(HERE, '..', 'counters6')
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, C6)
sys.path.insert(0, os.path.join(HERE, '..', 'counters5'))
import lplevels as LPL, lpneed as LN
from t15lp import project
import f6, t10run as TR, lexc, front as FR6


def right_auto(wr):
    assert wr >= 2

    def step(s, x):
        seen, win, R = s
        r0, r1 = win[-1], win[-2]
        seen2 = seen or x
        if not seen2:
            n0 = 1
        elif x == 1:
            n0 = R[0]
        else:
            n0 = 1 if (r0 == 1 and r1 == 0 and R[2]) else 0
        return (seen2, win[1:] + (x,), (n0, R[0], R[1]))
    return f6.build_auto(step, (0, (0,) * wr, (1, 1, 1)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--wl', type=int, default=3); ap.add_argument('--wr', type=int, default=3)
    ap.add_argument('--time', default='300'); ap.add_argument('--partial'); ap.add_argument('--keep')
    ap.add_argument('--real', type=int, default=0); ap.add_argument('--steps', type=int, default=4000)
    ap.add_argument('--show', type=int, default=20); ap.add_argument('--out')
    a = ap.parse_args()
    lst, ldd = FR6.left_auto(a.wl); rst, rdd = right_auto(a.wr)
    print('sides: %d left, %d right' % (len(lst), len(rst)), flush=True)
    line = open(a.partial).read().strip('\n').split('\n')[-1] if a.partial else TR.sweep(ldd, rdd, a.time, a.keep)
    c = LPL.Cert(line)
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    print('%d x %d, %d levels, %d live, %d needed' % (c.kl, c.kr, len(c.levels), len(live),
                                                     sum(1 for t in live if t in need)), flush=True)
    import realtr as RT, t15lp as T
    cur = list(live); rt = {}
    if a.real:
        rng = random.Random(1)
        starts = [TR.struct_start(rng) for _ in range(a.real)]
        rt = TR.real_transitions(c, set(live), starts, a.steps)
        cur = list(rt)
        print('%d real live transitions, %d needed' % (len(cur), sum(1 for t in cur if t in need)))

    def rfront(t):
        aa, q, s_, b = c.decode(t[1])
        return t[0] and s_ == 0 and b == 0
    front = set(t for t in cur if rfront(t) and t in need)
    print('%d right frontier steps' % len(front), flush=True)
    FLf, FRf, _, _ = FR6.featsF(c, lst, ldd, rst, rdd)
    cmf = {x: list(range(len(FRf.names))) for x in range(c.kl)}
    while front & set(cur):
        lev, stuck = TR.build(c, cur, front, FLf, FRf, cmf, verbose=True)
        if lev is None:
            print('F stuck: %d frontier steps' % len(stuck))
            for t in stuck[:a.show]:
                print('   ', T.show(c, t), RT.show(*rt[t]) if a.real else '')
            break
        lev = LPL.compress(c, lev)
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        print('  F level %d: d=%d max %d, %d frontier left' % (len(c.levels), lev['d'], max(lev['w']),
                                                              len(front & set(cur))), flush=True)
    FLx, FRx, _, _ = FR6.featsLex(c, lst, ldd, rst, rdd)
    cmx = {x: list(range(len(FRx.names))) for x in range(c.kl)}
    while any(t in need for t in cur):
        lev, stuck = TR.build(c, cur, need, FLx, FRx, cmx, verbose=True)
        if lev is None:
            print('lex stuck: %d needed' % len(stuck))
            for t in stuck[:a.show]:
                print('   ', T.show(c, t), RT.show(*rt[t]) if a.real else '')
            break
        lev = LPL.compress(c, lev)
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        print('  lex level %d: d=%d max %d, %d needed left' % (len(c.levels), lev['d'], max(lev['w']),
                                                              sum(1 for t in cur if t in need)), flush=True)
    left = [t for t in cur if t in need]
    if left:
        print('no rank: %d needed left' % len(left)); sys.exit(1)
    if a.real:
        print('real runs rank'); return
    c.levels.append(LN.frontier_level(c))
    assert LPL.check(c, trans)
    if a.out:
        open(a.out, 'a').write(c.line() + '\n')
    print('RANK: %d levels' % len(c.levels))


if __name__ == '__main__':
    main()
