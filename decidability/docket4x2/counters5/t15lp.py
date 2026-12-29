#!/usr/bin/env python3
"""T15 `0LB---_1RC0LC_0RD0LA_1LA0RC`: a rank whose counter level reads the digits since the break.

    t15lp.py [--wl W] [--wr W] [--time S] [--out FILE] [--keep FILE] [--std TAGS]

Side automata (`4x2-counters4.md`, counters5 §2):

- left, read from the far end: a window of the last `wl` cells, the parity of the next cell to
  leave it counted from the first 1, and weighted features over the cells that have left it:
  for each parity `p`, `c_p`, the complement of the `p`-cells as binary digits since the last
  1 on a cell of the other parity (the break), and `f_p = 2^(their number) - 1`;
- right, read from the far end: a window of the last `wr` cells and a parse of what has left
  it: junk, or an alternating run `1 0 1 0 ...` after the last `0 0` (the engine's `E-1, E-2`)
  with the number of its 1s up to 2 (the scratch cells `E-3`, `E-5`), and `e = 2^j - 1` with
  `j` the 1s after those two (the trail's digits).

They go to `utmost rank --sweep` with the hand closed set `counters4/sets/t15.ctr`
(`UTMOST_RANK_SIDES`, `UTMOST_RANK_PARTIAL`); then `lplevels.py`'s LP looks for levels over
the features above (and the standard ones named by `--std`) on what the sweep leaves.
"""
import argparse, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
sys.path.insert(0, HERE)
import lplevels as LPL
U = os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost')
SPEC = '0LB---_1RC0LC_0RD0LA_1LA0RC'
CLOSED = os.path.join(HERE, '..', 'counters4', 'sets', 't15.ctr')


# ---------------------------------------------------------------- the left automaton

def left_auto(w):
    """States: 'Z' or (act, par, win). Returns (states, trans, commit) with commit[(s, x)] =
    None or (y, parity) for the cell that leaves the window when x is read."""
    Z = 'Z'
    states = [Z]; idx = {Z: 0}; trans = {}; commit = {}
    i = 0
    while i < len(states):
        s = states[i]
        for x in (0, 1):
            if s == Z:
                if x == 0:
                    t, cm = Z, None
                elif w == 0:
                    t, cm = (True, 1, ()), (1, 0)
                else:
                    t, cm = (False, 0, (0,) * (w - 1) + (1,)), None
            else:
                act, par, win = s
                if w == 0:
                    y, nw = x, ()
                else:
                    y, nw = win[0], win[1:] + (x,)
                if act:
                    t, cm = (True, 1 - par, nw), (y, par)
                elif y == 1:
                    t, cm = (True, 1, nw), (1, 0)
                else:
                    t, cm = (False, 0, nw), None
            if t not in idx:
                idx[t] = len(states); states.append(t)
            trans[(i, x)] = idx[t]
            commit[(i, x)] = cm
        i += 1
    d = [trans[(a, x)] for a in range(len(states)) for x in (0, 1)]
    return states, d, commit


def left_feats(F, pi, commit):
    """c0, c1 (complement since the break, per parity) and f0, f1 (all-ones of as many cells)."""
    for p in (0, 1):
        def rc(a, x, a2, I, p=p):
            cm = commit[(pi[a], x)]
            if cm is None:
                return {I['c%d' % p]: 1}
            y, par = cm
            if par == p:
                out = {I['c%d' % p]: 2}
                if y == 0:
                    out[0] = 1
                return out
            return {} if y == 1 else {I['c%d' % p]: 1}
        def rf(a, x, a2, I, p=p):
            cm = commit[(pi[a], x)]
            if cm is None:
                return {I['f%d' % p]: 1}
            y, par = cm
            if par == p:
                return {I['f%d' % p]: 2, 0: 1}
            return {} if y == 1 else {I['f%d' % p]: 1}
        F.add('c%d' % p, rc)
        F.add('f%d' % p, rf)


# ---------------------------------------------------------------- the right automaton

def rparse(ps, y):
    """Parse of the committed cells, nearest last; returns (new state, e rule) with e rule one of
    'keep', 'zero', 'dbl'."""
    if ps == 'Z':
        return ('Z', 'keep') if y == 0 else ('J1', 'keep')
    if ps == 'J0':
        return (('P0', 0), 'zero') if y == 0 else ('J1', 'zero')
    if ps == 'J1':
        return ('J0', 'zero') if y == 0 else ('J1', 'zero')
    k, c = ps
    if k == 'P0':
        if y == 1:
            return ('P1', min(c + 1, 2)), ('dbl' if c >= 2 else 'keep')
        return ('P0', 0), 'zero'
    if y == 0:
        return ('P0', c), 'keep'
    return 'J1', 'zero'


def right_auto(w):
    Z = 'Z'
    states = [Z]; idx = {Z: 0}; trans = {}; erule = {}
    i = 0
    while i < len(states):
        s = states[i]
        for x in (0, 1):
            if s == Z:
                if x == 0:
                    t, er = Z, 'keep'
                elif w == 0:
                    ps, er = rparse('Z', 1)
                    t = (ps, ())
                else:
                    t, er = ('Z', (0,) * (w - 1) + (1,)), 'keep'
            else:
                ps, win = s
                if w == 0:
                    y, nw = x, ()
                else:
                    y, nw = win[0], win[1:] + (x,)
                ps2, er = rparse(ps, y)
                t = (ps2, nw)
            if t not in idx:
                idx[t] = len(states); states.append(t)
            trans[(i, x)] = idx[t]
            erule[(i, x)] = er
        i += 1
    d = [trans[(b, x)] for b in range(len(states)) for x in (0, 1)]
    return states, d, erule


def right_feats(F, pi, erule):
    def re(b, x, b2, I):
        r = erule[(pi[b], x)]
        if r == 'keep':
            return {I['e']: 1}
        if r == 'zero':
            return {}
        return {I['e']: 2, 0: 1}
    F.add('e', re)


# ---------------------------------------------------------------- plumbing

def project(k, d, mine_d):
    """The map from the certificate's side states to ours, by reading both from the far end."""
    pi = {0: 0}
    queue = [0]
    while queue:
        a = queue.pop()
        for x in (0, 1):
            a2 = d[a * 2 + x]
            s2 = mine_d[pi[a] * 2 + x]
            if a2 in pi:
                assert pi[a2] == s2, 'the certificate does not refine our automaton'
            else:
                pi[a2] = s2; queue.append(a2)
    assert len(pi) == k
    return [pi[a] for a in range(k)]


def product(d1, d2):
    """The product of two side automata (transition lists, state 0 blank), reachable part."""
    st = [(0, 0)]; idx = {(0, 0): 0}; out = []
    i = 0
    while i < len(st):
        a, b = st[i]
        for x in (0, 1):
            t = (d1[a * 2 + x], d2[b * 2 + x])
            if t not in idx:
                idx[t] = len(st); st.append(t)
            out.append(idx[t])
        i += 1
    return out


def easy(c, FL, FR, live, need, verbose=True):
    """Levels by the LP until no needed transition is left; returns the needed ones left."""
    import lpneed as LN
    while any(t in need for t in live):
        lev = LN.build(c, live, need, FL, FR, verbose=verbose)
        if lev is None:
            break
        lev = LPL.compress(c, lev)
        before = sum(1 for t in live if t in need)
        live = [t for t in live if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        print('  level %d: d=%d max %d, %d needed left' % (len(c.levels), lev['d'], max(lev['w']),
                                                         sum(1 for t in live if t in need)), flush=True)
    return live


def show(c, t):
    a, q, s, b = c.decode(t[1]); a2, q2, s2, b2 = c.decode(t[2])
    return '%s (%d,%s,%d,%d) -> (%d,%s,%d,%d)' % ('R' if t[0] else 'L', a, chr(65 + q), s, b, a2,
                                                  chr(65 + q2), s2, b2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--wl', type=int, default=2)
    ap.add_argument('--wr', type=int, default=2)
    ap.add_argument('--time', default='300')
    ap.add_argument('--out')
    ap.add_argument('--keep', help='write the sweep partial line here')
    ap.add_argument('--partial', help='start from this partial line instead of a sweep')
    ap.add_argument('--std', default='')
    ap.add_argument('--closed', default=CLOSED)
    ap.add_argument('--runs', help='also run-length sides, as runsides.py: LSPEC/RSPEC')
    a = ap.parse_args()
    Ls, dl, commit = left_auto(a.wl)
    Rs, dr, erule = right_auto(a.wr)
    print('ours: %d left, %d right states' % (len(Ls), len(Rs)), flush=True)
    sdl, sdr = dl, dr
    if a.runs:
        import runsides as RS
        ls, rs = a.runs.split('/')
        kl2, dl2 = RS.auto(ls); kr2, dr2 = RS.auto(rs)
        sdl = product(dl, dl2); sdr = product(dr, dr2)
    if a.partial:
        c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    else:
        with tempfile.TemporaryDirectory() as tmp:
            sides = os.path.join(tmp, 'sides.txt'); part = os.path.join(tmp, 'partial.txt')
            open(sides, 'w').write('%d\t%d\t%s\t%s\n' % (len(sdl) // 2, len(sdr) // 2,
                                                       ','.join(map(str, sdl)), ','.join(map(str, sdr))))
            env = dict(os.environ, UTMOST_RANK_SIDES=sides, UTMOST_RANK_PARTIAL=part)
            r = subprocess.run([U, 'rank', SPEC, '--sweep', '--threads', '1', '--time-limit', a.time,
                                '--closed', '@' + a.closed], env=env, capture_output=True, text=True)
            print(r.stdout.strip().split('\n')[-1][:300], flush=True)
            line = open(part).read().strip('\n').split('\n')[-1]
            if a.keep:
                open(a.keep, 'w').write(line + '\n')
            c = LPL.Cert(line)
    piL = project(c.kl, c.dl, dl); piR = project(c.kr, c.dr, dr)
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    print('%d x %d certificate states, %d sweep levels, %d of %d transitions left' % (
        c.kl, c.kr, len(c.levels), len(live), len(trans)), flush=True)
    std = set(x for x in a.std.split(',') if x)
    FL = LPL.std_feats(c.kl, 2, c.dl, std) if std else LPL.Feats(c.kl, 2, c.dl)
    left_feats(FL, piL, commit)
    FR = LPL.std_feats(c.kr, 2, c.dr, std) if std else LPL.Feats(c.kr, 2, c.dr)
    right_feats(FR, piR, erule)
    import lpneed as LN
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    print('%d needed left' % sum(1 for t in live if t in need), flush=True)
    live = easy(c, FL, FR, live, need)
    left = [t for t in live if t in need]
    if left:
        print('no rank: %d needed transitions left' % len(left))
        for t in left[:40]:
            print('  ', show(c, t))
        if a.out:
            open(a.out + '.partial', 'w').write(c.line() + '\n')
        sys.exit(1)
    c.levels.append(LN.frontier_level(c))
    assert LPL.check(c, trans), 'the rank fails its check'
    if a.out:
        open(a.out, 'a').write(c.line() + '\n')
    print('rank of %d levels' % len(c.levels))


if __name__ == '__main__':
    main()
