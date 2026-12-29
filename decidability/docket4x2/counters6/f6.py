#!/usr/bin/env python3
"""T10 `0LA1LB_0RC1RB_1LA0RD_0RB---`: side automata that parse units from the wall, and zone
features for an LP counter level (`../../targets/4x2-counters4.md`, counters6 section).

Left automaton (read from the far left): the unit parse `z 0 d e` from the last `11`
(`PH`), whether a zone has been read since it, times a window of the last `WL` cells.
Right automaton (read from the far right): whether a 1 has been read, times a window of the
last `WR` cells (the ones nearest the head).

Left features, reset at a wall: `Pt = 2^(digits) - 1`, `Q = sum over zones of 2^(digits after
it)`, `Nz` the zones, `P1t = 2^(digits before the first zone) - 1`.
Right features, for each phase `U` (a unit's first cell), `D` (a digit), `C` (a check) of the
half-tape's first cell, up to the first wall: `V` the Horner value of the digits, `S` the sum
over zones of the value of the digits from the zone's unit, `N` the zones, `CV` the complement
of the digits before the first zone, `PZt = 2^(those digits) - 1`.
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters5'))

SPEC = '0LA1LB_0RC1RB_1LA0RD_0RB---'
CLOSED = os.path.join(HERE, '..', 'triage', 'sets', SPEC + '.evctr2')

# left phases: the phase of the next cell to be read
BL, U, Z, W, DG, C0, C1, E = range(8)
PNAME = ['BL', 'U', 'Z', 'W', 'D', 'C0', 'C1', 'E']
PT = {BL: (BL, Z), U: (DG, Z), Z: (DG, W), W: (DG, W), DG: (C0, C1), C0: (U, E), C1: (U, W), E: (DG, W)}


def build_auto(step, start):
    st = [start]; idx = {start: 0}; d = []
    i = 0
    while i < len(st):
        s = st[i]
        for x in (0, 1):
            t = step(s, x)
            if t not in idx:
                idx[t] = len(st); st.append(t)
            d.append(idx[t])
        i += 1
    return st, d


def left_auto(wl):
    def step(s, x):
        ph, zs, win = s
        ph2 = PT[ph][x]
        zs2 = 0 if ph2 == W else (1 if (ph == Z and x == 0) else zs)
        if ph == BL and x == 0:
            zs2 = 0
        win2 = (win[1:] + (x,)) if wl else ()
        return (ph2, zs2, win2)
    return build_auto(step, (BL, 0, (0,) * wl))


def right_auto(wr):
    def step(s, x):
        seen, win = s
        return (seen or x, (win[1:] + (x,)) if wr else ())
    return build_auto(step, (0, (0,) * wr))


# the phase of the cell after a head cell of phase ph holding s, on the right
RMAP = {BL: 'U', U: 'U', Z: 'Z', W: 'W', DG: 'D', C0: 'C0', C1: 'C1', E: 'E'}


def rphase(ph, s):
    return RMAP[PT[ph][s]]


class Proj:
    def __init__(self, F, pi, states):
        self.F, self.pi, self.states = F, pi, states
        self.names = F.names

    def add(self, name, rule):
        pi, st = self.pi, self.states
        self.F.add(name, lambda a, x, a2, I: rule(st[pi[a]], x, st[pi[a2]], I))


def lrules(F):
    """Left features over `left_auto` states (ph, zs, win)."""
    def reset(a2):
        return a2[0] == W

    def pt(a, x, a2, I):
        if reset(a2):
            return {}
        if a[0] == DG:
            return {I['Pt']: 2, 0: 1}
        return {I['Pt']: 1}

    def q(a, x, a2, I):
        if reset(a2):
            return {}
        if a[0] == DG:
            return {I['Q']: 2}
        if a[0] in (U, BL) and x == 1:
            return {I['Q']: 1, 0: 1}
        return {I['Q']: 1}

    def nz(a, x, a2, I):
        if reset(a2):
            return {}
        if a[0] in (U, BL) and x == 1:
            return {I['Nz']: 1, 0: 1}
        return {I['Nz']: 1}

    def p1(a, x, a2, I):
        if reset(a2):
            return {}
        if a[0] == DG and not a[1]:
            return {I['P1t']: 2, 0: 1}
        return {I['P1t']: 1}
    F.add('Pt', pt); F.add('Q', q); F.add('Nz', nz); F.add('P1t', p1)


RPH = ('U', 'Z', 'D', 'C0', 'C1', 'E', 'W')
RNEXT = {'U': ('D', 'Z'), 'Z': ('D', 'W'), 'W': ('D', 'W'), 'D': ('C0', 'C1'), 'C0': ('U', 'E'),
         'C1': ('U', 'W'), 'E': ('D', 'W')}


def rrules(F, which=('V', 'S', 'N', 'CV', 'PZt')):
    """Right features over `right_auto` states (seen, win); `b` describes the old half-tape `w`
    (its first cell is `b[1][-1]`), the new one is `x w`. A feature `Xp` is the value of the
    half-tape parsed with its first cell in phase `p`. `V`, `S`, `N` run through walls (a wall
    is a unit with a long zone); `CV`, `PZt` stop at the first zone or wall."""
    def w0(b):
        return b[1][-1] if b[1] else 0
    for nm in which:
        for ph in RPH:
            def rule(b, x, b2, I, nm=nm, ph=ph):
                seen = b[0]
                p2 = RNEXT[ph][x]
                zone = ph == 'U' and x == 1 and w0(b) == 0
                out = {I[nm + p2]: 1}
                if nm == 'V' and ph == 'D':
                    out = {I['V' + p2]: 2}
                    if x == 1:
                        out[0] = 1
                if nm == 'S' and zone:
                    out = {I['S' + p2]: 1, I['V' + p2]: 1}
                if nm == 'N' and zone:
                    out = {I['N' + p2]: 1, 0: 1}
                if nm in ('CV', 'PZt'):
                    if ph == 'Z' and x == 0:
                        return {}
                    if (ph == 'U' and x == 1) or (ph in ('C1', 'E') and x == 1):
                        return {}
                    if ph == 'D':
                        out = {I[nm + p2]: 2}
                        if (nm == 'CV' and x == 0 and seen) or (nm == 'PZt' and (seen or x == 1)):
                            out[0] = 1
                return out
            F.add(nm + ph, rule)


# ---------------------------------------------------------------- direct evaluation, for tests

def parse_right(w, ph):
    """Cells of w (nearest first) parsed from phase ph: list of (kind, i), kind z (zone),
    w (wall cell), d0/d1 (digit), c (check)."""
    out = []
    n = len(w)
    get = lambda j: w[j] if j < n else 0
    for i in range(n):
        x = get(i)
        if ph == 'U' and x == 1:
            out.append(('z' if get(i + 1) == 0 else 'w', i))
        elif ph in ('Z', 'W', 'C1', 'E') and x == 1:
            out.append(('w', i))
        elif ph == 'D':
            out.append(('d%d' % x, i))
        elif ph in ('C0', 'C1'):
            out.append(('c', i))
        ph = RNEXT[ph][x]
    return out


def direct_right(w, ph):
    us = parse_right(w, ph)
    last1 = max([i for i, x in enumerate(w) if x] + [-1])
    digits = [(k, i) for k, i in us if k[0] == 'd']
    V = sum((1 << j) for j, (k, i) in enumerate(digits) if k == 'd1')
    S = 0; N = 0
    for k, i in us:
        if k == 'z':
            N += 1
            ds = [(kk, ii) for kk, ii in digits if ii > i]
            S += sum((1 << j) for j, (kk, ii) in enumerate(ds) if kk == 'd1')
    CV = 0; PZ = 0
    lead = 0
    if ph in ('Z', 'W'):
        if ph == 'Z' and (not w or w[0] == 0):
            us = []
        while lead < len(us) and us[lead][0] == 'w' and us[lead][1] == lead:
            lead += 1
    for k, i in us[lead:]:
        if k in ('z', 'w'):
            break
        if k[0] == 'd':
            if i > last1:
                break
            if k == 'd0':
                CV += 1 << PZ
            PZ += 1
    return dict(V=V, S=S, N=N, CV=CV, PZt=(1 << PZ) - 1)


def eval_right(F, d, states, w):
    """Features of right half w (nearest first) by the automaton."""
    import numpy as np
    M = F.matrices()
    D = len(F.names)
    v = np.zeros(D, dtype=object); v[0] = 1
    b = 0
    for x in reversed(w):
        v = M[(b, x)].dot(v)
        b = d[b * 2 + x]
    return {nm: v[i] for i, nm in enumerate(F.names)}


if __name__ == '__main__':
    import random
    import lplevels as LPL
    st, d = right_auto(3)
    F = LPL.Feats(len(st), 2, d)
    rrules(Proj(F, list(range(len(st))), st))
    rng = random.Random(1)
    bad = 0
    for _ in range(3000):
        w = [rng.randint(0, 1) if rng.random() < 0.8 else 0 for _ in range(rng.randint(0, 25))]
        while w and w[-1] == 0:
            w.pop()
        got = eval_right(F, d, st, w)
        for ph in RPH:
            exp = direct_right(w, ph)
            for nm, val in exp.items():
                if got[nm + ph] != val:
                    bad += 1
                    if bad < 10:
                        print('mismatch', w, ph, nm, got[nm + ph], val)
    print('right features: %d mismatches' % bad)
    lst, ld = left_auto(3)
    print('left states %d, right states %d' % (len(lst), len(st)))


def direct_left(cells):
    """cells in reading order (far left first). Returns the left features."""
    ph = BL; Pt = Q = Nz = P1t = 0; zs = 0
    for i, x in enumerate(cells):
        ph2 = PT[ph][x]
        if ph2 == W:
            Pt = Q = Nz = P1t = 0; zs = 0
        else:
            if ph == DG:
                Pt = 2 * Pt + 1; Q = 2 * Q
                if not zs:
                    P1t = 2 * P1t + 1
            if ph in (U, BL) and x == 1:
                Q += 1; Nz += 1
            if ph == Z and x == 0:
                zs = 1
        ph = ph2
    return dict(Pt=Pt, Q=Q, Nz=Nz, P1t=P1t)


def eval_left(F, d, states, cells):
    import numpy as np
    M = F.matrices()
    D = len(F.names)
    v = np.zeros(D, dtype=object); v[0] = 1
    a = 0
    for x in cells:
        v = v.dot(M[(a, x)].T) if False else M[(a, x)].dot(v)
        a = d[a * 2 + x]
    return {nm: v[i] for i, nm in enumerate(F.names)}


def _test_left():
    import random
    import lplevels as LPL
    st, d = left_auto(3)
    F = LPL.Feats(len(st), 2, d)
    lrules(Proj(F, list(range(len(st))), st))
    rng = random.Random(2); bad = 0
    for _ in range(3000):
        cells = [rng.randint(0, 1) for _ in range(rng.randint(0, 25))]
        while cells and cells[0] == 0:
            cells.pop(0)
        got = eval_left(F, d, st, cells); exp = direct_left(cells)
        for nm, v in exp.items():
            if got[nm] != v:
                bad += 1
                if bad < 5:
                    print('left mismatch', cells, nm, got[nm], v)
    print('left features: %d mismatches' % bad)
