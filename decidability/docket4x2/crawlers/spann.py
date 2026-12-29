#!/usr/bin/env python3
"""Potentials that never rise outside a closed set, for `Utmost/Span.lean` with a marked set N.

    spann.py SPEC CLOSED LEFT RIGHT [--out CERTS] [--slack]

CLOSED is a file of patterns (`utmost rank --closed @FILE`), the closed set N; LEFT and RIGHT are
side-automaton specs of `sides.py`. `utmost rank` (with UTMOST_RANK_SIDES and UTMOST_RANK_PARTIAL)
writes the product of N's automata with LEFT and RIGHT and N's marks on it; then one LP over the
weights and class numbers of `Span.Pot`, one inequality per class transition between unmarked
classes, exactly as `Span.checkRight` and `Span.checkLeft` state them. A solution is scaled to
integers and checked exactly. With --slack, an infeasible LP is solved again with a slack per
inequality and the transitions that need one are printed.
"""
import os, subprocess, sys, tempfile
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
U = os.environ.get('UTMOST') or os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost')
sys.path.insert(0, HERE)
import sides as S

M_, N_ = 4, 2


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(N_):
            c = row[3 * s:3 * s + 3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T


def product(spec, closed, left, right):
    with tempfile.TemporaryDirectory() as tmp:
        sf = os.path.join(tmp, 'sides'); pf = os.path.join(tmp, 'part')
        open(sf, 'w').write(S.line(left, right))
        env = dict(os.environ, UTMOST_RANK_SIDES=sf, UTMOST_RANK_PARTIAL=pf)
        args = [U, 'rank', spec, '--time-limit', '1', '--threads', '1']
        if closed:
            args += ['--closed', '@' + closed]
        r = subprocess.run(args, env=env, capture_output=True, text=True)
        if not os.path.exists(pf):
            raise SystemExit('no partial line: ' + (r.stdout + r.stderr)[-500:])
        f = open(pf).readline().rstrip('\n').split('\t')
    kL, kR = int(f[1]), int(f[2])
    dL = [int(x) for x in f[3].split(',')]
    dR = [int(x) for x in f[4].split(',')]
    v = int(f[5], 16)
    nonhalt = [(v >> i) & 1 == 1 for i in range(kL * M_ * N_ * kR)]
    return dict(spec=spec, kL=kL, kR=kR, dL=dL, dR=dR, bits=v, nonhalt=nonhalt)


def cls(c, a, q, s, b):
    return ((a * M_ + q) * N_ + s) * c['kR'] + b


def constraints(c):
    """(gain, g_dst, loss, g_src) per transition between unmarked classes: gain + g[dst] <= loss + g[src]."""
    T = parse(c['spec']); kL, kR, dL, dR, nh = c['kL'], c['kR'], c['dL'], c['dR'], c['nonhalt']
    out = []
    for q in range(M_):
        for s in range(N_):
            act = T[q, s]
            if act is None:
                continue
            w, d, q2 = act
            if d == 1:
                for a in range(kL):
                    for b2 in range(kR):
                        for x in range(N_):
                            src = cls(c, a, q, s, dR[b2 * N_ + x])
                            if nh[src]:
                                continue
                            dst = cls(c, dL[a * N_ + w], q2, x, b2)
                            if nh[dst]:
                                continue
                            out.append((('L', a, w), dst, ('R', b2, x), src))
            else:
                for a2 in range(kL):
                    for x in range(N_):
                        for b in range(kR):
                            src = cls(c, dL[a2 * N_ + x], q, s, b)
                            if nh[src]:
                                continue
                            dst = cls(c, a2, q2, x, dR[b * N_ + w])
                            if nh[dst]:
                                continue
                            out.append((('R', b, w), dst, ('L', a2, x), src))
    return out


def solve(c, slack=False):
    cons = constraints(c)
    kL, kR = c['kL'], c['kR']
    nL, nR, nG = kL * N_, kR * N_, kL * M_ * N_ * kR
    def col(key):
        if key[0] == 'L':
            return key[1] * N_ + key[2]
        if key[0] == 'R':
            return nL + key[1] * N_ + key[2]
    nv = nL + nR + nG
    rows, cols, vals = [], [], []
    for i, (gain, dst, loss, src) in enumerate(cons):
        for j, v in ((col(gain), 1), (nL + nR + dst, 1), (col(loss), -1), (nL + nR + src, -1)):
            rows.append(i); cols.append(j); vals.append(v)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(len(cons), nv))
    lb = np.ones(nv); ub = np.full(nv, np.inf)
    lb[0] = ub[0] = 0; lb[nL] = ub[nL] = 0
    lb[nL + nR:] = 0
    cost = np.concatenate([np.ones(nL + nR), np.full(nG, 1e-3)])
    if not slack:
        res = linprog(cost, A_ub=A, b_ub=np.zeros(len(cons)), bounds=list(zip(lb, ub)), method='highs')
        return res, cons
    A2 = sp.hstack([A, -sp.identity(len(cons))]).tocsr()
    cost2 = np.concatenate([np.zeros(nv), np.ones(len(cons))])
    res = linprog(cost2, A_ub=A2, b_ub=np.zeros(len(cons)),
                  bounds=list(zip(lb, ub)) + [(0, None)] * len(cons), method='highs')
    return res, cons


def integral(x, nv):
    fr = [Fraction(v).limit_denominator(10 ** 6) for v in x[:nv]]
    from math import lcm
    den = 1
    for f in fr:
        den = lcm(den, f.denominator)
    return [int(f * den) for f in fr]


def check_exact(c, P):
    kL, kR = c['kL'], c['kR']; nL, nR = kL * N_, kR * N_
    wL, wR, g = P[:nL], P[nL:nL + nR], P[nL + nR:]
    assert wL[0] == 0 and wR[0] == 0
    for a in range(kL):
        for x in range(N_):
            if (a, x) != (0, 0):
                assert c['dL'][a * N_ + x] != 0 and wL[a * N_ + x] >= 1, ('shape L', a, x)
    for b in range(kR):
        for x in range(N_):
            if (b, x) != (0, 0):
                assert c['dR'][b * N_ + x] != 0 and wR[b * N_ + x] >= 1, ('shape R', b, x)
    assert min(g) >= 0
    W = lambda k: (wL if k[0] == 'L' else wR)[k[1] * N_ + k[2]]
    for gain, dst, loss, src in constraints(c):
        assert W(gain) + g[dst] <= W(loss) + g[src], ('rise', gain, dst, loss, src)
    return wL, wR, g


def decode(c, i):
    kR = c['kR']
    b = i % kR; r = i // kR; s = r % N_; r //= N_; q = r % M_; a = r // M_
    return a, 'ABCD'[q], s, b


def main(argv):
    spec, closed, left, right = argv[:4]
    out = argv[argv.index('--out') + 1] if '--out' in argv else None
    c = product(spec, closed if closed != '-' else None, left, right)
    res, cons = solve(c)
    tag = '%s %s/%s %dx%d marked=%d cons=%d' % (spec, left, right, c['kL'], c['kR'], sum(c['nonhalt']), len(cons))
    if res.status == 0:
        nv = c['kL'] * N_ + c['kR'] * N_ + c['kL'] * M_ * N_ * c['kR']
        P = integral(res.x, nv)
        wL, wR, g = check_exact(c, P)
        print(tag, 'POTENTIAL max weight', max(wL + wR), 'max g', max(g), flush=True)
        if out:
            with open(out, 'a') as f:
                f.write('\t'.join([spec, left + '/' + right, str(c['kL']), str(c['kR']),
                                   ','.join(map(str, c['dL'])), ','.join(map(str, c['dR'])), hex(c['bits']),
                                   ','.join(map(str, wL)), ','.join(map(str, wR)), ','.join(map(str, g))]) + '\n')
        return True
    print(tag, 'none (status %d)' % res.status, flush=True)
    if '--slack' in argv:
        res, cons = solve(c, slack=True)
        nv = c['kL'] * N_ + c['kR'] * N_ + c['kL'] * M_ * N_ * c['kR']
        sl = res.x[nv:]
        print('  least total slack %.3f over %d transitions' % (sl.sum(), int((sl > 1e-9).sum())))
        for i in np.argsort(-sl)[:12]:
            if sl[i] <= 1e-9:
                break
            gain, dst, loss, src = cons[i]
            print('   %.3f %s -> %s gain %s loss %s' % (sl[i], decode(c, src), decode(c, dst), gain, loss))
    return False


if __name__ == '__main__':
    main(sys.argv[1:])
