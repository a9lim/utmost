#!/usr/bin/env python3
"""survey.py: step potentials over the open (4, 2) holes (steppot lane, 2026-12-29).

A step potential, oriented to the left (L), is

    Psi = c * sum_i f(i) b^-i + kappa(q) b^-p,

with f the tape, p the head, q the state, b > 1 the base and c in {+1, -1, 0} (the tape term
counts 1s, counts 0s, or is absent). A step (q, s) -> (w, d, q') at p changes Psi by exactly

    b^-p * (c (w - s) + kappa(q') b^-d - kappa(q)),

on every tape, so Psi falls by at least eps * b^-p at every step iff the bracket is <= -eps for
each of the machine's non-halting transitions. That is an LP in kappa and eps; this script solves
it exactly (vertex enumeration in Fractions) and keeps the maximal margin eps. Oriented to the
right (R) is the mirror: weights b^i, the bracket c (w - s) + kappa(q') b^d - kappa(q).

What an L potential gives: while the head stays at cells >= z, Psi is bounded below, so the
steps the run takes at cells <= z + L number at most C b^L, for a constant C from the
certificate (lean/Utmost/StepPotential.lean). A run that never halts and never goes below z
drifts right. An R potential: the same with left and right swapped.

Output: one row per hole and orientation, the margin at b = 2 for c = +1 and c = -1, kappa at
the optimum, which bases on a grid admit a potential, and the low-cell table conditions of
lean/Utmost/LowCell.lean (Cond, IsoCond and their mirrors).

    python3 survey.py [--tsv OUT] [MACHINE ...]     (default: decidability/data/4x2-holes-left.tsv)
"""
import itertools, os, sys
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', '..', 'data')


def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            tm[q, x] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm


def reflect(tm):
    return {k: (None if a is None else (a[0], -a[1], a[2])) for k, a in tm.items()}


def solve(A, b):
    """Solve the square system A x = b exactly; None if singular."""
    n = len(A)
    M = [list(map(F, A[i])) + [F(b[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col] / M[col][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][n] / M[i][i] for i in range(n)]


def rows(tm, c, base, m=4):
    """Constraint rows a.x <= rhs over x = (kappa_0 .. kappa_{m-1}, eps), orientation L:
    c (w - s) + kappa(q') b^-d - kappa(q) + eps <= 0."""
    out = []
    for (q, s), a in tm.items():
        if a is None:
            continue
        w, d, q2 = a
        r = [F(0) if isinstance(base, (int, F)) else 0.0] * (m + 1)
        r[q2] += (F(base) if isinstance(base, (int, F)) else base) ** (-d)
        r[q] -= 1
        r[m] = F(1)
        out.append((r, -c * (w - s), (q, s)))
    return out


def best(tm, c, base, box=F(1000), m=4):
    """Max eps over the LP with |kappa| <= box (and eps <= box). Returns (eps, kappa, boxed)."""
    R = rows(tm, c, base, m)
    cons = [(r, rhs) for r, rhs, _ in R]
    for q in range(m):
        e = [F(0)] * (m + 1); e[q] = F(1); cons.append((e, box))
        e = [F(0)] * (m + 1); e[q] = F(-1); cons.append((e, box))
    e = [F(0)] * (m + 1); e[m] = F(1); cons.append((e, box))
    bestv = None
    for sub in itertools.combinations(range(len(cons)), m + 1):
        x = solve([cons[i][0] for i in sub], [cons[i][1] for i in sub])
        if x is None:
            continue
        if all(sum(a * y for a, y in zip(r, x)) <= rhs for r, rhs in cons):
            if bestv is None or x[m] > bestv[m]:
                bestv = x
    if bestv is None:
        return None
    boxed = any(abs(v) == box for v in bestv)
    return bestv[m], bestv[:m], boxed


def feasible(tm, c, base, m=4):
    """Floating-point check (HiGHS) that some kappa gives eps >= 1e-6 (|kappa| <= 1000)."""
    R = rows(tm, c, float(base), m)
    A = np.array([[float(x) for x in r] for r, _, _ in R])
    b = np.array([float(rhs) for _, rhs, _ in R])
    res = linprog(-np.eye(m + 1)[m], A_ub=A, b_ub=b, bounds=[(-1000, 1000)] * m + [(None, 1)],
                  method='highs')
    return res.status == 0 and -res.fun > 1e-6


def brackets(tm, c, base, kappa):
    out = {}
    for (q, s), a in tm.items():
        if a is None:
            continue
        w, d, q2 = a
        out[q, s] = c * (w - s) + kappa[q2] * F(base) ** (-d) - kappa[q]
    return out


def cond(tm):
    """LowCell.Cond: every state entered by a left move moves right only on a 1, writing 0."""
    ent = {a[2] for a in tm.values() if a and a[1] == -1}
    for q in ent:
        for s in range(2):
            a = tm[q, s]
            if a and a[1] == 1 and not (s != 0 and a[0] == 0):
                return False
    return True


def isocond(tm):
    """LowCell.IsoCond: a right move writing 1 enters a state whose right moves write 0."""
    for a in tm.values():
        if a and a[1] == 1 and a[0] != 0:
            for s in range(2):
                b = tm[a[2], s]
                if b and b[1] == 1 and b[0] != 0:
                    return False
    return True


HEADER = '''# Step potentials over the open (4, 2) holes (steppot lane, 2026-12-29; decidability/docket4x2/steppot/survey.py,
# notes decidability/targets/4x2-steppot.md). side L: Psi = c sum_i f(i) b^-i + kappa(q) b^-p, heavy toward low cells;
# while the head stays at cells >= z the steps at cells <= z + L number at most C b^(L+1) (Utmost.StepPotential), so
# a run that neither halts nor goes below z drifts right. side R: the mirror (weights b^i, confined to cells <= z).
# c: +1 the tape term counts 1s, -1 it counts 0s. eps: the largest margin at b = 2 (Psi falls by eps b^-p at every
# step, every tape), exact; kappa (A, B, C, D) at that optimum, '-' if none at b = 2. bases: the b on the grid
# 1.125, 1.25, ..., 8 that admit one (HiGHS, eps >= 1e-6). pure: a potential with c = 0 at b = 2. cond, iso:
# LowCell.Cond / IsoCond on that side (for R, of the reflected table: CondR, IsoCondR). Every row with cond has a
# potential on that side at b = 4 (StepPotential.condCert: kappa -8 on states entered by a left move, 28 elsewhere,
# tape weight 20); the survey shows the smallest grid base.
'''

GRID = [F(k, 8) for k in range(9, 65)]  # 1.125 .. 8


def labels():
    lab = {}
    p = os.path.join(DATA, '4x2-narrow-exempt.tsv')
    if os.path.exists(p):
        for line in open(p):
            if line.startswith('#') or line.startswith('rank'):
                continue
            f = line.split('\t')
            lab.setdefault(f[1], []).append('#' + f[0])
    p = os.path.join(HERE, '..', '..', 'targets', '4x2-triage.md')
    if os.path.exists(p):
        for line in open(p):
            if line.startswith('| T') and '`' in line:
                f = [x.strip() for x in line.split('|')]
                if f[1] not in lab.get(f[2].strip('`'), []):
                    lab.setdefault(f[2].strip('`'), []).append(f[1])
    return lab


def fmt(x):
    return str(x) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'


def main():
    args = sys.argv[1:]
    out = None
    if args[:1] == ['--tsv']:
        out, args = args[1], args[2:]
    if args:
        ms = [(m, '-') for m in args]
    else:
        ms = [tuple(l.split()[:2]) for l in open(os.path.join(DATA, '4x2-holes-left.tsv'))
              if not l.startswith('#') and l.strip()]
    lab = labels()
    hdr = ['machine', 'group', 'labels', 'side', 'c', 'eps', 'kappa', 'bases', 'pure', 'cond', 'iso']
    lines = ['\t'.join(hdr)]
    for m, g in ms:
        tm0 = parse(m)
        for side, tm in (('L', tm0), ('R', reflect(tm0))):
            co, iso = cond(tm), isocond(tm)
            pure = best(tm, 0, 2)
            pure_ok = pure is not None and pure[0] > 0
            for c in (1, -1):
                r = best(tm, c, 2)
                eps, kap, boxed = r if r else (None, None, None)
                bases = [b for b in GRID if feasible(tm, c, b)]
                if bases:
                    lo, hi = min(bases), max(bases)
                    bs = f'{float(lo):.3g}-{float(hi):.3g}' + ('' if len(bases) == GRID.index(hi) - GRID.index(lo) + 1 else '(gaps)')
                else:
                    bs = '-'
                ok = eps is not None and eps > 0
                row = [m, g, ','.join(lab.get(m, [])) or '-', side, '+1' if c == 1 else '-1',
                       ('unb' if boxed else fmt(eps)) if ok else '-',
                       ','.join(fmt(k) for k in kap) if ok and not boxed else '-',
                       bs, 'pure' if pure_ok else '-', 'cond' if co else '-', 'iso' if iso else '-']
                lines.append('\t'.join(row))
    text = '\n'.join(lines) + '\n'
    if out:
        text = HEADER + text
        open(out, 'w').write(text)
    sys.stdout.write(text)


if __name__ == '__main__':
    main()
