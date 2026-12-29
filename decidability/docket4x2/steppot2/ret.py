#!/usr/bin/env python3
"""ret.py: do passes between frontier visits come back to the heavy end?

    ret.py MACHINE SIDE PATTERN... [-n RUNS] [-L LEN...] [-S STEPS]

SIDE is where the frontier is (R: patterns end `[0]`, the head on a blank with blanks to its
right; L: the mirror). The machine and the patterns are reflected for SIDE = L, so the
report is always for a right frontier with the step potential heavy at the left end.

Runs start at random exempt configurations (a random word of LEN cells on the free side, the
pattern's fixed context next to the head) and go until they halt, enter evtc's closed set
(checked near the ends of the support), or STEPS steps. A *pass* is the stretch from one visit
to the exempt patterns to the next (the first from the start). Printed per LEN:

- outcomes and the most visits;
- `gapL`: the most, over passes that end at a visit, of (lowest cell of the pass) minus (the
  left end of the support when the pass began); 0 means the pass went to the left end;
- `gap0`: the same against the left end of the starting tape;
- `gapP`: the most, over those passes, of (lowest cell of the pass) minus the start cell;
- `ret0`: how many such passes stayed right of the start cell (never came back to it);
- `below`: the lowest cell of the run minus the starting left end, and how many runs went
  more than 2 cells below it (the left end moved).

Small `gapL` on every LEN is the shape where `hE` follows from a step potential heavy at the
left end (`decidability/targets/4x2-steppot.md` §7).
"""
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'narrow'))
import fmap  # noqa: E402

EVTC = os.path.join(HERE, '..', 'evtc.py')


def reflect_machine(m):
    out = []
    for row in m.split('_'):
        cells = [row[i:i + 3] for i in range(0, len(row), 3)]
        cells = [c if c[0] == '-' else c[0] + ('L' if c[1] == 'R' else 'R') + c[2] for c in cells]
        out.append(''.join(cells))
    return '_'.join(out)


def rev_side(s):
    return s.replace('.*', 'X')[::-1].replace('X', '.*')


def reflect_pat(p):
    q, rest = p.split(':', 1)
    i, j = rest.index('['), rest.index(']')
    return '%s:%s[%s]%s' % (q, rev_side(rest[j + 1:]), rest[i + 1:j], rev_side(rest[:i]))


def closed_for(m):
    txt = subprocess.run([sys.executable, EVTC, m], capture_output=True, text=True).stdout
    return [fmap.Pat(l.strip()) for l in txt.splitlines() if l.strip() and not l.startswith('#')]


def support(tape, pos):
    nz = [k for k, v in tape.items() if v]
    return min(nz + [pos]), max(nz + [pos])


def run(tm, pats, closed, W, q, tape, pos, steps):
    lo, hi = support(tape, pos)
    lo0 = lo
    p0 = pos
    ol = sum(v for k, v in tape.items() if k < pos)
    orr = sum(v for k, v in tape.items() if k > pos)
    passes = []          # (lowest cell of pass, left end at pass start)
    plo, pz = pos, lo
    mn = pos
    vis = 0
    for t in range(steps):
        if t and (ol < W or orr < W):
            if any(c.match(q, tape, pos, lo, hi, ol, orr) for c in closed):
                return 'closed', t, vis, passes, mn - lo0, p0
        x = tape.get(pos, 0)
        tr = tm[q, x]
        if tr is None:
            return 'halt', t + 1, vis, passes, mn - lo0, p0
        w, d, q = tr
        tape[pos] = w
        if d > 0:
            ol += w
            pos += 1
            orr -= tape.get(pos, 0)
        else:
            orr += w
            pos -= 1
            ol -= tape.get(pos, 0)
        if pos < lo:
            lo = pos
        if pos > hi:
            hi = pos
        mn = min(mn, pos)
        plo = min(plo, pos)
        if orr == 0 and any(p.match(q, tape, pos, lo, hi, ol, orr) for p in pats):
            vis += 1
            passes.append((plo, pz))
            plo = pos
            nz = [k for k, v in tape.items() if v]
            pz = min(nz + [pos])
    return 'run', steps, vis, passes, mn - lo0, p0


def main():
    a = sys.argv[1:]
    m = a.pop(0)
    side = a.pop(0)
    pats, Ls, n, S = [], [], 300, 20000
    while a:
        x = a.pop(0)
        if x == '-n':
            n = int(a.pop(0))
        elif x == '-L':
            while a and a[0].isdigit():
                Ls.append(int(a.pop(0)))
        elif x == '-S':
            S = int(a.pop(0))
        else:
            pats.append(x)
    if side == 'L':
        m = reflect_machine(m)
        pats = [reflect_pat(p) for p in pats]
    pats = [fmap.Pat(p) for p in pats]
    pats = [p for p in pats if p.free == 'L']
    closed = closed_for(m)
    W = max([len(c.left.replace('.*', '')) + len(c.right.replace('.*', '')) + 2 for c in closed] + [2])
    tm = fmap.parse(m)
    R = random.Random(1)
    Ls = Ls or [16, 32, 48]
    for L in Ls:
        out = {}
        gapL = gap0 = 0
        worst = None
        ret0 = npass = 0
        gapP = -10**9
        below = 0
        nbelow = 0
        for _ in range(n):
            p = R.choice(pats)
            ctx = p.left[2:]
            w = ''.join(R.choice('01') for _ in range(L)) + ctx
            q = R.choice(sorted(p.states))
            tape = {i - len(w): int(c) for i, c in enumerate(w)}
            tape[0] = int(p.head[0])
            res, t, v, passes, bl, p0 = run(tm, pats, closed, W, q, tape, 0, S)
            o = out.setdefault(res, [0, 0, 0])
            o[0] += 1
            o[1] = max(o[1], t)
            o[2] = max(o[2], v)
            lo0 = min([k for k, x in tape.items()] + [0])
            for plo, pz in passes:
                npass += 1
                g = plo - pz
                if g > gapL:
                    gapL = g
                    worst = ('ABCD'[q], w, len(passes))
                gap0 = max(gap0, plo - (-len(w)))
                gapP = max(gapP, plo - p0)
                if plo > p0:
                    ret0 += 1
            below = min(below, bl)
            if bl < -2:
                nbelow += 1
        print('L=%d: %s; passes %d gapL %d gap0 %d gapP %d ret0 %d below %d (%d runs < -2) worst %s' % (
            L, ' '.join('%s %d(t<=%d,v<=%d)' % (k, *v) for k, v in sorted(out.items())),
            npass, gapL, gap0, gapP if npass else 0, ret0, below, nbelow, worst))


if __name__ == '__main__':
    main()
