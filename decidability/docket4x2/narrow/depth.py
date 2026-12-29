#!/usr/bin/env python3
"""depth.py: how deep into the tape a run from an exempt configuration reads before it settles.

    depth.py MACHINE CLOSED PATTERN... [-n RUNS] [-L LEN...] [-S STEPS]

Each run starts at an exempt configuration (random free side of LEN cells, the pattern's fixed
context spliced in next to the head), and goes until it halts or lies in the closed set
(checked at every step), or STEPS steps. Printed per LEN: outcome counts, the most steps, the
most frontier visits, and the deepest cell read, counted from the head's start position into the
free side. If the deepest cell does not grow with LEN, `hE` is local: it depends on a bounded
window next to the frontier, and is a finite case split.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fmap  # noqa: E402


def go(tm, pats, closed, q, tape, pos, steps):
    side = pats[0].free
    lo = min(list(tape) + [pos])
    hi = max(list(tape) + [pos])
    ol = sum(v for p, v in tape.items() if p < pos)
    orr = sum(v for p, v in tape.items() if p > pos)
    p0 = pos
    mn = mx = pos
    vis = 0
    for t in range(steps):
        if t and any(c.match(q, tape, pos, lo, hi, ol, orr) for c in closed):
            return 'closed', t, vis, (p0 - mn) if side == 'L' else (mx - p0)
        x = tape.get(pos, 0)
        tr = tm[q, x]
        if tr is None:
            return 'halt', t + 1, vis, (p0 - mn) if side == 'L' else (mx - p0)
        w, d, q = tr
        tape[pos] = w
        if d > 0:
            ol += w
            pos += 1
            orr -= tape.get(pos, 0)
            hi = max(hi, pos)
        else:
            orr += w
            pos -= 1
            ol -= tape.get(pos, 0)
            lo = min(lo, pos)
        mn, mx = min(mn, pos), max(mx, pos)
        if any(p.match(q, tape, pos, lo, hi, ol, orr) for p in pats):
            vis += 1
    return 'run', steps, vis, (p0 - mn) if side == 'L' else (mx - p0)


def main():
    a = sys.argv[1:]
    m = a.pop(0)
    cf = a.pop(0)
    closed = [fmap.Pat(l.strip()) for l in open(cf) if l.strip() and not l.startswith('#')] if cf != '-' else []
    pats, Ls, n, S = [], [], 1000, 20000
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
            pats.append(fmap.Pat(x))
    Ls = Ls or [12, 24, 48]
    tm = fmap.parse(m)
    R = random.Random(1)
    for L in Ls:
        out = {}
        worst = None
        for _ in range(n):
            p = R.choice(pats)
            ctx = p.left[2:] if p.free == 'L' else p.right[:-2]
            w = ''.join(R.choice('01') for _ in range(L))
            w = w + ctx if p.free == 'L' else ctx + w
            q = R.choice(sorted(p.states))
            if p.free == 'L':
                tape = {i - len(w): int(c) for i, c in enumerate(w)}
            else:
                tape = {1 + i: int(c) for i, c in enumerate(w)}
            tape[0] = int(p.head[0])
            res, t, v, dep = go(tm, pats, closed, q, tape, 0, S)
            o = out.setdefault(res, [0, 0, 0, 0])
            o[0] += 1
            o[1] = max(o[1], t)
            o[2] = max(o[2], v)
            o[3] = max(o[3], dep)
            if worst is None or dep > worst[0]:
                worst = (dep, res, 'ABCD'[q], w, t)
        print('L=%d: %s; deepest %s' % (L, '; '.join('%s %d (steps<=%d, visits<=%d, depth<=%d)' % (k, *v)
                                                     for k, v in sorted(out.items())), worst))


if __name__ == '__main__':
    main()
