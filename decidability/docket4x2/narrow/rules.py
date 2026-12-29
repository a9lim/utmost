#!/usr/bin/env python3
"""rules.py: how regular the frontier map of an exemption looks.

    rules.py MACHINE CLOSED PATTERN... [-n RUNS] [-L LEN...] [-S STEPS] [-show K]

From random exempt configurations (free side LEN cells, the context spliced in), the run is cut
at every visit to the patterns and at its end (halt, closed set, or STEPS). For each segment
(visit to next visit, or to the end) the *rule* is what changed on the tape: the cells written
differently, from the first to the last that differ (absolute positions, one cell of margin),
before and after, with the head's shift and the state at both ends. Printed per LEN: segments,
distinct rules, the widest change, the longest segment, the most visits, the outcomes, and the
K most common rules with runs of three or more squashed to `x+`. A rule set that stays small and does not grow with LEN means the map is a
short list of local rewrites (S1's shape); one that grows means the bounce rewrites a stretch
that depends on the word.
"""
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fmap  # noqa: E402


def segments(tm, pats, closed, q, tape, pos, steps):
    lo = min(list(tape) + [pos])
    hi = max(list(tape) + [pos])
    ol = sum(v for p, v in tape.items() if p < pos)
    orr = sum(v for p, v in tape.items() if p > pos)
    snaps = [(0, q, pos, dict(tape))]
    for t in range(steps):
        if t and any(c.match(q, tape, pos, lo, hi, ol, orr) for c in closed):
            snaps.append((t, q, pos, dict(tape)))
            return 'closed', snaps
        x = tape.get(pos, 0)
        tr = tm[q, x]
        if tr is None:
            snaps.append((t + 1, -1, pos, dict(tape)))
            return 'halt', snaps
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
        if any(p.match(q, tape, pos, lo, hi, ol, orr) for p in pats):
            snaps.append((t + 1, q, pos, dict(tape)))
    snaps.append((steps, q, pos, dict(tape)))
    return 'run', snaps


def squash(s):
    """Runs of three or more equal cells as `x+`."""
    out, i = [], 0
    while i < len(s):
        j = i
        while j < len(s) and s[j] == s[i]:
            j += 1
        out.append(s[i] + '+' if j - i >= 3 else s[i:j])
        i = j
    return ''.join(out)


def rule(a, b):
    t0, q0, p0, T0 = a
    t1, q1, p1, T1 = b
    keys = set(T0) | set(T1)
    diff = [k for k in keys if T0.get(k, 0) != T1.get(k, 0)]
    if diff:
        lo, hi = min(diff) - 1, max(diff) + 1
    else:
        lo = hi = p0
    lo, hi = min(lo, p0, p1), max(hi, p0, p1)
    s0 = ''.join(str(T0.get(k, 0)) for k in range(lo, hi + 1))
    s1 = ''.join(str(T1.get(k, 0)) for k in range(lo, hi + 1))
    st = lambda q: 'ABCD'[q] if q >= 0 else 'H'
    return ('%s@%d %s -> %s@%d %s' % (st(q0), p0 - lo, s0, st(q1), p1 - lo, s1)), hi - lo + 1, t1 - t0, \
        '%s %s -> %s %s' % (st(q0), squash(s0), st(q1), squash(s1))


def main():
    a = sys.argv[1:]
    m = a.pop(0)
    cf = a.pop(0)
    closed = [fmap.Pat(l.strip()) for l in open(cf) if l.strip() and not l.startswith('#')] if cf != '-' else []
    pats, Ls, n, S, show = [], [], 400, 20000, 6
    while a:
        x = a.pop(0)
        if x == '-n':
            n = int(a.pop(0))
        elif x == '-L':
            while a and a[0].isdigit():
                Ls.append(int(a.pop(0)))
        elif x == '-S':
            S = int(a.pop(0))
        elif x == '-show':
            show = int(a.pop(0))
        else:
            pats.append(fmap.Pat(x))
    Ls = Ls or [16, 32]
    tm = fmap.parse(m)
    R = random.Random(1)
    for L in Ls:
        rules = Counter()
        fams = Counter()
        width = longest = vmax = 0
        outs = Counter()
        segs = 0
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
            res, snaps = segments(tm, pats, closed, q, tape, 0, S)
            outs[res] += 1
            vmax = max(vmax, len(snaps) - 2)
            for x, y in zip(snaps, snaps[1:]):
                r, wd, ln, f = rule(x, y)
                rules[r] += 1
                fams[f] += 1
                segs += 1
                width = max(width, wd)
                longest = max(longest, ln)
        print('L=%d: %d segments, %d rules, %d squashed, widest %d, longest %d steps, visits<=%d, %s' % (
            L, segs, len(rules), len(fams), width, longest, vmax, dict(outs)))
        for r, c in fams.most_common(show):
            print('   %5d  %s' % (c, r))


if __name__ == '__main__':
    main()
