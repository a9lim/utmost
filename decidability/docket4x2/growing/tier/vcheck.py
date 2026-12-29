#!/usr/bin/env python3
"""vcheck.py: check a fitted visit measure exhaustively (growing-tier lane, 2026-12-29).

    vcheck.py RANK N [--show K] [--steps S]

RANK is #22, #24 or #39 (machine, exemption, strip and measure from term/vsurvey.tsv). Every
exempt configuration whose free word has at most N cells is run until it halts, enters evtc's
closed set (tier/<machine>.closed), or S steps pass. Each pair of consecutive exempt visits is a
constraint; the measure is computed as vmeasure.py computes its features (the visit word read
from the visited frontier, trailing blanks dropped, the longest prefix u^k stripped, one-hots of
the first cells padded with blanks). Printed: counts, and the pairs where the measure does not
fall, smallest first.
"""
import os
import sys
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'narrow'))
import fmap  # noqa: E402

M = {
    '22': ('1LA0LB_0LC---_1LA0RD_0RD1RC', 'C:.*01[0]', '0100',
           {'pre0': -6, 'pre100': -2, 'pre011': 2, 'pre001': 2, 'pre0001': 2, 'pre0000': 2,
            'pre0100': 1, 'len': 1}),
    '39': ('1LB---_0LC0LB_0RD1RA_1RC1RD', 'B:[0]010.*', '001',
           {'pre0001': -5, 'pre1': 4, 'pre011': 4, 'len': 2, 'pre0000': -1}),
    '24': ('1LB---_0RC0LD_1RB0LA_0LC0RC', 'C:[0]001000.*', '00010',
           {'pre1010': 6.1, 'pre101': -4.9, 'pre1100': -2.6, 'pre0001': -1.4, 'pre111': 1.2,
            'pre1101': 1.2, 'pre1001': 1.2, 't011': 0.5, 'c1': 0.5, 'pre0010': -0.4,
            'len': 0.3, 'pre001': 0.3}),
}


def strip(w, u):
    j = 0
    while w.startswith(u, j):
        j += len(u)
    return w[j:]


def feats(w):
    f = {'len': len(w), 'c1': w.count('1')}
    s = w + '0'
    for k in (2, 3):
        for j in range(len(s) - k + 1):
            g = ('b' if k == 2 else 't') + s[j:j + k]
            f[g] = f.get(g, 0) + 1
    for k in range(1, 5):
        f['pre' + (w + '0' * k)[:k]] = 1
    return f


def measure(w, u, wt):
    f = feats(strip(w, u))
    return sum(c * f.get(k, 0) for k, c in wt.items())


def visit_word(pat, tape, pos):
    nz = [p for p, v in tape.items() if v] + [pos]
    lo, hi = min(nz), max(nz)
    word = ''.join(str(tape.get(p, 0)) for p in range(lo, hi + 1))
    return (word[::-1] if pat.free == 'L' else word).rstrip('0')


def run(tm, pat, closed, q, tape, pos, steps):
    vis = [visit_word(pat, tape, pos)]
    for t in range(steps):
        lo = min(list(tape) + [pos])
        hi = max(list(tape) + [pos])
        if t and any(c.match(q, tape, pos, lo, hi) for c in closed):
            return 'C', vis
        x = tape.get(pos, 0)
        tr = tm[q, x]
        if tr is None:
            return 'H', vis
        w, d, q = tr
        tape[pos] = w
        pos += d
        lo = min(lo, pos)
        hi = max(hi, pos)
        if pat.match(q, tape, pos, lo, hi):
            vis.append(visit_word(pat, tape, pos))
    return 'R', vis


def start(pat, word):
    """The exempt configuration with free word `word` (tape order) beyond the fixed context."""
    if pat.free == 'L':
        s = word + pat.left[2:] if pat.left.startswith('.*') else None
        tape = {i - len(s): int(c) for i, c in enumerate(s)}
        tape[0] = int(pat.head)
        for i, c in enumerate(pat.right):
            tape[i + 1] = int(c)
    else:
        s = pat.right[:-2] + word
        tape = {i + 1: int(c) for i, c in enumerate(s)}
        tape[0] = int(pat.head)
        for i, c in enumerate(pat.left):
            tape[i - len(pat.left)] = int(c)
    return {k: v for k, v in tape.items()}, 0


def main():
    a = sys.argv[1:]
    rk = a.pop(0).lstrip('#')
    N = int(a.pop(0))
    show, steps = 20, 200000
    while a:
        x = a.pop(0)
        if x == '--show':
            show = int(a.pop(0))
        elif x == '--steps':
            steps = int(a.pop(0))
    m, p, u, wt = M[rk]
    tm = fmap.parse(m)
    pat = fmap.Pat(p)
    closed = [fmap.Pat(l.strip()) for l in open(os.path.join(HERE, m + '.closed')) if l.strip()]
    q = min(pat.states)
    ends = {}
    bad = {}
    npairs = 0
    longest = (0, None)
    for n in range(N + 1):
        for ws in product('01', repeat=n):
            word = ''.join(ws)
            tape, pos = start(pat, word)
            e, vis = run(tm, pat, closed, q, tape, pos, steps)
            ends[e] = ends.get(e, 0) + 1
            if len(vis) > longest[0]:
                longest = (len(vis), word)
            for x, y in zip(vis, vis[1:]):
                npairs += 1
                if measure(y, u, wt) >= measure(x, u, wt):
                    bad.setdefault((x, y), word)
    print('#%s %s %s strip (%s)*: words <= %d, ends %s, %d visit pairs, longest chain %d (%s), %d pairs '
          'where the measure does not fall' % (rk, m, p, u, N, ends, npairs, longest[0], longest[1], len(bad)))
    for (x, y), w in sorted(bad.items(), key=lambda kv: (len(kv[0][0]), kv[0]))[:show]:
        print('  %s (%.2f) -> %s (%.2f)   from %s' % (x, measure(x, u, wt), y, measure(y, u, wt), w))


if __name__ == '__main__':
    main()
