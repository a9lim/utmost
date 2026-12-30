#!/usr/bin/env python3
"""exc.py: the excursions right of the start cell, and the words they leave there.

    exc.py MACHINE SIDE PATTERN... [-n RUNS] [-L LEN] [-S STEPS] [-show K] [-words]

As `ret.py` (SIDE L reflects the machine and patterns so the frontier is on the right). From
a random exempt configuration with the head at cell 0 (the start cell `P`), an *excursion* is a
maximal stretch with the head at cells `> 0`. Printed per run (first K runs): each excursion as
`entry-state  word-before -> word-after  (steps, exit state or halt/closed/run)`, the words
being the cells `1, 2, ...` (trimmed of trailing blanks). With `-words`, the distinct words
seen at excursion entries over all runs, with the entry states, and the longest excursion.
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ret  # noqa: E402
sys.path.insert(0, os.path.join(HERE, '..', 'narrow'))
import fmap  # noqa: E402


def region(tape):
    hi = max([k for k, v in tape.items() if v] + [0])
    return ''.join(str(tape.get(i, 0)) for i in range(1, hi + 1))


def runx(tm, closed, W, q, tape, pos, steps):
    lo, hi = ret.support(tape, pos)
    ol = sum(v for k, v in tape.items() if k < pos)
    orr = sum(v for k, v in tape.items() if k > pos)
    excs = []
    cur = None
    for t in range(steps):
        if t and (ol < W or orr < W):
            if any(c.match(q, tape, pos, lo, hi, ol, orr) for c in closed):
                if cur:
                    excs.append(cur + (t - cur[2], 'closed', region(tape)))
                return 'closed', excs
        x = tape.get(pos, 0)
        tr = tm[q, x]
        if tr is None:
            if cur:
                excs.append(cur + (t - cur[2], 'halt', region(tape)))
            return 'halt', excs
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
        lo, hi = min(lo, pos), max(hi, pos)
        if pos == 1 and d > 0:
            cur = ('ABCD'[q], region(tape), t + 1)
        if pos == 0 and d < 0 and cur:
            excs.append(cur + (t + 1 - cur[2], 'ABCD'[q], region(tape)))
            cur = None
    if cur:
        excs.append(cur + (steps - cur[2], 'run', region(tape)))
    return 'run', excs


def main():
    a = sys.argv[1:]
    m = a.pop(0)
    side = a.pop(0)
    pats, L, n, S, show, words = [], 24, 200, 20000, 3, False
    while a:
        x = a.pop(0)
        if x == '-n':
            n = int(a.pop(0))
        elif x == '-L':
            L = int(a.pop(0))
        elif x == '-S':
            S = int(a.pop(0))
        elif x == '-show':
            show = int(a.pop(0))
        elif x == '-words':
            words = True
        else:
            pats.append(x)
    if side == 'L':
        m = ret.reflect_machine(m)
        pats = [ret.reflect_pat(p) for p in pats]
    print('machine (frontier right):', m)
    pats = [p for p in (fmap.Pat(p) for p in pats) if p.free == 'L']
    closed = ret.closed_for(m)
    W = max([len(c.left.replace('.*', '')) + len(c.right.replace('.*', '')) + 2 for c in closed] + [2])
    tm = fmap.parse(m)
    R = random.Random(2)
    seen = {}
    longest = (0, None)
    for k in range(n):
        p = R.choice(pats)
        w = ''.join(R.choice('01') for _ in range(L)) + p.left[2:]
        q = R.choice(sorted(p.states))
        tape = {i - len(w): int(c) for i, c in enumerate(w)}
        tape[0] = int(p.head[0])
        res, excs = runx(tm, closed, W, q, tape, 0, S)
        if k < show:
            print('run %d: %s:%s[%s] -> %s, %d excursions' % (k, 'ABCD'[q], w, p.head[0], res, len(excs)))
            for e in excs[:12]:
                print('   %s %s -> %s  (%d, %s)' % (e[0], e[1] or '-', e[5] or '-', e[3], e[4]))
        for e in excs:
            seen.setdefault(e[1], set()).add(e[0])
            if e[3] > longest[0]:
                longest = (e[3], e)
    if words:
        print('%d distinct entry words; longest excursion %s' % (len(seen), longest))
        for wd in sorted(seen, key=lambda s: (len(s), s))[:60]:
            print('   %-30s %s' % (wd or '-', ''.join(sorted(seen[wd]))))


if __name__ == '__main__':
    main()
