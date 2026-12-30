#!/usr/bin/env python3
"""probe.py: excursions beyond the wall, traced (heavy4 lane, 4x2-steppot.md §9).

    probe.py MACHINE SIDE [WORD ...] [-q STATES] [-trace] [-stats N]

SIDE L reflects the table first, so the region is right of the wall (cell 0) and the excursion
starts at cell 1 in an entry state (one a right move enters). For each WORD (cells 1..) and
entry state, prints how the excursion ends (exit with its word, halt), steps, furthest cell;
-trace prints every configuration. -stats N: over every no-00 word up to N cells, the largest
steps and furthest cell against the word's length.
"""
import sys, itertools

def reflect(m):
    out = []
    for row in m.split('_'):
        cs = [row[i:i+3] for i in range(0, len(row), 3)]
        cs = [c if c[0] == '-' else c[0] + ('L' if c[1] == 'R' else 'R') + c[2] for c in cs]
        out.append(''.join(cs))
    return '_'.join(out)

def parse(m):
    T = {}
    for q, row in enumerate(m.split('_')):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T

def excursion(T, q, w, N=100000, trace=False):
    tape = {i+1: c for i, c in enumerate(w)}
    pos, mx = 1, 1
    for t in range(N):
        if trace:
            hi = max([k for k, v in tape.items() if v] + [pos, 1])
            s = ''.join(('[%d]' % tape.get(i, 0)) if i == pos else str(tape.get(i, 0)) for i in range(1, hi + 1))
            print('   %4d %s |%s' % (t, 'ABCD'[q], s))
        tr = T[q, tape.get(pos, 0)]
        if tr is None:
            return 'halt', q, None, t + 1, mx
        wr, d, q = tr
        tape[pos] = wr
        pos += d
        mx = max(mx, pos)
        if pos == 0:
            hi = max(list(tape) + [0])
            cells = [tape.get(i, 0) for i in range(1, hi + 1)]
            while cells and cells[-1] == 0: cells.pop()
            return 'exit', q, tuple(cells), t + 1, mx
    return 'long', q, None, N, mx

def words(n):
    for L in range(n + 1):
        for bits in itertools.product('01', repeat=L):
            s = ''.join(bits)
            if '00' in s or (s and s[-1] == '0'):
                continue
            yield tuple(int(c) for c in s)

def main():
    a = sys.argv[1:]; m = a.pop(0); side = a.pop(0)
    if side == 'L': m = reflect(m)
    T = parse(m)
    qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
    ws, trace, stats = [], False, None
    while a:
        x = a.pop(0)
        if x == '-trace': trace = True
        elif x == '-q': qin = [ord(c) - 65 for c in a.pop(0)]
        elif x == '-stats': stats = int(a.pop(0))
        else: ws.append(tuple(int(c) for c in x) if x != '-' else ())
    print(m, 'entry', ''.join('ABCD'[q] for q in qin))
    if stats is not None:
        best = {}
        for w in words(stats):
            for q in qin:
                k, q2, w2, t, mx = excursion(T, q, w)
                b = best.setdefault((q, len(w)), [0, 0, {}])
                b[0] = max(b[0], t); b[1] = max(b[1], mx)
                b[2][k + ('' if k != 'exit' else 'ABCD'[q2])] = b[2].get(k + ('' if k != 'exit' else 'ABCD'[q2]), 0) + 1
        for (q, L), (t, mx, ks) in sorted(best.items()):
            print('  %s len %2d: steps<=%d furthest<=%d %s' % ('ABCD'[q], L, t, mx, ks))
    for w in ws:
        for q in qin:
            k, q2, w2, t, mx = excursion(T, q, w, trace=trace)
            print('  %s %s -> %s %s %s steps %d far %d' % ('ABCD'[q], ''.join(map(str, w)) or '-', k,
                  'ABCD'[q2], ''.join(map(str, w2)) if w2 is not None else '', t, mx))

if __name__ == "__main__": main()
