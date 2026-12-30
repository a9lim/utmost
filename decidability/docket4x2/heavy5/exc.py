#!/usr/bin/env python3
"""exc.py: excursions beyond a wall (heavy5 lane, 4x2-steppot.md §10). setup() reflects for SIDE L;
trace() runs one excursion from cell 1 over a region word, wall at cell 0."""
import sys, os, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'steppot2'))
import ret, region
def setup(m, side):
    if side == 'L': m = ret.reflect_machine(m)
    T = region.parse(m); closed = ret.closed_for(m)
    qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
    return m, T, closed, qin
def trace(T, q, w, N=100000, K=200, closed=()):
    tape = {i + 1: c for i, c in enumerate(w)}
    pos = 1; tr=[]
    for t in range(N):
        tr.append((q,pos,tape.get(pos,0)))
        if closed and region.in_closed(closed, q, tape, pos):
            return 'closed', q, tape, pos, tr
        x = T[q, tape.get(pos, 0)]
        if x is None: return 'halt', q, tape, pos, tr
        wr, d, q = x
        tape[pos] = wr; pos += d
        if pos == 0: return 'exit', q, tape, pos, tr
        if pos > K: return 'far', q, tape, pos, tr
    return 'long', q, tape, pos, tr
def s(w): return ''.join(map(str,w)) or '-'
if __name__=='__main__':
    m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
    m, T, closed, qin = setup(m, side)
    for L in range(n+1):
        for bits in itertools.product((0,1), repeat=L):
            if bits and bits[-1]==0: continue
            if '000' in s(bits): continue
            for q in qin:
                kind, q2, tape, pos, tr = trace(T, q, bits, closed=closed)
                hi = max([k for k,v in tape.items() if v]+[0])
                w2 = tuple(tape.get(i,0) for i in range(1,hi+1))
                print('ABCD'[q], s(bits), '->', kind, 'ABCD'[q2], s(w2), len(tr), 'pos', pos)
