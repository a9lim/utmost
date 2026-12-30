import sys
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exc import setup, s
import itertools
m0, side, forb, maxn = sys.argv[1], sys.argv[2], sys.argv[3].split(','), int(sys.argv[4])
m, T, closed, qin = setup(m0, side)
def ok(w):
    t = s(w)
    for f in forb:
        if f.startswith('^'):
            if t.startswith(f[1:]): return False
        elif f in t: return False
    return True
def exc(q, w):
    tape = {i+1: c for i, c in enumerate(w)}; pos=1; far=len(w); ext=0; steps=0
    while True:
        x = T[q, tape.get(pos,0)]
        if x is None: return 'halt', ext, steps, None
        wr,d,q = x; tape[pos]=wr; pos+=d; steps+=1
        if pos>far: far=pos; ext+=1
        if pos==0: return 'exit', ext, steps, (q, tuple(tape.get(i,0) for i in range(1,far+1)))
        if pos>len(w)+80: return 'far', ext, steps, None
best = {}
for n in range(1, maxn+1):
    top=(-1,)
    for bits in itertools.product((0,1), repeat=n):
        if bits[-1]==0 or not ok(bits): continue
        for q in qin:
            k, e, st, o = exc(q, bits)
            if k=='exit' and e>top[0]: top=(e, 'ABCD'[q], s(bits), st, 'ABCD'[o[0]], s(o[1]))
    print(n, top, flush=True)
