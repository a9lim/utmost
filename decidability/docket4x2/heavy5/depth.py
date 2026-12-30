import sys, itertools
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exc import setup, s
m0, side, forb, maxn = sys.argv[1], sys.argv[2], [f for f in sys.argv[3].split(',') if f], int(sys.argv[4])
m, T, closed, qin = setup(m0, side)
import region
def ok(t):
    for f in forb:
        if f.startswith('^'):
            if t.startswith(f[1:]): return False
        elif f in t: return False
    return True
def exc(q, w):
    tape = {i+1: c for i, c in enumerate(w)}; pos=1; far=0; steps=0
    while True:
        far = max(far, pos)
        x = T[q, tape.get(pos,0)]
        if x is None: return 'halt', far
        wr,d,q = x; tape[pos]=wr; pos+=d; steps+=1
        if pos==0: return 'exit', far
        if pos>len(w)+40:
            return ('closed' if region.in_closed(closed, q, tape, pos) else 'FAR'), far
        if steps > 10**6: return 'long', far
for n in range(1, maxn+1):
    top=-99; arg=None; kinds={}
    for bits in itertools.product((0,1), repeat=n):
        if bits[-1]==0 or not ok(s(bits)): continue
        for q in qin:
            k, far = exc(q, bits); kinds[k]=kinds.get(k,0)+1
            if k in ('exit','halt') and far-n>top: top=far-n; arg=('ABCD'[q], s(bits), k)
    print(n, 'depth', top, arg, kinds, flush=True)
