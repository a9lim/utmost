import sys
from collections import Counter
from exc import setup, s
# exhaustive over a K-testable language given by forbidden factors (with ^ start marker); words end in 1
m0, side, n0, n1 = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
forb = sys.argv[5].split(',')
m, T, closed, qin = setup(m0, side)
def ok_prefix(p):
    t='^'+p
    for f in forb:
        if f.startswith('^'):
            if t.startswith(f): return False
        elif t.endswith(f): return False
    return True
def gen(L):
    out=[]
    def rec(p):
        if len(p)==L:
            if p=='' or p[-1]=='1': out.append(p)
            return
        for c in '01':
            if ok_prefix(p+c): rec(p+c)
    rec(''); return out
def exc(q, w, N, K):
    tape = {i + 1: int(c) for i, c in enumerate(w)}
    pos=1; far=len(w); ext=0
    for t in range(N):
        x = T[q, tape.get(pos, 0)]
        if x is None: return 'halt', t+1, ext, None
        wr, d, q = x
        tape[pos] = wr; pos += d
        if pos > far: far = pos; ext += 1
        if pos == 0:
            hi=max([k for k,v in tape.items() if v]+[0])
            return 'exit', t+1, ext, s(tuple(tape.get(i,0) for i in range(1,hi+1)))
        if pos > K: return 'far', t+1, ext, None
    return 'long', N, ext, None
for L in range(n0, n1+1):
    best=(0,None); bext=(0,None); kinds=Counter(); W=gen(L)
    for w in W:
        for q in qin:
            kind,t,ext,w2 = exc(q,w,10**6,L+60)
            kinds[kind]+=1
            if t>best[0]: best=(t,('ABCD'[q],w,kind))
            if kind!='far' and ext>bext[0]: bext=(ext,('ABCD'[q],w,kind,t))
    print(L, len(W), dict(kinds), 'maxsteps', best, 'maxext', bext, flush=True)
