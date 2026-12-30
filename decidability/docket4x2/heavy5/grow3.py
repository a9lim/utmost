import sys, random
from collections import Counter
from exc import setup, s
m0, side, blocks = sys.argv[1], sys.argv[2], sys.argv[3].split(',')
m, T, closed, qin = setup(m0, side)
def exc(q, w, N, K):
    tape = {i + 1: c for i, c in enumerate(w)}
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
random.seed(5)
for n in (20, 40, 80, 160, 320, 640):
    mx=0; mext=0; kinds=Counter(); tot=0
    for _ in range(300):
        w=''
        while len(w)<n: w+=random.choice(blocks)
        w=tuple(int(c) for c in w)
        for q in qin:
            kind,t,ext,w2 = exc(q,w,10**7,len(w)+60)
            kinds[kind]+=1; mx=max(mx,t); mext=max(mext,ext if kind!='far' else 0); tot+=t
    print(m0, n, dict(kinds), 'maxsteps', mx, 'mean', tot//(300*len(qin)), 'maxext(non-far)', mext, flush=True)
