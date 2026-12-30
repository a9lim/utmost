import sys, random, itertools
from collections import Counter
from exc import setup, s
import region
m0, side, forb = sys.argv[1], sys.argv[2], sys.argv[3].split(',')
mode = sys.argv[4]
m, T, closed, qin = setup(m0, side)
def inL(t):
    return not any(f in t for f in forb if not f.startswith('^')) and not any(t.startswith(f[1:]) for f in forb if f.startswith('^'))
def exc(q, w, N, K):
    tape = {i + 1: c for i, c in enumerate(w)}
    pos=1
    for t in range(N):
        x = T[q, tape.get(pos, 0)]
        if x is None: return 'halt', t+1, None
        wr, d, q = x
        tape[pos] = wr; pos += d
        if pos == 0:
            hi=max([k for k,v in tape.items() if v]+[0])
            return 'exit', t+1, s(tuple(tape.get(i,0) for i in range(1,hi+1)))
        if pos > K: return 'far', t+1, None
    return 'long', N, None
random.seed(int(sys.argv[5]) if len(sys.argv)>5 else 7)
res=Counter(); bad=[]
def test(w):
    if not inL(s(w)) or (w and w[-1]==0): return
    for q in qin:
        kind,t,w2=exc(q,w,10**6,len(w)+80)
        if kind=='exit' and not inL(w2): kind='OUT'
        if kind=='far':
            r=region.excursion(T,q,w,200000,len(w)+400,closed)
            kind='far-'+r[0]
        res[kind]+=1
        if kind not in ('exit','halt','far-closed') and len(bad)<10: bad.append(('ABCD'[q],s(w),kind,t))
if mode=='struct':
    pats=['1','11','111','01','011','0111','001','0011','00111','10','110','1110','100','1100']
    for k in range(1,9):
        for combo in itertools.product(pats, repeat=k if k<=3 else 3):
            for rep in range(1,8):
                w=''.join(combo)*rep
                w=w.rstrip('0')
                test(tuple(int(c) for c in w))
else:
    blocks=mode.split(',')
    for n in (30,60,120,250):
        for _ in range(2000):
            w=''
            while len(w)<n: w+=random.choice(blocks)
            test(tuple(int(c) for c in w))
print(m0, dict(res)); [print('  ',b) for b in bad]
