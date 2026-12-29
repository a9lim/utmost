import sys, random; sys.path.insert(0,'.')
from pred import *
from tm import run
def seq(w):
    out=[runs(w)]
    first=True
    for ev in run(M,'B:[0]'+w,10**7,closed,['B:[0].*']):
        if ev[0]=='visit':
            if first: first=False; continue
            out.append(runs(ev[2][5:].rstrip('0')))
        else: out.append(ev[0].upper()); break
    return out
random.seed(int(sys.argv[2])); best=[]
for t in range(int(sys.argv[3])):
    n=int(sys.argv[1]); w='110'+''.join(random.choice('01') for _ in range(n))
    w=w.rstrip('0')
    s=seq(w)
    if len(s)>len(best): best=s
for x in best: print(x)
