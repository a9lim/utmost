import random, sys, itertools
from collections import Counter, defaultdict
from hcell import runfull
OFF=200
P=int(sys.argv[1]); mode=sys.argv[2]; N=int(sys.argv[3])
E=Counter(); names={}
def nm(f,w):
    key=(f,w)
    if key not in names: names[key]='W%d'%len(names)
    return names[key]
def handle(w):
    s,r=runfull(w,maxsteps=10**6)
    prev=None
    for k in range(0,len(s)):
        reach,tape,p=s[k]
        word=''.join('#' if tape[i] else '.' for i in range(p,OFF+P))
        if k==0: word='START'
        cur=nm(p-OFF,word)
        if prev is not None: E[(prev,cur,s[k][0]>=P)]+=1
        prev=cur
    E[(prev,'END:'+r,True)]+=1
if mode=='ex':
    for n in range(N+1):
        for w in itertools.product([0,1],repeat=n): handle(list(w))
else:
    random.seed(1)
    for t in range(N): handle([random.randint(0,1) for _ in range(int(mode))])
for (f,w),n in sorted(names.items(), key=lambda x:int(x[1][1:])): print(n,f,w)
for (a,b,ok),c in sorted(E.items()): print('  %s -> %s %s %d'%(a,b,'' if ok else 'NOREACH',c))
