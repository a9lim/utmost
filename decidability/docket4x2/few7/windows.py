import random, sys, itertools
from collections import Counter, defaultdict
from hcell import runfull
OFF=200
N=int(sys.argv[1]); P=int(sys.argv[2]); mode=sys.argv[3]
C=defaultdict(Counter)
def handle(w):
    s,r=runfull(w,maxsteps=10**6)
    for k in range(1,len(s)):
        reach,tape,p=s[k]
        word=''.join('#' if tape[i] else '.' for i in range(p,OFF+P))
        ret = (s[k+1][0] if k+1<len(s) else None)
        C[k][word]+=1
if mode=='ex':
    for n in range(N+1):
        for w in itertools.product([0,1],repeat=n): handle(list(w))
else:
    random.seed(1)
    for t in range(N): handle([random.randint(0,1) for _ in range(int(mode))])
allw=set()
for k in sorted(C):
    print('visit',k,'distinct',len(C[k]))
    allw|=set(C[k])
print('total distinct', len(allw))
for w in sorted(allw, key=lambda x:(len(x),x)): print('  ',w)
