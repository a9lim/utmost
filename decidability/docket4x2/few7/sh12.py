import random, sys, itertools
from collections import Counter
from f12 import run
C=[Counter() for _ in range(6)]
def handle(w):
    v,r,t=run(w,maxsteps=2*10**6)
    for k in range(1,len(v)):
        ret = 'glider' if v[k][2][:2]==[1,2] else ('R' if k+1<len(v) else r)
        C[k][(tuple(v[k][2][:4]), ret)]+=1
mode=sys.argv[1]
if mode=='ex':
    for n in range(int(sys.argv[2])+1):
        for b in itertools.product([0,1],repeat=n): handle([1,0]+list(b))
else:
    random.seed(1)
    for t in range(int(sys.argv[2])): handle([1,0]+[random.randint(0,1) for _ in range(int(mode))])
for k in range(1,6):
    if C[k]:
        print('visit',k)
        for key,c in C[k].most_common(30): print('   ',c,key)
