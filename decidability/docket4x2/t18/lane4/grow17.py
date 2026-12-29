import random, sys
from sim17 import T
# growth = head steps onto a cell outside the span [lo,hi] of the start word and cells visited
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
from collections import Counter
cnt=Counter(); shapes=Counter()
for _ in range(N):
    n=random.randint(4,16)
    tape=[random.randint(0,1) for _ in range(n)]
    q=random.randint(0,3); pos=random.randint(0,n-1)
    t=dict(enumerate(tape)); lo,hi=0,n-1; gl=gr=0; ev=[]
    res=None
    for step in range(3000):
        s=t.get(pos,0); a=T[(q,s)]
        if a is None: res='halt'; break
        w,d,q2=a; t[pos]=w
        npos=pos+d
        if npos>hi:
            hi=npos; gr+=1
            # shape: state, last 8 cells before head
            ev.append((q, ''.join(str(t.get(i,0)) for i in range(npos-8,npos))))
        if npos<lo: lo=npos; gl+=1
        pos=npos; q=q2
    if res=='halt':
        cnt[(gl,gr)]+=1
        for e in ev: shapes[e]+=1
print(sorted(cnt.items()))
for k,v in shapes.most_common(12): print(v,k)
