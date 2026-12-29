# consecutive visits from (pre, X) words: leftmost differing cell (absolute, relative to first frontier), direction
import random,sys
from collections import Counter
from gen import rgaps,tape_of
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def visits(left, PAD=3000, maxsteps=10**6):
    n=len(left); tape=bytearray(PAD)+bytearray(left)+bytearray(PAD); p=PAD+n; q=1; p0=p
    snaps=[(p,bytes(tape))]
    for t in range(maxsteps):
        x=tape[p]
        if t>0 and q==1 and x==0 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:p+60]):
            snaps.append((p,bytes(tape)))
            if tape[p-3]==1 and tape[p-4]==0 and tape[p-5]==0 and tape[p-6]==1: return snaps,'G',p0
        a=TR.get((q,x))
        if a is None: return snaps,'H',p0
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p<5 or p>len(tape)-70: return snaps,'X',p0
    return snaps,'run',p0
if __name__=="__main__":
    random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3]); pre=[int(x) for x in sys.argv[4].split(',')] if sys.argv[4] else []
    C=Counter(); ex={}
    for trial in range(N):
        gs=pre+rgaps(random.randint(1,L))
        snaps,r,p0=visits(tape_of(gs))
        for i in range(len(snaps)-1):
            (pa,ta),(pb,tb)=snaps[i],snaps[i+1]
            d=next(j for j in range(len(ta)) if ta[j]!=tb[j])
            key=(i, ta[d],tb[d], d-pa)
            C[(i,ta[d],tb[d])]+=1
            ex.setdefault((i,ta[d],tb[d]),[]).append(d-p0)
    for k in sorted(C): print(k, C[k], min(ex[k]), max(ex[k]))
