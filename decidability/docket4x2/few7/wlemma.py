# for each window W (at frontier f, cells [f,P)), random right parts: collect successor windows
import random, sys
from collections import Counter, defaultdict
from fsim import W as TR, PRE
OFF=300
def onepass(cells_from_f, f, P, maxsteps=10**6):
    # tape: cells_from_f placed at positions f.. ; run from C at f until next visit/halt/esc/left
    n=len(cells_from_f)
    tape=bytearray(OFF*2+n)
    base=OFF  # position f at index base
    for i,c in enumerate(cells_from_f): tape[base+i]=c
    p=base; q=2; lo=base; reach=base
    for t in range(maxsteps):
        x=tape[p]
        if t>0 and q==2 and x==0 and p<=lo and tape[p+1:p+7]==bytes([0,0,0,1,0,0]):
            nf=f+(p-base)
            win=''.join('#' if tape[i] else '.' for i in range(p, base+(P-f)))
            return ('V',nf,win,reach-base+f)
        a=TR.get((q,x))
        if a is None: return ('H',None,None,reach-base+f)
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p>reach: reach=p
        if p<lo: lo=p
        if p>=base+n+1: return ('E',None,None,reach-base+f)
        if p<10: return ('L',None,None,reach-base+f)
    return ('R',None,None,None)
if __name__=='__main__':
    P=int(sys.argv[1]); T=int(sys.argv[2])
    wins=[l.split() for l in open(sys.argv[3])]
    random.seed(5)
    for f,w in wins:
        f=int(f)
        cnt=Counter()
        for t in range(T):
            n=random.randint(0,40)
            rest=[random.randint(0,1) for _ in range(n)]
            cells=[1 if c=='#' else 0 for c in w]+rest
            r=onepass(cells,f,P)
            if r[0]=='V': cnt[(r[1],r[2], r[3]>=P)]+=1
            else: cnt[r[0]]+=1
        print(f,w,dict(cnt))
