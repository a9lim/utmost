import random,sys
from collections import Counter
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def run(left, maxsteps=10**6, PAD=600):
    n=len(left); tape=bytearray(PAD)+bytearray(left)+bytearray(PAD); p=PAD+n; q=1
    lo=p; out=[]
    for t in range(maxsteps):
        x=tape[p]
        if q==1 and x==0 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:p+60]):
            out.append((t,p,lo,bytes(tape[lo:p])))
            lo=p
            if len(out)>1 and tape[p-3]==1 and tape[p-4]==0 and tape[p-5]==0 and tape[p-6]==1: return out,'glider'
        a=TR.get((q,x))
        if a is None: return out,'halt'
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p<lo: lo=p
        if p<5: return out,'left'
        if p>len(tape)-70: return out,'right'
    return out,'run'
if __name__=='__main__':
    random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3]); lev=int(sys.argv[4])
    C=Counter()
    for trial in range(N):
        n=random.randint(1,L)
        left=[random.randint(0,1) for _ in range(n)]+[0,1]
        out,r=run(left)
        if len(out)>lev:
            # region touched by the pass that ended at visit lev: cells [lo, p)
            t,p,lo,reg=out[lev]
            s=''.join(map(str,reg))
            C[s]+=1
    for s,v in sorted(C.items(), key=lambda x:(len(x[0]),x[0]))[:200]: print(v, s)
    print(len(C))
