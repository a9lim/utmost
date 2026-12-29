# no-return points of runs from D:[1]1R (blank left): times where D at y and the head never goes below y afterwards
import random, sys
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def run(R, T=4000):
    PAD=10; tape=[0]*PAD+R+[0]*(T+50); p=PAD; q=3
    hist=[]
    for t in range(T):
        hi=max(i for i in range(len(tape)) if tape[i])
        hist.append((t,p,q,hi,tuple(tape[p:hi+1])))
        if p<PAD: return hist,'L'
        a=TR.get((q,tape[p]))
        if a is None: return hist,'H'
        tape[p]=a[0]; p+=a[1]; q=a[2]
    return hist,'D'
random.seed(int(sys.argv[1])); L=int(sys.argv[2]); N=int(sys.argv[3])
for it in range(N):
    R=[1,1]+[random.randint(0,1) for _ in range(L)]
    hist,res=run(R)
    if res!='D': continue
    # suffix minima of positions
    n=len(hist); sufmin=[0]*n; m=10**9
    for i in range(n-1,-1,-1):
        m=min(m,hist[i][1]); sufmin[i]=m
    pts=[(t,p,hi) for (t,p,q,hi,_) in hist[:n-200] if q==3 and sufmin[t]==p and (t==0 or hist[t-1][1]==p-1)]
    s=' '.join('%d:%d'%(p-10,hi-p) for (t,p,hi) in pts[:25])
    print(''.join(map(str,R)), '|', s)
