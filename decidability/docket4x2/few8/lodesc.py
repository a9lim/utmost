import random,sys
from collections import Counter
from gen import rgaps,tape_of
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def passes(left, PAD=3000, maxsteps=10**6):
    n=len(left); tape=bytearray(PAD)+bytearray(left)+bytearray(PAD); p=PAD+n; q=1
    out=[]; lo=p; ps=p
    for t in range(maxsteps):
        x=tape[p]
        if t>0 and q==1 and x==0 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:p+60]):
            g = tape[p-3]==1 and tape[p-4]==0 and tape[p-5]==0 and tape[p-6]==1
            out.append((ps,lo,p,'G' if g else 'V')); lo=p; ps=p
            if g: return out,'G'
        a=TR.get((q,x))
        if a is None: out.append((ps,lo,None,'H')); return out,'H'
        tape[p]=a[0]; p+=a[1]; q=a[2]; lo=min(lo,p)
        if p<5: out.append((ps,lo,None,'L')); return out,'L'
        if p>len(tape)-70: out.append((ps,lo,None,'R')); return out,'R'
    return out,'run'
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3]); pre=[int(x) for x in sys.argv[4].split(',')] if sys.argv[4] else []
C=Counter(); bad=[]
for trial in range(N):
    gs=pre+rgaps(random.randint(1,L))
    out,r=passes(tape_of(gs))
    for i in range(1,len(out)):
        (ps0,lo0,pe0,k0),(ps1,lo1,pe1,k1)=out[i-1],out[i]
        if k0=='G': continue   # pass i starts from a glider visit
        C[(lo1<=lo0, k1)]+=1
        if lo1>lo0: bad.append((gs[:10],i,lo1-lo0,ps1-lo1,k1))
print(C)
for b in bad[:15]: print(b)
