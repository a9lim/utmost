"""S2 right half: the launch-level model `s2c_abs.py` against the machine, every L up to argv[1]
cells. Prints the number of words whose outcomes (cycler, left half, halt) differ."""
import sys, itertools
from s2c_abs import run
W=[[1,None],[0,0],[1,1],[0,0]]; Dm=[[-1,None],[1,-1],[1,1],[-1,-1]]; N=[[1,None],[2,3],[1,0],[1,2]]
def mrun(L, cap=10**6):
    w=[1,0,1]+L; n=len(w); off=n+10; size=off+cap//2+20
    tape=bytearray(size)
    for i,x in enumerate(w): tape[off-1-i]=x
    pos=off; q=0; rm=off-1; lm=off-n
    for t in range(cap):
        s=tape[pos]
        if q==0 and s==1: return 'halt'
        if q in (1,2) and pos>rm: return 'cyc'
        if q==1 and s==0:
            # left of every 1?
            if all(tape[i]==0 for i in range(0,pos)):
                j=pos+1
                while tape[j]==0: j+=1
                if (j-pos)%2==1: return 'left'
        a=W[q][s]; tape[pos]=a
        if a and pos>rm: rm=pos
        if a and pos<lm: lm=pos
        pos+=Dm[q][s]; q=N[q][s]
        if pos<1: return 'oob'
    return 'long'
M=int(sys.argv[1]); bad=0
for n in range(M+1):
    for L in itertools.product([0,1],repeat=n):
        a=run(list(L))[0]; b=mrun(list(L))
        if a!=b:
            bad+=1
            if bad<10: print('mismatch',''.join(map(str,L)),a,b)
print('bad',bad)
