import sys
from sim5 import parse
TM=parse('---0LB_1RC1LC_0RD0LD_1LA1RD')
def show(r,lo=-12,maxsteps=1500):
    tape={i+1:(1 if c=='1' else 0) for i,c in enumerate(r)}
    hi=len(r)+3
    q=1;pos=0;d0=None;t=0
    while t<maxsteps:
        x=tape.get(pos,0); a=TM[q,x]
        if a is None: print('halt',t); return
        w,d,nq=a
        if d!=d0:
            s=''.join(('ABCD'[q] if k==pos else '')+'.1'[tape.get(k,0)] for k in range(lo,hi+1))
            print(f"{t:5d} {s}")
            d0=d
        tape[pos]=w;pos+=d;q=nq;t+=1
        hi=max(hi,pos+2)
        if pos<lo+1: print('left',t,'ABCD'[q]); return
show(sys.argv[1], int(sys.argv[2]) if len(sys.argv)>2 else -12, int(sys.argv[3]) if len(sys.argv)>3 else 1500)
