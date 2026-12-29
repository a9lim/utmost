# T26 right-frontier bounce on l (nearest first, cells from x-3 leftward); config B: rev(l) 00 [0] (blank right)
import sys, random
from sim import parse
M='1LB---_1RC0RB_1LD1LC_1RB0LA'; T=parse(M)
def bnc(l, maxsteps=10**6):
    tape={}
    for i,x in enumerate(l): tape[-3-i]=x
    pos=0; q=1; t=0
    while t<maxsteps:
        s=tape.get(pos,0); a=T[q,s]
        if a is None: return None
        w,d,n=a; tape[pos]=w; pos+=d; q=n; t+=1
        if q==1 and all(tape.get(pos+i,0)==0 for i in (-2,-1,0,1)) and not any(v for k,v in tape.items() if k>pos):
            nz=[k for k,v in tape.items() if v]; lo=min(nz) if nz else pos
            return [tape.get(i,0) for i in range(pos-3,lo-1,-1)], t, pos
        if q==1 and all(tape.get(pos+i,0)==0 for i in (-2,-1,0,1)):
            return 'rt-in-junk'
    return 'long'
def gaps(l):
    # l nearest first: a0 zeros, 1, a1 zeros, 1, ...
    g=[]; c=0
    for x in l:
        if x==0: c+=1
        else: g.append(c); c=0
    return g
def s(x): return ''.join(map(str,x))
if __name__=='__main__':
    l=[int(c) for c in sys.argv[1]]
    for b in range(int(sys.argv[2])):
        print(s(l), gaps(l))
        r=bnc(l)
        if not isinstance(r,tuple): print(r); break
        l=r[0]
