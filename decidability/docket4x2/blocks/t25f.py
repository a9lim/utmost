# T25 right-frontier bounce map: checkpoint C at x-1 after the right turn at (x,x+1)=(0,1), blank beyond.
import sys, itertools, collections
from sim import parse
M='1LB---_1RC0LB_1LD0RB_1LA0LC'; T=parse(M)
def bounce(L, x=0, maxsteps=10**6):
    tape={}
    for i,v in enumerate(L): tape[x-1-i]=v
    tape[x]=0; tape[x+1]=1
    q=2; pos=x-1; hist=[]
    for t in range(maxsteps):
        s=tape.get(pos,0); a=T[q,s]
        if a is None: return None
        hist.append((q,s,pos))
        w,d,n=a; tape[pos]=w; pos+=d; q=n
        if len(hist)>=3 and hist[-3][:2]==(1,0) and hist[-2][:2]==(2,0) and hist[-1][:2]==(3,1) and hist[-3][2]>x+1:
            xn=hist[-3][2]
            assert not any(v for k,v in tape.items() if k>xn+1), 'beyond'
            lo=min([k for k,v in tape.items() if v]+[xn])
            Ln=[tape.get(xn-1-i,0) for i in range(xn-1-lo+1)]
            while Ln and Ln[-1]==0: Ln.pop()
            return (xn-x, Ln)
    return 'long'
s=lambda L: ''.join(map(str,L))
if __name__=='__main__':
    c=collections.Counter()
    for n in range(0,15):
        for L in itertools.product([0,1],repeat=n):
            if n and L[-1]==0: continue
            r=bounce(list(L))
            c['halt' if r is None else ('long' if r=='long' else r[0])]+=1
    print(c)
    for L in ['', '01', '0101', '010101', '1', '11', '001', '0001', '1001', '0011', '011', '10101']:
        L=[int(ch) for ch in L]; orb=[s(L)]
        for k in range(8):
            r=bounce(L)
            if r is None: orb.append('HALT'); break
            L=r[1]; orb.append(s(L))
        print(' -> '.join(orb))
