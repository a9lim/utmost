"""Turn types in the last left pass of #34 visits, with excursion lengths."""
import sys, random, collections, itertools
from vis import *
T=parse(M34)
def turns(w):
    tape=bytearray(len(w)+400); off=200
    for i,c in enumerate(w): tape[off+1+i]=int(c)
    pos=off; q=1; n=0; ev=[]; lastdir=None; tpos=None; ttype=None
    while n<10**6:
        s=tape[pos]
        if n>0 and q==1 and s==0 and not any(tape[:pos]): return ev,'V'
        a=T[q,s]
        if a is None: return ev,'H'
        wr,d,nq=a
        # a turn of the left mode: state moving left meets the unexpected symbol: B on1, C on0, D on1 entered from the right
        if lastdir==-1 and d==1:
            tpos=pos; ttype='BCDA'[q-1] if False else 'ABCD'[q]+str(s); tmax=pos
        if lastdir==1 and d==-1 and tpos is not None:
            # excursion ended (head turns left again); record how far right it went
            ev.append((ttype,pos-tpos+1)); tpos=None
        lastdir=d
        tape[pos]=wr; pos+=d; q=nq; n+=1
    return ev,'F'
if __name__=='__main__':
    random.seed(int(sys.argv[1])); cnt=collections.Counter()
    clean=sys.argv[2]=='clean'
    for t in range(3000):
        if clean:
            rs=[2]+[random.choice([2,4,6,8,10,12,14,6,6]) for _ in range(random.randint(0,6))]+[random.choice([3,7,11,5,9])]+[random.randint(1,8) for _ in range(3)]
        else:
            rs=[2]+[random.randint(0,12) for _ in range(random.randint(1,12))]
            while rs[-1]==0: rs.pop()
        ev,end=turns(word(rs))
        for tt,L in ev:
            # B'0 macro shows up as B0 turn with excursion 2; skip those
            if tt=='B0': continue
            cnt[(tt,min(L,12))]+=1
    for k in sorted(cnt): print(k,cnt[k])
