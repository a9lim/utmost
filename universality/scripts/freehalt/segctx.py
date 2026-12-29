"""Context sets per segment: from S(v) to the next S form. S form: state A on
first cell (or blank left of it if blank=1) of a single block 1^(v+c).
Reports contexts seen in segments from small values but never from values >= 3."""
import sys
from tr import parse
from collections import defaultdict
N="ABCDEFGHIJKL"
def seg(tab,v,c,blank,fuel=10**7,stop_small=False):
    b=v+c; tape={i:1 for i in range(b)}; pos=-1 if blank else 0; q=0; prev=('start',)
    seen=set(); outv=None
    for t in range(fuel):
        s=tape.get(pos,0); seen.add((q,prev,s))
        a=tab[q][s]
        if a is None: return seen,'H'
        w,d,q2=a
        if w: tape[pos]=w
        else: tape.pop(pos,None)
        prev=(q,s); pos+=d; q=q2
        p=pos+1 if blank else pos
        if q==0 and tape.get(p,0)==1 and tape.get(p-1,0)==0:
            j=0
            while tape.get(p+j,0)==1: j+=1
            if j==len(tape): return seen,j-c
    return seen,None
if __name__=='__main__':
    spec=sys.argv[1]; c=int(sys.argv[2]) if len(sys.argv)>2 else 0; blank=len(sys.argv)>3 and sys.argv[3]=='1'
    tab=parse(spec)
    big=set()
    for v in range(3,200): s,_=seg(tab,v,c,blank); big|=s
    fmt=lambda k:(N[k[0]],(k[1][0] if k[1][0]=='start' else N[k[1][0]]+str(k[1][1])),k[2])
    allent={(q,s) for q in range(len(tab)) for s in (0,1)}
    print('entries unread by segments from v>=3:',sorted(N[q]+str(s) for q,s in allent-{(k[0],k[2]) for k in big}))
    for v in (1,2):
        s,o=seg(tab,v,c,blank,fuel=5000)
        print('value',v,'->',o,'new contexts:',sorted(map(fmt,s-big)))
