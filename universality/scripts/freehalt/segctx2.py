"""Per-context read counts over segments from values >= 3 only, plus the
contexts the value-1 and value-2 segments use (first 60 steps)."""
import sys
from tr import parse
from segctx import seg
from collections import defaultdict
N="ABCDEFGH"
spec=sys.argv[1]; c=int(sys.argv[2]) if len(sys.argv)>2 else 0; blank=len(sys.argv)>3 and sys.argv[3]=='1'
tab=parse(spec)
def segc(v,fuel=10**7):
    b=v+c; tape={i:1 for i in range(b)}; pos=-1 if blank else 0; q=0; prev='start'; out=[]
    for t in range(fuel):
        s=tape.get(pos,0); out.append((q,prev,s))
        a=tab[q][s]
        if a is None: return out
        w,d,q2=a
        if w: tape[pos]=w
        else: tape.pop(pos,None)
        prev=N[q]+str(s); pos+=d; q=q2
        p=pos+1 if blank else pos
        if t>0 and q==0 and tape.get(p,0)==1 and tape.get(p-1,0)==0:
            j=0
            while tape.get(p+j,0)==1: j+=1
            if j==len(tape): return out
    return out
cnt=defaultdict(lambda: defaultdict(int))
for v in range(3,150):
    for q,p,s in segc(v): cnt[(q,p)][s]+=1
for q in range(len(tab)):
    print(N[q],' '.join(f"{p}->{'/'.join(str(s)+':'+str(cnt[(q,p)][s]) for s in sorted(cnt[(q,p)]))}" for (qq,p) in sorted(cnt) if qq==q))
for v in (1,2):
    o=segc(v,fuel=60)
    print('value',v,':',' '.join(f"{p}>{N[q]}{s}" for q,p,s in o[:30]))
