"""For each entry of an S-chain table (offset c), the smallest value v
whose segment S(v) -> next S form reads it, and the largest such v up to N.
An entry read only by segments from values <= K could be made the halt
when the machine is allowed to halt on entering {1..K}.
usage: python3 small.py SPEC c N"""
import sys
from sim import parse
def seg(tab,b,fuel=10**7,used=None):
    tape={i:1 for i in range(b)}; pos=0; q=0
    for t in range(1,fuel):
        s=tape.get(pos,0); a=tab[q][s]
        used.add((q,s))
        if a is None: return ('H',t)
        w,d,q2=a
        if w: tape[pos]=w
        else: tape.pop(pos,None)
        pos+=d; q=q2
        if q==0 and tape.get(pos,0)==1 and tape.get(pos-1,0)==0:
            j=0
            while tape.get(pos+j,0)==1: j+=1
            if j==len(tape): return (j,t)
    return None
spec=sys.argv[1]; c=int(sys.argv[2]); N=int(sys.argv[3])
tab=parse(spec); first={}; last={}; cnt={}
for v in range(1,N+1):
    if v+c<1: continue
    u=set(); seg(tab,v+c,used=u)
    for e in u:
        first.setdefault(e,v); last[e]=v; cnt[e]=cnt.get(e,0)+1
order=sorted(first, key=lambda e: (cnt[e], last[e]))
print(" ".join("%s%d:n%d,max%d" % ("ABCDEF"[q],s,cnt[(q,s)],last[(q,s)]) for q,s in order[:5]))
