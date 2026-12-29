"""Smallest k such that the segment from a small value (1, 2, ...) produces a
window of k consecutive reads (state,symbol) that no segment from a value
>= vmin produces. A halt needs at least that much lookahead (k-1 extra
states, roughly, if the end is to be told apart without changing the
table's ordinary moves)."""
import sys
from tr import parse
N="ABCDEFGH"
def segreads(tab,v,c,blank,fuel):
    b=v+c; tape={i:1 for i in range(b)}; pos=-1 if blank else 0; q=0; out=[]
    for t in range(fuel):
        s=tape.get(pos,0); out.append((q,s))
        a=tab[q][s]
        if a is None: return out
        w,d,q2=a
        if w: tape[pos]=w
        else: tape.pop(pos,None)
        pos+=d; q=q2
        p=pos+1 if blank else pos
        if q==0 and tape.get(p,0)==1 and tape.get(p-1,0)==0:
            j=0
            while tape.get(p+j,0)==1: j+=1
            if j==len(tape): return out
    return out
spec=sys.argv[1]; c=int(sys.argv[2]); blank=sys.argv[3]=='1'; vmin=int(sys.argv[4]); small=[int(x) for x in sys.argv[5].split(',')]
tab=parse(spec)
big=[segreads(tab,v,c,blank,10**7) for v in range(vmin,120)]
for v in small:
    sm=segreads(tab,v,c,blank,400)
    for k in range(1,40):
        B=set()
        for r in big:
            for i in range(len(r)-k+1): B.add(tuple(r[i:i+k]))
        new=[i for i in range(len(sm)-k+1) if tuple(sm[i:i+k]) not in B]
        if new:
            i=new[0]; print(f"value {v}: depth {k}, first new window at step {i}: {' '.join(N[q]+str(s) for q,s in sm[i:i+k])}"); break
    else: print(f"value {v}: no new window up to 39")
