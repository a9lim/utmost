"""Check an S-chain table with offset c: value v is [A]1^(v+c).
Reports, for each value, the S-form value reached (or H), and which
entries are read for values >= 2 vs on value 1.
usage: python3 use2.py SPEC c N [blank]"""
import sys
from sim import parse
def T(v): return v//2 if v%2==0 else (3*v+1)//2
def seg(tab,b,blank,fuel=10**7,used=None):
    tape={i:1 for i in range(b)}; pos=-1 if blank else 0; q=0
    for t in range(1,fuel):
        s=tape.get(pos,0); a=tab[q][s]
        if used is not None: used.add((q,s))
        if a is None: return ('H',t)
        w,d,q2=a
        if w: tape[pos]=w
        else: tape.pop(pos,None)
        pos+=d; q=q2
        p=pos+1 if blank else pos
        if q==0 and tape.get(p,0)==1 and tape.get(p-1,0)==0:
            j=0
            while tape.get(p+j,0)==1: j+=1
            if j==len(tape): return (j,t)
    return None
spec=sys.argv[1]; c=int(sys.argv[2]); N=int(sys.argv[3]); blank=len(sys.argv)>4 and sys.argv[4]=='1'
tab=parse(spec); bad=0; allu=set(); u1=set()
for n in range(1,N+1):
    u=set(); r=seg(tab,n+c,blank,used=u)
    if n==1: u1=u; print("value 1:", r)
    if n==2: print("value 2:", r)
    if n>=2: allu|=u
    v=n; ok=set()
    while True:
        e=v%2==0; v=T(v); ok.add(v)
        if e: break
    if n>=3 and (r is None or r[0]=='H' or r[0]-c not in ok): bad+=1; print("BAD",n,r)
names=lambda S: sorted("ABCDEFGH"[q]+str(s) for q,s in S)
print("unread for v>=2:", sorted(set(names({(q,s) for q in range(len(tab)) for s in range(2)}))-set(names(allu))), "value-1 only:", sorted(set(names(u1))-set(names(allu))), "bad", bad)
