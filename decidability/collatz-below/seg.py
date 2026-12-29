import sys
from sim import parse
def T(v): return v//2 if v%2==0 else (3*v+1)//2
def seg(tab,n,fuel=10**7):
    tape={i:1 for i in range(n)}; pos=0; q=0
    for t in range(1,fuel):
        s=tape.get(pos,0); a=tab[q][s]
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
tab=parse(sys.argv[1])
for n in range(1,40):
    v=n;M=n
    while True:
        e=v%2==0; v=T(v); M=max(M,v)
        if e: break
    r=seg(tab,n)
    print(n,r,M, r[1]/M**2 if r else None)
