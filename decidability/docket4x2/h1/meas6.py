import sys, itertools, collections, random
from passf import passf
from tok import parse
from meas2 import z00, odd1
def zo(Q): Q=Q.rstrip('0'); return z00(Q)+odd1(Q)
def Xlen(Q):
    toks,tm,i=parse(Q); return len(Q[i+len(tm)-1:].rstrip('0'))
def mu(Q): return (zo(Q), Xlen(Q))
def check(Qs):
    st=collections.Counter(); bad=[]
    for Q in Qs:
        for it in range(500):
            toks,tm,i=parse(Q)
            if tm[0]=='H': break
            Q2=passf(Q)
            if parse(Q2)[1][0]=='H': st['->H']+=1; break   # halts next: no measure needed
            a,b=mu(Q),mu(Q2)
            st['<' if b<a else 'BAD']+=1
            if b>=a and len(bad)<5: bad.append((Q,Q2,a,b))
            Q=Q2
    return st,bad
if __name__=='__main__':
    if sys.argv[1]=='exh':
        Qs=['00'+''.join(b) for L in range(1,int(sys.argv[2])+1) for b in itertools.product('01',repeat=L)]
    else:
        random.seed(int(sys.argv[3])); Qs=['00'+''.join(random.choice('01') for _ in range(int(sys.argv[2])))+'1' for _ in range(int(sys.argv[4]))]
    Qs=[q for q in Qs if q[-1]=='1']
    st,bad=check(Qs); print(st); [print(b) for b in bad]
