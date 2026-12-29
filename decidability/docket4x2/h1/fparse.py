# The parse of Q' = 0 F(sigma) G(term) X as a 4-state transducer on sigma (leftover in {'0','1','','11'}).
import random, itertools, collections
from passf import passf
from tok import parse
TS={'a':'01','b':'111','c':'0011'}
F={'a':'11','b':'110','c':'0110'}
G={'T110':'1111','T0010':'01111'}
# leftover --t--> (emitted tokens, new leftover | stop)
D={('0','a'):('a','1'),('0','b'):('a','H10'),('0','c'):('c','0'),
   ('1','a'):('b',''),('1','b'):('b','0'),('1','c'):('','H10'),
   ('','a'):('','11'),('','b'):('','T110'),('','c'):('a','H10'),
   ('11','a'):('b','1'),('11','b'):('b','H10'),('11','c'):('','T110')}
def predict(sig):
    assert sig[0]=='c'; out='c'; lo='0'
    for t in sig[1:]:
        e,lo=D[(lo,t)]; out+=e
        if lo[:1] in ('H','T'): return out,lo
    return out,lo
bad=0; n=0; ctr=collections.Counter()
for L in range(1,9):
    for rest in itertools.product('abc',repeat=L-1):
        sig='c'+''.join(rest)
        for term in G:
            for X in ('0000000','1110000','0110000','0011000'):
                Q=''.join(TS[t] for t in sig)+{'T110':'110','T0010':'0010'}[term]+X
                toks,tm,i=parse(Q)
                if ''.join(toks)!=sig or tm!=term: continue
                Q2=passf(Q); t2,tm2,i2=parse(Q2)
                out,lo=predict(sig)
                n+=1
                if lo[:1] in ('H','T'):
                    ok=(''.join(t2)==out and tm2==lo); ctr['mid-'+lo]+=1
                else:
                    ok=''.join(t2).startswith(out); ctr['reach-G']+=1
                bad+= not ok
print(n,'checked',bad,'bad',ctr)
