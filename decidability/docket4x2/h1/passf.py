import sys, random, itertools, collections
from h1lib import tapeQ, until_lv, Qof
from tok import parse
TS={'a':'01','b':'111','c':'0011'}
E1={'a':'11','b':'011','c':'1011'}; E2={'a':'01','b':'001','c':'1001'}
ET={'T110':'11','T0010':'111'}
def passf(Q):
    toks,term,i=parse(Q)
    if term[0]=='H': return None
    X=Q[i+len(term)-1:]
    out='001'; nxt=['c' if (j+1<len(toks) and toks[j+1]=='c') or (j+1==len(toks) and term=='T0010') else 'x' for j in range(len(toks))]
    for j,t in enumerate(toks):
        out+= (E2 if nxt[j]=='c' else E1)[t]
    return out+ET[term]+X
if __name__=='__main__':
    random.seed(1); ok=0; bad=0
    for t in range(int(sys.argv[1])):
        Q='00'+''.join(random.choice('01') for _ in range(random.randint(2,40)))
        if Q[-1]!='1': continue
        P=passf(Q)
        T=tapeQ(Q); T,p2,n=until_lv(T,0)
        if p2 is None:
            assert P is None; continue
        Q2=Qof(T,p2)
        if P.rstrip('0')==Q2.rstrip('0'): ok+=1
        else:
            bad+=1
            if bad<5: print('MISMATCH',Q,P,Q2)
    print('ok',ok,'bad',bad)
