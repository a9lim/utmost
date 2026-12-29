import sys
from trace import parse
def run(spec,w,q,p,lim=10**7,K=14,verbose=True):
    T=parse(spec);tape={i:c for i,c in enumerate(w)};hi=len(w)-1;lo=0;ev=[]
    for t in range(lim):
        s=tape.get(p,0);a=T[(q,s)]
        if a is None:
            return ('halt',t,p,ev)
        ww,d,nq=a
        if d==1 and p+1>hi:
            hi=p+1
            ev.append((t,'ABCD'[q],p,''.join(str(tape.get(i,0)) for i in range(p-K,p+1))))
        tape[p]=ww;p+=d;q=nq
        if p<lo: lo=p
    return ('lim',t,p,ev)
if __name__=='__main__':
    spec=sys.argv[1];w=[int(c) for c in sys.argv[2]];q='ABCD'.index(sys.argv[3]);p=int(sys.argv[4])
    r=run(spec,w,q,p)
    print(r[0],r[1],'halt at',r[2],'len',len(w))
    for e in r[3]: print(' ',e)
