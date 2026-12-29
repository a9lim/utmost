import sys
from cyc import *
spec=sys.argv[1]; comps=sys.argv[2].split(',')
P,sL,sR,nearL,nearR=setup(spec,comps)
T=P.T
def v(q,s):
    # virtual head value for M2: B,D ->0 ; C,A ->1
    return 0 if q in (1,3) else 1
def dRw(P,t,sL,sR,nearL,nearR):
    kind,src,dst,p1,p2=P.trans[t]
    a,q,s,b=mvlp.decode(P,src); a2,q2,x2,b2=mvlp.decode(P,dst)
    if kind=='R':
        bp,x=p1
        # source right half: x then bp-half; virtual pair (v,x); target: (v', first of bp-half)
        nb_=nearR(sR[bp]) if bp!=0 else 0
        old=(1 if v(q,s)==x else 0)+(1 if (bp!=0 or x!=0) and x==nb_ and bp!=0 else 0)
        new=(1 if (bp!=0 and v(q2,x2)==nb_) else (1 if bp==0 and v(q2,x2)==0 and False else 0))
        return new-old
    else:
        b0,w=p2
        nb_=nearR(sR[b0]) if b0!=0 else 0
        old=(1 if (b0!=0 and v(q,s)==nb_) else 0)
        new=(1 if v(q2,x2)==w else 0)+(1 if (b0!=0 and w==nb_) else 0)
        return new-old
E=walk(P,sL,sR,nearL,nearR,dRw)
from collections import Counter
print(Counter(w for (_,_,w,_) in E))
cyc=poscycle(P.classes,E)
print('pos cycle:',None if cyc is None else [evlp.describe(P,t)+' w=%d'%dRw(P,t,sL,sR,nearL,nearR) for t in cyc])
