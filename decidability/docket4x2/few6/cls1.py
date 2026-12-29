import os
# #1: from canonical visits B:[0]011 P t, the next event (halt/closed/next visit class) and how far it reads. few6.
import sys,itertools
from collections import Counter,defaultdict
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','narrow'))
import fmap
M='---0LB_1RC1LC_0RD0LD_1LA1RD'
tm=fmap.parse(M)
closed=[fmap.Pat(l.strip()) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'c1.txt')) if l.strip()]
CL=['01101010','01101101','1010101','10110101','10110110']
def cls(s):
    for c in CL:
        if s.startswith(c): return c
    return None
def nxt(word,steps=100000):
    # B at cell 0, word from cell 1. run to next config B, left blank, head 0, right 011..., or halt/closed
    tape={i+1:int(c) for i,c in enumerate(word)}
    q=1;pos=0;lo=0;hi=len(word);mx=0
    for t in range(steps):
        x=tape.get(pos,0); tr=tm[q,x]
        if tr is None: return ('halt',mx,t)
        w,d,q=tr; tape[pos]=w; pos+=d; lo=min(lo,pos); mx=max(mx,pos)
        if q==1 and pos==lo and tape.get(pos,0)==0 and tape.get(pos+1,0)==0 and tape.get(pos+2,0)==1 and tape.get(pos+3,0)==1 and all(tape.get(k,0)==0 for k in range(lo-1,pos)):
            hi2=max(k for k,v in tape.items() if v) if any(tape.values()) else pos
            s=''.join(str(tape.get(k,0)) for k in range(pos+1,hi2+1))
            if any(c.match(q,tape,pos,lo,hi2) for c in closed): return ('closed@visit',mx,t)
            return ('visit',s,mx,t,pos)
        if any(c.match(q,tape,pos,lo,max(hi,mx)) for c in closed): return ('closed',mx,t)
    return ('run',mx,steps)
if __name__=='__main__':
    L=int(sys.argv[1])
    for P in CL:
        R=Counter(); reach=Counter()
        for n in range(0,L+1):
            for bits in itertools.product('01',repeat=n):
                t=''.join(bits)
                if n and t[-1]=='0': continue
                o=nxt('011'+P+t)
                if o[0]=='visit':
                    s=o[1]; c=cls(s[3:])
                    R[('visit',c)]+=1
                    reach[o[2]-(3+len(P))]+=1
                else:
                    R[o[0]]+=1; reach[o[1]-(3+len(P))]+=1
        print(P,dict(R),'max reach beyond P:',max(reach))
