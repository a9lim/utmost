# sub-walk from C at 0 (tape[0]=0, tape[-1]=0, left context: a far 1 at -100 so carries go somewhere)
# run until C < 0; report return type and the tape from 0 at that moment (up to hi), hi.
import sys
from itertools import product
from collections import Counter, defaultdict
def sw(W, maxsteps=10**5):
    S={i for i,c in enumerate(W) if c=='1'}; x=0; hi=0
    FAR=-100; S.add(FAR)
    for t in range(maxsteps):
        if x<0: break
        hi=max(hi,x)
        if x not in S:
            if not any(p>=x for p in S): return ('Crun',None,None,hi)
            if x+1 in S: S.discard(x+1); x=x+1
            else: S.add(x); x=x+2
        else:
            S.discard(x)
            y=max(p for p in S if p<x)
            if y==x-1: return ('H',None,None,hi)
            S.discard(y); S.add(y+1)
            if y<0:
                typ='c'; 
                # report tape >=0
                S.discard(y+1); S.discard(FAR)
                return ('c', x, ''.join('1' if i in S else '0' for i in range(0,hi+1)), hi)
            if y-1 in S: S.discard(y-1); x=y
            else: x=y-2
    S.discard(FAR)
    typ='a' if x==-1 else ('b' if x==-2 else '?%d'%x)
    return (typ, x, ''.join('1' if i in S else '0' for i in range(0,hi+1)), hi)
if __name__=='__main__':
    N=int(sys.argv[1])
    c=Counter(); tab=defaultdict(set)
    for n in range(1,N+1):
        for ws in product('01',repeat=n):
            W='0'+''.join(ws)
            if W[-1]=='0' and n>0: continue
            r=sw(W)
            c[r[0]]+=1
            if r[0] in 'abc':
                Q=(W+'0'*50)[:r[3]+1]
                tab[(r[0],Q)].add(r[2])
    print(c)
    bad=[k for k,v in tab.items() if len(v)>1]
    print('Q with several outputs:',len(bad), bad[:5])
    print('distinct Q:',len(tab))
    for k in sorted(tab, key=lambda k:(len(k[1]),k))[:60]: print(k, tab[k])
