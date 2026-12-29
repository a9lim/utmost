# T18: C entering the processed region (1|110)* + "11" from a turn "0 1 [0]".
import itertools,collections,sys
from trace import parse
T=parse('1LA0LB_0LC---_0RD0RA_1RC0RC')
def go(word,q,p,stopleft,lim=100000):
    tape={i:c for i,c in enumerate(word)};hi=len(word)-1;ev=[]
    for t in range(lim):
        if p<stopleft: return ('left','ABCD'[q],ev,''.join(str(tape.get(i,0)) for i in range(0,hi+1)))
        s=tape.get(p,0);a=T[(q,s)]
        if a is None: return ('halt',p,ev,'')
        ww,d,nq=a
        if d==1 and p+1>hi: hi=p+1;ev.append(t)
        tape[p]=ww;p+=d;q=nq
        if p>hi+3: return ('esc',None,ev,'')
    return ('lim',None,ev,'')
out=collections.Counter()
K=int(sys.argv[1])
for k in range(0,K+1):
    for toks in itertools.product(['1','110'],repeat=k):
        w='010'+''.join(toks)+'11'
        r=go([int(c) for c in w],2,2,0)
        out[(r[0],r[1],len(r[2]))]+=1
        if k<=3: print(w,r[0],r[1],len(r[2]),r[3])
print(out)
