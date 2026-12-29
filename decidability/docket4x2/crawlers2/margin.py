# One-sided Margin probe: is the set of right-margin words reachable under visits from every
# entering state finite (<= W words of <= D cells), each visit halting, returning, or escaping?
import sys
from famcheck import mirror
def parse(spec):
    T={}
    for q,row in enumerate(spec.split('_')):
        for s in range(2):
            a=row[3*s:3*s+3]
            T[(q,s)]=None if a[0]=='-' else (int(a[0]),1 if a[1]=='R' else -1,ord(a[2])-65)
    return T
def trim(u):
    u=list(u)
    while u and u[-1]==0: u.pop()
    return tuple(u)
def visit(T,u,q,K):
    tape=dict(enumerate(u,1));p=1;hist={}
    for t in range(K):
        if p==0: return ('ret',trim(tape.get(i,0) for i in range(1,max(tape)+1)))
        s=tape.get(p,0);a=T[(q,s)]
        if a is None: return ('halt',None)
        w,d,nq=a;tape[p]=w;p+=d;q=nq
        # escape detection: state + window around head beyond which all blank, and head beyond all written nonzero cells region
        hi=max([i for i in tape if tape[i]]+[0])
        if p>hi+1:
            key=(q,tuple(tape.get(i,0) for i in range(p-6,p)))
            if key in hist: return ('loop',None)
            hist[key]=p
    return ('timeout',None)
def side(spec,W=200,D=24,K=4000):
    T=parse(spec);E=sorted({a[2] for a in T.values() if a and a[1]==1})
    seen={():1};todo=[()];bad=None
    while todo:
        u=todo.pop()
        for q in E:
            o,v=visit(T,u,q,K)
            if o=='timeout': return False,'timeout on %s from %s'%(''.join(map(str,u)),'ABCD'[q]),len(seen)
            if o=='ret':
                if v not in seen:
                    if len(v)>D or len(seen)>=W: return False,'too many/long words',len(seen)
                    seen[v]=1;todo.append(v)
    return True,'ok',len(seen)
if __name__=='__main__':
    spec=sys.argv[1]
    print(spec,'R',side(spec),'L',side(mirror(spec)))
