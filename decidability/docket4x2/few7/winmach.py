# window machine with adversary at P. Tape = cells [lo, P) as dict-free list with base.
# start: visit at f (C on 0), window content w = cells [f, P).
# explore all paths until next visit / halt / settle-left; adversary at exit: return at P-1 in A,B,C,D (C: bounce) or never.
import sys
from collections import deque
TR={(0,1):(0,-1,1),(1,0):(1,1,2),(1,1):(0,-1,3),(2,0):(1,1,1),(2,1):(0,1,2),(3,0):(0,-1,2),(3,1):(1,-1,0)}
VIS=(0,0,0,1,0,0)
def explore(w, P, f, maxnodes=200000, leftlim=6):
    # positions absolute; window cells f..P-1 ; left of f blank
    base=f-leftlim
    tape0=tuple([0]*leftlim+list(w))   # index i <-> pos base+i
    start=(tape0, f, 2, False)  # (tape, head, state, exited_flag)
    seen=set([start]); dq=deque([start])
    results=set(); bad=[]
    nodes=0
    first=True
    while dq:
        tape,p,q,ex=dq.popleft(); nodes+=1
        if nodes>maxnodes: return None,'blowup'
        i=p-base
        x=tape[i]
        # visit check (not at the start config itself)
        if not (tape==tape0 and p==f and q==2 and not ex):
            if q==2 and x==0 and not any(tape[:i]) and i+6<len(tape) and tuple(tape[i+1:i+7])==VIS:
                nw=tape[i:]
                results.add((p, nw, ex))
                continue
        a=TR.get((q,x))
        if a is None: continue  # halt
        t=list(tape); t[i]=a[0]; np_=p+a[1]; nq=a[2]
        t=tuple(t)
        if np_>=P:
            # exit: adversary returns at P-1 in A,B,D (L-sweep) or C (bounce), or never
            for rq in (0,1,2,3):
                st=(t,P-1,rq,True)
                if st not in seen: seen.add(st); dq.append(st)
            continue
        if np_-base<0:
            bad.append(('leftlim',p,q)); continue
        st=(t,np_,nq,ex)
        if st not in seen: seen.add(st); dq.append(st)
    return results,bad
if __name__=='__main__':
    P=int(sys.argv[1])
    # initial windows: visit at 0, cells 0..P-1 = 0000 1 00 + free
    import itertools
    frontier=[]
    for free in itertools.product([0,1],repeat=P-7):
        frontier.append((0,tuple([0,0,0,0,1,0,0]+list(free))))
    W=set(frontier); todo=list(frontier); noexit=[]
    rounds=0
    while todo and len(W)<400:
        f,w=todo.pop()
        res,bad=explore(w,P,f)
        if res is None: print('blowup',f,w); break
        if bad: print('bad',f,w,bad[:3])
        for (p,nw,ex) in res:
            if not ex: noexit.append((f,w,p,nw))
            key=(p,nw)
            if key not in W: W.add(key); todo.append(key)
    print('windows',len(W),'noexit',len(noexit))
    for x in noexit[:10]: print('  NOEXIT', x)
    for (f,w) in sorted(W, key=lambda x:(-x[0],x[1]))[:60]: print('  ',f,''.join('#' if c else '.' for c in w))
