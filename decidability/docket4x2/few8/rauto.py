# Right-end automaton for #12: R = cells from boundary b rightwards (then blank).
# Entry: head moves right into b in state B or D. Run until exit (head to b-1), visit, halt, or runaway.
import sys
from collections import deque
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
S='ABCD'
def respond(R, q, maxsteps=100000):
    tape=list(R)+[0]*200; p=0
    for t in range(maxsteps):
        x=tape[p]
        if q==1 and x==0 and p>=2 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:]):
            # visit: R' = cells up to p-1 (the new word's near part), report
            return ('V', tuple(tape[:p]))
        a=TR.get((q,x))
        if a is None: return ('H',)
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p<0:
            n=len(tape)
            while n>0 and tape[n-1]==0: n-=1
            return ('X', S[q], tuple(tape[:n]))
        if p>150: return ('run',)
    return ('long',)
def explore(R0, maxn=5000):
    seen={R0:0}; dq=deque([R0]); edges={}
    while dq:
        R=dq.popleft()
        for q in (1,3):
            r=respond(list(R),q)
            edges[(R,S[q])]=r
            if r[0]=='X':
                R2=r[2]
                if R2 not in seen:
                    seen[R2]=len(seen); dq.append(R2)
                    if len(seen)>maxn: return seen,edges,'big'
    return seen,edges,'ok'
if __name__=='__main__':
    k=int(sys.argv[1])
    R0=(0,0,1) if k<0 else tuple([0,0]+[1]*(k+2)+[0,1])
    seen,edges,st=explore(R0)
    print(st, len(seen))
    for R in sorted(seen,key=seen.get)[:80]:
        print(seen[R], ''.join(map(str,R)), '  B->', fmt(edges.get((R,'B'))) if False else '', end='')
        for q in 'BD':
            e=edges.get((R,q))
            if e is None: continue
            if e[0]=='X': print('  %s->%s:%d'%(q,e[1],seen[e[2]]), end='')
            elif e[0]=='V': print('  %s->V(%s)'%(q,''.join(map(str,e[1]))), end='')
            else: print('  %s->%s'%(q,e[0]), end='')
        print()
