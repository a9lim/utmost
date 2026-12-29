# Right-end "visit" abstraction. sigma = the last cells of the tape (sigma[-1] = frontier = 1).
# Arrivals from the left (any order, any number): 
#  alpha: particle (D11) at 0          needs s0 s1 = 11; cell -1 = 0; run until head reaches -1
#  beta : particle at -1, cell -1 = 1  needs s0 = 1; cell -2 = 0; run until head reaches -2
#  gamma: bounce from -3 over [-1,0]=10 needs s0 = 0: s0 := 1
#  delta: bounce at -2 over [0,1]=10   needs s0 s1 = 10: s0 s1 := 01
#  (eps: particle at -2 with s0 = 0 shifts into beta with s0 := 1: covered by gamma∘beta? no: gives
#   beta with s0:=1 directly) -> include 'eps': needs s0=0: s0:=1 then beta.
import sys, re
from sim import T
from collections import deque
PATS=[l.strip() for l in open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','few8','c12.txt')) if l.strip()]
CP=[]
for P in PATS:
    q,rest=P.split(':'); L,rest=rest.split('['); h,R=rest.split(']')
    CP.append((q,L,h,re.compile(R)))
def certain_closed(tape,lo,p,q):
    # tape dict; cells < lo unknown
    F=max(i for i,v in tape.items() if v)
    h=tape.get(p,0)
    right=''.join(str(tape.get(i,0)) for i in range(p+1,F+1))
    known=''.join(str(tape.get(i,0)) for i in range(lo,p))
    for (cq,L,ch,R) in CP:
        if cq!=q or ch!=str(h): continue
        if not any(R.fullmatch(right+'0'*j) for j in range(8)): continue
        if not L.startswith('.*'): continue
        lit=L[2:]
        if len(lit)<=len(known) and re.fullmatch('.*'+lit, known): return True
    return False
def visit(sig, kind, maxs=100000):
    s=list(sig)
    if kind=='gamma':
        if s[0]!=0: return None
        s[0]=1; return ('ok',tuple(s),0)
    if kind=='delta':
        if s[:2]!=[1,0]: return None
        s[0]=0; s[1]=1; return ('ok',tuple(s),0)
    if kind=='eps':
        if s[0]!=0: return None
        s[0]=1; kind='beta'
    tape={i:v for i,v in enumerate(s)}
    F=len(s)-1
    if kind=='alpha':
        if s[:2]!=[1,1]: return None
        tape[-1]=0; p=0; lo=-1; stop=-1
    elif kind=='beta':
        if s[0]!=1: return None
        tape[-1]=1; tape[-2]=0; p=-1; lo=-2; stop=-2
    q='D'; g=0
    for t in range(maxs):
        if p<=stop:
            n=max(i for i,v in tape.items() if v)
            return ('ok',tuple(tape.get(i,0) for i in range(0,n+1)),n-F)
        if certain_closed(tape,lo,p,q): return ('closed',)
        a=T[(q,tape.get(p,0))]
        if a is None: return ('halt',)
        w,d,q2=a; tape[p]=w; p+=d; q=q2
    return ('fuel',)
KINDS=['alpha','beta','gamma','delta','eps']
def explore(K, LIM, starts=None):
    if starts is None:
        starts=[]
        for x in range(2**(K-1)):
            starts.append(tuple(int(c) for c in format(x,'0%db'%(K-1)))+(1,))
    # state: (sigma suffix normalized to last K cells, growth)
    seen={}; dq=deque()
    for s in starts:
        st=(s,0); seen[st]=None; dq.append(st)
    out={'closed':0,'halt':0,'fuel':0}; worst=None
    while dq:
        st=dq.popleft(); sig,g=st
        for k in KINDS:
            r=visit(sig,k)
            if r is None: continue
            if r[0]!='ok': out[r[0]]+=1; continue
            _,s2,dg=r
            g2=g+dg
            s2=s2[-K:] if len(s2)>=K else s2
            n=(s2,g2)
            if g2>=LIM:
                worst=(n,st,k); return seen,out,worst
            if n not in seen: seen[n]=(st,k); dq.append(n)
    return seen,out,worst
if __name__=='__main__':
    K=int(sys.argv[1]); LIM=int(sys.argv[2])
    seen,out,worst=explore(K,LIM)
    print('K',K,'states',len(seen),out,'worst',worst)
    if worst:
        st=worst[1]; path=[(worst[0],worst[2])]
        while seen.get(st) is not None:
            prev,k=seen[st]; path.append((st,k)); st=prev
        path.append((st,'start'))
        for s,k in reversed(path): print('  ',''.join(map(str,s[0])),s[1],k)
