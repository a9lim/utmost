# Far-end potential search for M1's left visits.
# mu(w) = len(w) + P(sfx_k(w)), sfx_k = far k cells (whole word if shorter).
# For len(w) > k the bound mu(V w) <= mu(w) propagates through the recursion;
# the base is every tail of length <= k: P(w) >= P(sfx_k(V w)) + (len(Vw) - len(w)).
import sys, itertools
# M1 = ---1LB_1RC0LB_0RB0LD_1LA0LD ; deeper = +1 (L on the left side)
T={(0,0):None,(0,1):(1,1,1),(1,0):(1,-1,2),(1,1):(0,1,1),(2,0):(0,-1,1),(2,1):(0,1,3),(3,0):(1,1,0),(3,1):(0,1,3)}
def visit(q,w,fuel=10**6):
    tape=list(w)+[0]*64; pos=0
    while fuel>0:
        fuel-=1
        if pos>=len(tape)-1: tape+=[0]*64
        a=T[(q,tape[pos])]
        if a is None: return 'H'
        wr,d,q2=a; tape[pos]=wr; pos+=d; q=q2
        if pos<0:
            while tape and tape[-1]==0: tape.pop()
            return tuple(tape)
    return 'F'
def sfx(u,k): return u[-k:] if len(u)>k else u
def run(k, sonly):
    nodes=[()]
    for n in range(1,k+1):
        for bits in itertools.product((0,1),repeat=n-1):
            w=bits+(1,)
            if sonly and any(w[i]==0 and w[i+1]==0 for i in range(n-1)): continue
            nodes.append(w)
    edges=[]
    for w in nodes:
        for q in (0,1,3):
            r=visit(q,w)
            if r=='F': print('FUEL',q,w); return
            if r=='H': continue
            edges.append((w,sfx(r,k),len(r)-len(w),q))
    P={w:0 for w in nodes}
    for it in range(4*len(nodes)+5):
        ch=False
        for w,s,g,q in edges:
            if s not in P: P[s]=0
            if P[s]+g>P[w]: P[w]=P[s]+g; ch=True
        if not ch: break
        if max(P.values())>1000: break
    ok=not ch
    mx=max(P.values())
    return ok,mx,P,edges
if __name__=='__main__':
    sonly=sys.argv[1]=='S'
    for k in range(1,int(sys.argv[2])+1):
        res=run(k,sonly)
        if res is None: break
        ok,mx,P,edges=res
        print(k, 'feasible' if ok else 'POSITIVE CYCLE', 'maxP=',mx, 'nodes',len(P), 'maxgrowth',max(g for _,_,g,_ in edges))
