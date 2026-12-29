"""Macro check of the zone potential at wall moments for T10."""
import sys, random, re, os
sys.path.insert(0,'/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4dfd5ff4fcc88656/decidability/docket4x2/counters3')
import audit
SPEC='0LA1LB_0RC1RB_1LA0RD_0RB---'
T=audit.parse(SPEC)
PATS=audit.load('/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4dfd5ff4fcc88656/decidability/docket4x2/triage/sets/'+SPEC+'.evctr2')
def units(tape, w, hi):
    out=[]; i=w+1
    while i<=hi:
        z=0
        while tape[i]==1: z+=1; i+=1
        out.append((z, tape[i+1], tape[i+2], i-z)); i+=3
    return out
def phi(tape,w,hi):
    us=units(tape,w,hi)
    m=len(us)
    ds=[u[1] for u in us]
    zs=[j for j,u in enumerate(us) if u[0]==1]
    bad=[j for j,u in enumerate(us) if u[0]>=2 or u[2]==1]
    U=[]
    tops=[j for j,u in enumerate(us) if u[0] or u[1] or u[2]]
    top=tops[-1] if tops else 0
    D=0
    for j in zs:
        U.append(sum(ds[i]<<(i-j) for i in range(j,m)))
        D+=top-j
    j1=zs[0] if zs else m
    C1=sum((1-ds[i])<<i for i in range(j1))
    global CFULL
    CFULL=sum((1-ds[i])<<i for i in range(top+1)) if tops else 0
    return us, U, C1, bad, D
def show(us):
    return ' '.join(('W%d'%u[0] if u[0]>=2 else ('F' if u[0]==1 else ''))+str(u[1])+('!' if u[2] else '') for u in us)
def run(q,cells,pos,N,verbose=False):
    off=1500
    L=len(cells)+2*off
    tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off
    prevA=False; hist=[]
    for t in range(N):
        if t%8==0 and audit.member(PATS,q,tape,pos): return 'enter',t,hist
        if pos<=1 or pos>=L-2: return 'edge',t,hist
        a=T[q,tape[pos]]
        if a is None: return 'halt',t,hist
        w,d,q2=a
        if q==0 and tape[pos]==1 and tape[pos-1]==1:
            if audit.member(PATS,q,tape,pos): return 'enter',t,hist
            # wall moment: B at pos-1 reading 1
            ww=pos
            while tape[ww+1]==1: ww+=1
            hi=max(i for i in range(L) if tape[i]) 
            us,U,C1,bad,D=phi(tape,ww,hi)
            hist.append((t,ww,us,U,C1,bad,D,CFULL))
        tape[pos]=w; pos+=d; q=q2
    return 'fuel',N,hist
if __name__=='__main__':
    s=sys.argv[1]; N=int(sys.argv[2])
    q='ABCD'.index(s[0]); body=s[2:]; i=body.index('['); cells=[int(c) for c in body.replace('[','').replace(']','')]
    res,t,hist=run(q,cells,i,N)
    print(res,t)
    for (t,ww,us,U,C1,bad,D,CF) in hist:
        print('%6d w=%d'%(t,ww), 'SU=%d'%sum(U), 'C1=%d'%C1, U, show(us))
