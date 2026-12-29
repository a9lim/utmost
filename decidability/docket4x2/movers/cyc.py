import sys, os
sys.path.insert(0,'/Users/a9lim/Work/utmost/.claude/worktrees/agent-addf052ddecd4c070/decidability/docket4x2')
import evlp, dflp, mvlp
M,N=4,2
def setup(spec, comps):
    dflp.COMPS_NOW[:]=comps
    sL,dL,nearL=evlp.product(comps); sR,dR,nearR=evlp.product(comps)
    P=evlp.Problem(spec,comps,False,None,None)
    return P,sL,sR,nearL,nearR
def walk(P,sL,sR,nearL,nearR,deltafn):
    # edges: src->dst weight
    E=[]
    for t,(kind,src,dst,p1,p2) in enumerate(P.trans):
        E.append((src,dst,deltafn(P,t,sL,sR,nearL,nearR),t))
    return E
def poscycle(nV,E):
    # Bellman-Ford longest path: detect positive cycle
    dist=[0]*nV; pred=[None]*nV
    last=None
    for it in range(nV+1):
        last=None
        for (u,v,w,t) in E:
            if dist[u]+w>dist[v]:
                dist[v]=dist[u]+w; pred[v]=(u,t); last=v
        if last is None: return None
    # find cycle
    v=last
    for _ in range(nV): v=pred[v][0]
    cyc=[]; u=v
    while True:
        p,t=pred[u]; cyc.append(t); u=p
        if u==v: break
    return cyc[::-1]
