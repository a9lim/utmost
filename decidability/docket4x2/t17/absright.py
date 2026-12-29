# finite abstraction of T17's right end: region = last K cells (ending at the rightmost 1),
# the outside left of it unknown (reads branch). Events: the head enters the region from the left.
# Question: can right growth repeat without bound (a cycle through a growth edge)?
import sys, itertools, collections
K=int(sys.argv[1])
MAXN=2000
def sim(reg, mode, p):
    """reg: dict pos->bit for positions 0..K-1 (region), rightmost 1 at K-1; positions <0 are outside (unknown).
    returns list of (outcome, region_after, growths) over branches. outcome in exit/halt/closed/loop."""
    out=[]
    stack=[(dict(reg),{},mode,p,0,0)]   # region cells, outside known values, mode, p, growths, steps
    while stack:
        c,outs,mode,p,g,n=stack.pop()
        if n>MAXN: out.append(('loop',c,g)); continue
        def get(i):
            if i>=0: return c.get(i,0)
            return outs.get(i)
        # branch on unknown outside reads
        need=[]
        if mode=='A':
            if p<0: out.append(('exit',c,g)); continue
            idx=[p,p-1,p-2]
        else:
            idx=[p,p+1]
        unk=[i for i in idx if i<0 and outs.get(i) is None]
        if unk:
            i=unk[0]
            for v in (0,1):
                o2=dict(outs); o2[i]=v; stack.append((c,o2,mode,p,g,n))
            continue
        def put(i,v):
            if i>=0: c[i]=v
            else: outs[i]=v
        r=max([i for i in c if c[i]]+[-10**9])
        if mode=='A':
            if get(p)==0: put(p,1); stack.append((c,outs,'A',p-1,g,n+1)); continue
            if get(p-1)==1: out.append(('halt',c,g)); continue
            if get(p-2)==0: put(p-2,1); put(p-1,1); put(p,0); stack.append((c,outs,'A',p-3,g,n+1)); continue
            put(p-2,0); stack.append((c,outs,'D',p+1,g,n+1)); continue
        else:
            if p>r: out.append(('closed',c,g)); continue
            if p==r and get(p)==1 and get(p-2)==0 and get(p-3)==1: out.append(('closed',c,g)); continue
            if get(p)==0: put(p-1,0); put(p,1); stack.append((c,outs,'D',p+1,g,n+1)); continue
            if get(p+1)==0:
                put(p,0)
                gg=g+(1 if p==r else 0)
                stack.append((c,outs,'A',p+2,gg,n+1)); continue
            put(p,0); stack.append((c,outs,'D',p+2,g,n+1)); continue
    return out
def normalize(c):
    """region after event -> list of K-bit tuples anchored at rightmost 1 (branching on unknown cells)."""
    ones=[i for i in c if c[i] and i>=0]
    if not ones: return None
    r=max(ones)
    lo=r-K+1
    known=[c.get(i,0) if i>=0 else None for i in range(lo,r+1)]
    unk=[j for j,v in enumerate(known) if v is None]
    res=[]
    for bits in itertools.product((0,1),repeat=len(unk)):
        w=list(known)
        for j,b in zip(unk,bits): w[j]=b
        res.append(tuple(w))
    return res
states=[w for w in itertools.product((0,1),repeat=K) if w[-1]==1]
edges=collections.defaultdict(set); bad=collections.Counter()
for w in states:
    reg={i:w[i] for i in range(K)}
    evs=[('D',0),('A',0)]
    if w[0]==1: evs.append(('D',1))
    if w[0]==0: evs.append(('A',1))
    for mode,p in evs:
        for outc,c,g in sim(reg,mode,p):
            if outc in ('halt','closed'): continue
            if outc=='loop': bad['loop']+=1; continue
            ns=normalize(c)
            if ns is None: bad['empty']+=1; continue
            for v in ns: edges[w].add((v,g>0))
print('states',len(states),'edges',sum(len(v) for v in edges.values()),dict(bad))
# SCC: does any cycle contain a growth edge?
idx={};low={};onst=set();st=[];comp={};cnt=[0];cid=[0]
sys.setrecursionlimit(100000)
def dfs(v):
    idx[v]=low[v]=cnt[0];cnt[0]+=1;st.append(v);onst.add(v)
    for (u,gr) in edges.get(v,()):
        if u not in idx: dfs(u); low[v]=min(low[v],low[u])
        elif u in onst: low[v]=min(low[v],idx[u])
    if low[v]==idx[v]:
        while True:
            u=st.pop();onst.discard(u);comp[u]=cid[0]
            if u==v: break
        cid[0]+=1
for v in states:
    if v not in idx: dfs(v)
gc=[(v,u) for v in edges for (u,gr) in edges[v] if gr and comp[u]==comp[v]]
print('growth edges inside SCCs:',len(gc))
for v,u in gc[:5]: print(''.join(map(str,v)),'->',''.join(map(str,u)))
