import sys
sys.path.insert(0,'/Users/a9lim/Work/utmost/.claude/worktrees/agent-addf052ddecd4c070/decidability/docket4x2')
import evlp, dflp, mvlp
from collections import defaultdict, deque
spec=sys.argv[1]; comps=sys.argv[2].split(','); dflp.EVENTS=sys.argv[3].split(',')
dflp.COMPS_NOW[:]=comps
P=evlp.Problem(spec,comps,False,None,None)
sL,_,_=evlp.product(comps)
levels,live,need,why=mvlp.search(P,50,True,False)
print(why,len(levels),'levels')
L=set(live)
adj=defaultdict(list)
for t in live:
    k,s,d,_,_=P.trans[t]; adj[s].append((d,t))
def name(c):
    a,q,s,b=mvlp.decode(P,c)
    return '(%s|%s[%d]|%s)'%(sL[a],'ABCD'[q],s,sL[b])
seen=set()
for t in live:
    if t not in need: continue
    k,s,d,_,_=P.trans[t]
    # BFS from d back to s
    prev={d:None}; dq=deque([d])
    while dq:
        u=dq.popleft()
        if u==s: break
        for v,tt in adj[u]:
            if v not in prev: prev[v]=(u,tt); dq.append(v)
    if s not in prev: continue
    path=[]; u=s
    while u!=d:
        pu,tt=prev[u]; path.append(tt); u=pu
    cyc=[t]+path[::-1]
    key=frozenset(cyc)
    if key in seen: continue
    seen.add(key)
    print('cycle len',len(cyc), ' needs:',sum(1 for x in cyc if x in need))
    for x in cyc:
        k,s2,d2,_,_=P.trans[x]
        print('   %s %s -> %s %s'%(k,name(s2),name(d2),'*' if x in need else ''))
    if len(seen)>=int(sys.argv[4]): break
