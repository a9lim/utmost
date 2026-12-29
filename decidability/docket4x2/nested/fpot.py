# far-end potential at the F level: need P with cells(Fz)+P(sfx Fz) <= cells(z)+P(sfx z) for all z
import sys, itertools, collections
from F import F
from seg import seq2word
def seqs(maxc):
    # all segment lists with cells<=maxc
    out=[]
    def rec(pre,c):
        if pre: out.append(list(pre))
        for a in range(0,(maxc-c-1)//2+1):
            if c+2*a+1<=maxc:
                pre.append(a); rec(pre,c+2*a+1); pre.pop()
    rec([],0); return out
N=int(sys.argv[1])
zs=seqs(N)
print('words',len(zs))
data=[]
for z in zs:
    r=F(z)
    if r is None: continue
    data.append((tuple(seq2word(z)),tuple(seq2word(r))))
for k in range(2,int(sys.argv[2])+1):
    edges=collections.defaultdict(int)
    for wz,wr in data:
        s1=wz[-k:]; s2=wr[-k:]
        g=len(wr)-len(wz)
        key=(s1,s2)
        edges[key]=max(edges[key],g)
    P=collections.defaultdict(int)
    ok=False
    for it in range(3000):
        ch=False
        for (s1,s2),g in edges.items():
            if P[s2]+g>P[s1]: P[s1]=P[s2]+g; ch=True
        if not ch: ok=True; break
        if max(P.values())>200: break
    print(k,'feasible' if ok else 'positive cycle','maxP',max(P.values()) if P else 0,'edges',len(edges))

def findcycle(k):
    edges=collections.defaultdict(lambda:(-1,None))
    for wz,wr in data:
        s1=wz[-k:]; s2=wr[-k:]; g=len(wr)-len(wz)
        if g>edges[(s1,s2)][0]: edges[(s1,s2)]=(g,(wz,wr))
    nodes=set()
    for a,b in edges: nodes.add(a); nodes.add(b)
    # Bellman-Ford longest path with predecessor tracking
    P={v:0 for v in nodes}; pred={}
    last=None
    for it in range(len(nodes)+1):
        last=None
        for (s1,s2),(g,ex) in edges.items():
            if P[s2]+g>P[s1]: P[s1]=P[s2]+g; pred[s1]=(s2,g,ex); last=s1
        if last is None: return None
    v=last
    for _ in range(len(nodes)): v=pred[v][0]
    cyc=[]; u=v
    while True:
        s2,g,ex=pred[u]; cyc.append((u,s2,g,ex)); u=s2
        if u==v: break
    return cyc
if len(sys.argv)>3:
    cyc=findcycle(int(sys.argv[3]))
    for u,s2,g,(wz,wr) in cyc:
        f=lambda t:''.join(map(str,t[::-1]))
        print('far %s -> %s  g=%d   via z=%s  F(z)=%s'%(f(u),f(s2),g,f(wz),f(wr)))
