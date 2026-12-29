import sys, random, collections
from m2F import F, strip
from m2ch import chain
def s(w): return ''.join('1' if b else '.' for b in w)
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); T=int(sys.argv[3])
gc=collections.Counter(); pairs=collections.Counter(); worst=(-99,None); viol=[]
for _ in range(T):
    n=random.randint(N//2,N); x=[]
    mode=random.random()
    while len(x)<n:
        if mode<0.3:
            x+=[0]*random.randint(0,8); x+=[1 if random.random()<0.7 else 0 for _ in range(random.randint(1,6))]
        elif mode<0.6:
            x+=random.choice([[1,0,0],[1,0],[1,1,0],[0,0],[1,1,1,0],[0,1],[1],[0]])
        elif mode<0.8:
            x.append(1 if random.random()<random.random() else 0)
        else:
            x+=random.choice([[1,0,0],[1,0],[0,0,0],[1,1,0,1],[0,0]])
    y=(0,0)+tuple(x[:n-1])+(1,)
    F.cache_clear()
    c=chain(y)
    gs=[g for u,g in c if g is not None]
    L0=len(c[0][0]); mx=max(len(u) for u,g in c)-L0
    if mx>worst[0]: worst=(mx,s(y),gs)
    for g in gs: gc[g]+=1
    for a,b in zip(gs,gs[1:]): pairs[(a,b)]+=1
    for k in range(len(gs)):
        if gs[k]>=6 or (gs[k]>=4 and k+1<len(gs) and gs[k]+gs[k+1]>7): viol.append((s(y),gs)); break
print('G',sorted(gc.items())); print('pairs',sorted(pairs.items())); print('max |u_j|-|u_0|',worst[0],worst[2]); print('violations',len(viol)); 
for v in viol[:3]: print(v)
