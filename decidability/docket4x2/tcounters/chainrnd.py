import sys, random, collections
from chain import chain
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); T=int(sys.argv[3])
pat=collections.Counter(); mx=collections.Counter(); worst=None
for _ in range(T):
    n=random.randint(N//2,N); x=[0,0]
    mode=random.random()
    while len(x)<n:
        if mode<0.5:
            x+=[0]*random.randint(0,8); x+=[1 if random.random()<0.7 else 0 for _ in range(random.randint(1,6))]
        else:
            x+=random.choice([[1,0,0],[1,0],[1,1,0],[0,0],[1,1,1,0],[0,1],[1]])
    x=tuple(x[:n-1])+(1,)
    hs,ws=chain(x)
    for h in hs: mx[h]+=1
    for k in range(len(hs)-1): pat[(hs[k],hs[k+1])]+=1
    s=0; best=0
    for h in hs: s+=h-2; best=max(best,s)
    if worst is None or best>worst[0]: worst=(best,''.join(map(str,x)),hs)
print('h',sorted(mx.items())); print('pairs',sorted(pat.items())); print('max partial sum of (h-2):',worst)
