from m2v import *
import random, collections, sys
def s(w): return ''.join(map(str,w))
random.seed(int(sys.argv[2])); n=int(sys.argv[1]); T=int(sys.argv[3])
seqs=collections.Counter(); maxrun=0; ex=None
for tr in range(T):
    mode=random.random()
    x=[]
    while len(x)<n:
        if mode<0.3: x.append(random.randint(0,1))
        else:
            x+= [0]*random.randint(0,12)
            x+= [1 if random.random()<0.75 else 0 for _ in range(random.randint(1,5))]
    x=tuple(x[:n-1])+(1,)
    orb=[x]; cur=x; ds=[]
    while True:
        r,v=V('B',cur)
        if r!='D': break
        z=strip(v[2:]); ds.append(len(z)-len(cur)); orb.append(z); cur=z
    # consecutive nonnegative steps
    run=0; best=0
    for d in ds:
        run = run+1 if d>=0 else 0
        best=max(best,run)
    for d in ds: seqs[d]+=1
    if best>maxrun: maxrun=best; ex=(s(x),ds)
print(sorted(seqs.items()), maxrun, ex)
