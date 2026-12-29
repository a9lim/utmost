# for each growth round (L increases), the leftmost changed cell (net) relative to the initial last 1 L0, and to L
import sys, itertools, collections, random
sys.argv_save=sys.argv; sys.argv=['x','1','1']
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import lpq
sys.argv=sys.argv_save
def L1(t): return max([i for i,c in enumerate(t) if c],default=-1)
def lc(a,b):
    n=max(len(a),len(b)); a=a+[0]*(n-len(a)); b=b+[0]*(n-len(b))
    for i in range(n):
        if a[i]!=b[i]: return i,(a[i],b[i])
    return None,None
N=int(sys.argv[1])
rel=collections.Counter(); rel2=collections.Counter(); ch=collections.Counter()
words=[]
for n in range(1,N+1):
    for w in itertools.product((0,1),repeat=n):
        if w[-1]==0: continue
        words.append(w)
random.seed(1)
for tr in range(int(sys.argv[2])):
    n=random.randint(20,60); x=[]
    while len(x)<n:
        x+=[0]*random.randint(0,12); x+=[1 if random.random()<0.75 else 0 for _ in range(random.randint(1,5))]
    words.append(tuple(x[:n-1])+(1,))
for w in words:
    L0=len(w)-1
    for q in 'BC':
        sn,r=lpq.rounds(q,w)
        for k,(a,b) in enumerate(zip(sn,sn[1:])):
            if k==0: continue
            if L1(b)>L1(a):
                i,c=lc(a,b)
                rel[i-L0]+=1; rel2[L1(a)-i]+=1; ch[c]+=1
print('leftmost change - L0:',sorted(rel.items()))
print('L - leftmost change:',sorted(rel2.items()))
print(ch)
