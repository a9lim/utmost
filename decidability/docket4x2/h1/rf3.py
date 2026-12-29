import sys, random, collections
from h1lib import mstep
def run(T,p,maxn=10**5):
    n=0; ev=[]; start=p; mn=p
    while n<maxn:
        ks=[i for i,v in T.items() if v]
        if p<min(ks): ev.append(('LF',start-mn)); return ev
        if p+1>max(ks) and n>0:
            suf=''.join(str(T.get(i,0)) for i in range(p-7,p+1))
            ev.append(('RF',start-mn,suf)); start=p; mn=p
        p2=mstep(T,p); n+=1
        if p2 is None:
            ev.append(('H',start-mn,''.join(str(T.get(i,0)) for i in range(p-3,p+3)))); return ev
        p=p2; mn=min(mn,p)
    return ev
random.seed(int(sys.argv[1])); pat=collections.Counter(); exc=collections.Counter()
for t in range(int(sys.argv[2])):
    L=int(sys.argv[3]); bits=[random.randint(0,1) for _ in range(L)]+[0]
    T={i:bits[i] for i in range(L+1)}; p=L
    ev=run(T,p)
    pat[' > '.join(e[0]+('' if e[0]!='RF' else ':'+e[2][-6:]) for e in ev)]+=1
    for e in ev: exc[(e[0],min(e[1],12))]+=1
for k,v in pat.most_common(25): print(v,k)
print(sorted(exc.items()))
