import itertools, random, re
from vmodel import vbounce
def isclean(V,h): return h==1 and len(V)%2==0 and all(V[i]==(2 if i%2==0 else 1) for i in range(len(V)))
def run(V,h,maxb=100000):
    rf=0; k=0
    while k<maxb:
        if isclean(V,h): return 'c',k,rf
        w=h
        while w<len(V) and V[w]!=0: w+=1
        if w==len(V): rf+=1
        r=vbounce(V,h)
        if r is None: return 'h',k,rf
        V,h=r; k+=1
    return '?',k,rf
pat=re.compile(r'^21(21|01)*$')
bad=0; maxrf=0; n=0
def states(L):
    for n in range(1,L+1):
        for w in itertools.product((0,1,2),repeat=n-1):
            V=[2]+list(w)
            for h in range(1,n+1):
                if 0 in V[:h]: break
                yield V,h
for V,h in states(11):
    n+=1
    kind,k,rf=run(V,h)
    s=''.join(map(str,V))
    pred = bool(pat.match(s))
    if kind=='?' : print('LOOP',s,h); bad+=1
    if (kind=='c')!=pred: bad+=1; print('class mismatch',s,h,kind) if bad<10 else 0
    if kind!='c': maxrf=max(maxrf,rf)
print('exhaustive',n,'bad',bad,'max rf (non-clean)',maxrf)
random.seed(11); bad=0; maxrf=0
for t in range(20000):
    L=random.randint(2,80)
    p1=random.random()
    V=[2]+[random.choice([0,1,2]) if random.random()>p1 else 1 for _ in range(L-1)]
    zs=[i for i,x in enumerate(V) if x==0]
    hmax=zs[0] if zs else len(V)
    h=random.randint(1,hmax)
    kind,k,rf=run(V,h)
    s=''.join(map(str,V))
    pred=bool(pat.match(s))
    if kind=='?' or (kind=='c')!=pred: bad+=1
    if kind!='c': maxrf=max(maxrf,rf)
print('random 20000 bad',bad,'max rf',maxrf)
