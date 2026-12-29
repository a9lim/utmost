"""Token-level transitions of #34's left pass: (state, token j, first runs of R) -> (state', R')."""
import sys, random, collections
from lptok import lp, R
from vis import word, runs, M34, M28
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
M = M28 if len(sys.argv)>2 and sys.argv[2]=='28' else M34
tab=collections.defaultdict(collections.Counter)
init=collections.defaultdict(collections.Counter)
for t in range(4000):
    rs=[2]+[random.choice([0,0,1,2,2,3,4,5,6,7,8,10]) for _ in range(random.randint(1,9))]
    while rs[-1]==0: rs.pop()
    w=word(rs)
    toks,arr,out=lp(w,M)
    if toks is None or not arr: continue
    # pair consecutive arrivals
    for (k1,s1,r1),(k2,s2,r2) in zip(arr,arr[1:]):
        if k1=='turn': continue
        j=toks[k1]
        a=R(r1,3); b=R(r2,4)
        # describe R' relative to R: find how many new runs were prepended
        ra=runs(r1.rstrip('0')) if r1.rstrip('0') else []
        rb=runs(r2.rstrip('0')) if r2.rstrip('0') else []
        # compare tails
        key=(s1,min(j,7),tuple(ra[:1]) if ra and ra[0]<=3 else ('big',) if ra else ('E',))
        # transformation: express rb as [new runs] + [rb_k = ra_0 + d] + ra[1:]
        desc=None
        for p in range(0,4):
            if len(rb)>=p+1 and len(ra)>=1 and rb[p+1:]==ra[1:]:
                desc=('pre',tuple(rb[:p]),'x%+d'%(rb[p]-ra[0])); break
        if desc is None:
            if rb[-len(ra):]==ra if ra else True:
                desc=('pre*',tuple(rb[:len(rb)-len(ra)]))
            else: desc=('other',tuple(ra[:4]),tuple(rb[:5]))
        tab[key][(s2,desc)]+=1
for key in sorted(tab,key=str):
    print(key, dict(tab[key]))
