"""Token-level transitions of #34's left pass, as R = Q ++ S -> R' = P ++ S with S the longest
common tail of runs. Key (state, j, Q) with Q's runs clipped; value (state', P - generalized)."""
import sys, random, collections
from lptok import lp
from vis import word, runs, M34, M28
def rl(x):
    x=x.rstrip('0'); return runs(x) if x else []
def split(ra,rb):
    k=0
    while k<min(len(ra),len(rb)) and ra[len(ra)-1-k]==rb[len(rb)-1-k]: k+=1
    # keep at least the changed run inside Q (a changed run differs, so it is in Q already)
    return ra[:len(ra)-k], rb[:len(rb)-k]
if __name__=='__main__':
    random.seed(int(sys.argv[1]))
    M = M28 if sys.argv[2]=='28' else M34
    focus = eval(sys.argv[3]) if len(sys.argv)>3 else None
    tab=collections.defaultdict(collections.Counter)
    for t in range(6000):
        rs=[2]+[random.choice([0,0,1,2,2,3,4,5,6,7,8,10]) for _ in range(random.randint(1,9))]
        while rs[-1]==0: rs.pop()
        toks,arr,out=lp(word(rs),M)
        if toks is None or not arr: continue
        for (k1,s1,r1),(k2,s2,r2) in zip(arr,arr[1:]):
            if k1=='turn': continue
            j=toks[k1]; ra=rl(r1); rb=rl(r2)
            Q,P=split(ra,rb)
            key=(s1,j)
            if focus and key!=focus: continue
            tab[key][(tuple(Q),s2,tuple(P))]+=1
    for key in sorted(tab):
        d=tab[key]
        print(key,'n=%d distinct=%d'%(sum(d.values()),len(d)))
        if focus:
            for (Q,s2,P),v in sorted(d.items(),key=lambda kv:(len(kv[0][0]),kv[0])):
                print('    %-22s -> %s %-24s %d'%(Q,s2,P,v))
