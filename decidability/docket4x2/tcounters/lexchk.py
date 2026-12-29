# verify the lex lemma: between consecutive bounces, the leftmost net change is 0 -> 1
import sys, itertools, collections, random
sys.argv_save=sys.argv; sys.argv=['x','1','1']
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import lpq
sys.argv=sys.argv_save
def lc(a,b):
    n=max(len(a),len(b)); a=a+[0]*(n-len(a)); b=b+[0]*(n-len(b))
    for i in range(n):
        if a[i]!=b[i]: return i,(a[i],b[i])
    return None,None
N=int(sys.argv[1]); cnt=collections.Counter()
for n in range(1,N+1):
    for w in itertools.product((0,1),repeat=n):
        if w[-1]==0: continue
        for q in 'BC':
            sn,r=lpq.rounds(q,w)
            inner=sn[1:-1] if r in 'ABCD' else sn[1:]   # bounce snapshots only
            for a,b in zip(inner,inner[1:]):
                i,c=lc(a,b); cnt[c]+=1
                if c!=(0,1) and cnt[c]<4: print(q,''.join(map(str,w)),c)
print(cnt)
