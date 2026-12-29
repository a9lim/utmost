import sys, collections
# Hankel rank of T over GF(p) for each (q,s), restricted to L,R of length <= k
P=1000000007
def rank(rows):
    rows=[r[:] for r in rows]; rk=0; ncol=len(rows[0]) if rows else 0
    for c in range(ncol):
        piv=None
        for i in range(rk,len(rows)):
            if rows[i][c]%P: piv=i;break
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]
        inv=pow(rows[rk][c],P-2,P)
        rows[rk]=[x*inv%P for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%P:
                f=rows[i][c]; rows[i]=[(a-f*b)%P for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
data=collections.defaultdict(dict)
for l in open(sys.argv[1]):
    q,s,lw,ll,rw,rl,T=map(int,l.split())
    data[(q,s)][((lw,ll),(rw,rl))]=T
ks=[int(x) for x in sys.argv[2].split(',')]
for (q,s),d in sorted(data.items()):
    out=[]
    for k in ks:
        Ls=sorted({a for a,b in d if a[1]<=k}); Rs=sorted({b for a,b in d if b[1]<=k})
        M=[[d[(a,b)] for b in Rs] for a in Ls]
        if any(x<0 for r in M for x in r): out.append('?'); continue
        # include constant column to capture affine
        out.append(str(rank(M)))
    print('ABCDEFGH'[q], s, ' '.join(out))
