# structured cost: cell S_m weighs alpha[ctx]*m + beta[ctx, m%2]; other cells w[type, ctx]; ctx = abstract cells below (depth d)
import sys, random, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import lp43
def absc(c, mode):
    if isinstance(c,tuple):
        return 'S' if mode==0 else 'S%d'%(c[1]%2) if mode==1 else 'S%d'%min(c[1],mode)
    return c
def run(d, mode, nwords, L, extra=(), seed=1):
    random.seed(seed)
    lp43.EDGES.clear(); lp43.T.cache_clear()
    W2=''.join(map(str,[0,0,1,1,1,0,1,0,1,1,0,1,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,0,0,1,1,0,0,0,1,1,1,0,1,0,0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,1,0,1,1,0,0,1,0,0,1,1,1,1,0,0,1,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1]))
    words=[W2]+list(extra)
    for n in range(1,13): words += [''.join(t) for t in itertools.product('01',repeat=n)]
    for _ in range(nwords):
        # mix of uniform and long-run words
        if random.random()<0.5: words.append(''.join(random.choice('01') for _ in range(L)))
        else:
            w=''
            while len(w)<L: w+='0'*random.randint(0,12)+'1'
            words.append(w)
    for w in words: lp43.feed(w)
    var={}
    def V(k): return var.setdefault(k,len(var))
    def fv(s):
        v={}
        for i,c in enumerate(s):
            ctx=tuple(absc(x,mode) for x in s[i+1:i+1+d])
            if isinstance(c,tuple):
                m=c[1]
                j=V(('a',ctx)); v[j]=v.get(j,0)+m
                j=V(('b',ctx,m%2)); v[j]=v.get(j,0)+1
            else:
                j=V(('w',c,ctx)); v[j]=v.get(j,0)+1
        return v
    rows=[]
    for (p,c) in lp43.EDGES:
        rows.append((fv(p[1]),p[0],fv(c[1]),c[0]))
    pi0=V(('pi','0')); pi1=V(('pi','1'))
    nv=len(var)
    A=lil_matrix((len(rows),nv)); b=-np.ones(len(rows))
    for r,(vp,lp,vc,lc) in enumerate(rows):
        for j,x in vc.items(): A[r,j]+=x
        for j,x in vp.items(): A[r,j]-=x
        A[r,V(('pi',lc))]+=1; A[r,V(('pi',lp))]-=1
    bounds=[(None,None) if k[0]=='pi' else (0,None) for k in sorted(var,key=var.get)]
    res=linprog(np.ones(nv),A_ub=A.tocsr(),b_ub=b,bounds=bounds,method='highs')
    print(f'depth={d} mode={mode} edges={len(rows)} vars={nv} status={res.status}',flush=True)
    return res,var
if __name__=='__main__':
    d=int(sys.argv[1]); mode=int(sys.argv[2])
    res,var=run(d,mode,int(sys.argv[3]),int(sys.argv[4]))
    if res.status==0:
        for k,j in sorted(var.items(),key=lambda t:-abs(res.x[t[1]]))[:40]:
            if abs(res.x[j])>1e-9: print('%9.3f'%res.x[j],k)
