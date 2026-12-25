"""Search for a nonnegative linear representation of a round count N.
Functions of a word z are differences N(pz) - N(p'z); the cone they span must be
closed under putting a letter in front of z."""
import sys, itertools
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
MAPS={
 'M27':({('A',0):(1,'A'),('A',1):(0,'B'),('B',0):(1,'A'),('B',1):(0,None)},1),
 'M35':({('A',0):(1,'B'),('A',1):(0,'B'),('B',0):(1,'A'),('B',1):(0,None)},1),
 'M29':({('A',0):(1,'A'),('A',1):(0,'B'),('B',0):(0,'A'),('B',1):(1,None)},0),
}
def make(name):
    tr,app=MAPS[name]
    cache={}
    def N(w):
        w0=w
        if w in cache: return cache[w]
        cnt=0; w=list(w)
        while True:
            st='A'; i=len(w)-1; ok=False
            while i>=0:
                o,st2=tr[(st,w[i])]; w[i]=o
                if st2 is None: ok=True; break
                st=st2; i-=1
            if not ok: break
            w.append(app); cnt+=1
        cache[w0]=cnt
        return cnt
    return N
def words(L):
    for n in range(L+1):
        for w in itertools.product((0,1),repeat=n): yield w
if __name__=='__main__':
    name=sys.argv[1]; K=int(sys.argv[2]); L=int(sys.argv[3])
    N=make(name)
    Z=list(words(L))
    def fvec(p): return np.array([N(p+z) for z in Z],dtype=np.int64)
    # function space basis: pick suffix columns
    pref=list(words(K+1))
    H=np.array([fvec(p) for p in pref])
    # choose independent columns greedily
    cols=[]; r=0
    for j in range(H.shape[1]):
        t=cols+[j]
        if np.linalg.matrix_rank(H[:,t].astype(float))>r:
            cols=t; r+=1
    print('rank',r,'basis suffixes',[''.join(map(str,Z[j])) for j in cols])
    def coord(p,q):  # function N(pz)-N(qz) at basis suffixes, q None -> 0
        v=np.array([N(p+Z[j]) for j in cols],dtype=np.int64)
        if q is not None: v=v-np.array([N(q+Z[j]) for j in cols],dtype=np.int64)
        return v
    def nonneg(p,q):
        a=fvec(p)
        if q is not None: a=a-fvec(q)
        return (a>=0).all() and a.any()
    P=list(words(K))
    cands=[]; seen=set()
    for p in P:
        for q in [None]+P:
            if q==p: continue
            if nonneg(p,q):
                key=tuple(coord(p,q))
                if key in seen: continue
                seen.add(key); cands.append((p,q))
    print('candidates',len(cands))
    G={c:coord(*c) for c in cands}
    def img(c,x):
        p,q=c
        return coord(p+(x,), None if q is None else q+(x,))
    def incone(S,h,integer=False):
        if not S: return None
        A=np.array([G[c] for c in S],dtype=float).T
        if integer:
            res=milp(np.ones(len(S)),constraints=LinearConstraint(A,h,h),integrality=np.ones(len(S)),bounds=Bounds(0,np.inf))
            return None if res.x is None else np.round(res.x).astype(int)
        res=linprog(np.ones(len(S)),A_eq=A,b_eq=h,bounds=[(0,None)]*len(S),method='highs')
        return res.x if res.status==0 else None
    def invariant(S,integer=False):
        S=list(S)
        while True:
            bad=[c for c in S if any(incone(S,img(c,x),integer) is None for x in (0,1))]
            if not bad: return S
            S=[c for c in S if c not in bad]
    integer='int' in sys.argv
    S=invariant(cands,integer)
    target=coord((),None)
    print('invariant set',len(S),'N in cone:',incone(S,target,integer) is not None)
    if incone(S,target,integer) is None: sys.exit()
    # prune
    order=sorted(S,key=lambda c:(-len(c[0]),-(0 if c[1] is None else len(c[1]))))
    for c in order:
        if c not in S: continue
        T=invariant([d for d in S if d!=c],integer)
        if T and incone(T,target,integer) is not None: S=T
    fmt=lambda c: 'N(%s z)'%''.join(map(str,c[0]))+('' if c[1] is None else ' - N(%s z)'%''.join(map(str,c[1])))
    print('pruned to',len(S))
    for i,c in enumerate(S): print(' ',i,fmt(c),'  at empty z:',int(N(c[0]))-(0 if c[1] is None else int(N(c[1]))))
    for x in (0,1):
        print('letter',x)
        for c in S:
            co=incone(S,img(c,x),True)
            print('  ',None if co is None else list(co), incone(S,img(c,x)).round(3).tolist() if co is None else '')
    print('N =',incone(S,target,True))
    if 'dump' in sys.argv:      # `dump FILE`: the representation as JSON
        import json
        T=[[[int(v) for v in incone(S,img(c,x),True)] for c in S] for x in (0,1)]
        x0=[int(N(c[0]))-(0 if c[1] is None else int(N(c[1]))) for c in S]
        json.dump({'T0':T[0],'T1':T[1],'x0':x0,'gens':[fmt(c) for c in S]},
                  open(sys.argv[sys.argv.index('dump')+1],'w'))
