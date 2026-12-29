"""Content measures on the real call edges of a side: every assignment of strata to the
left-entered states (lower = called freely) and every subset of states whose near-end run of
1s (or 0s) is stripped before the value is read. Reports the best few."""
import sys, os, itertools, collections
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'edges.py')).read().split("cands={")[0])
words=[w for l in range(N+1) for w in itertools.product((0,1),repeat=l) if (not w or w[-1]==1) and ok(w)]
E=[]
for q in lent:
    for w in words:
        sv,res=subs(q,w)
        if res not in ("R","H"): continue
        for k,(q2,w2) in enumerate(sv): E.append((q,trim(w),k,q2,trim(w2)))
E=[e for e in E if e[1]]   # the blank word is a simulated base case
def valn(w): return sum(x<<i for i,x in enumerate(w))
def strip(w,b):
    k=0
    while k<len(w) and w[k]==b: k+=1
    return w[k:],k
res=[]
L=sorted(lent)
FIX=os.environ.get('FIX')  # e.g. 'B0C0D0:v,s1,s1' strata digits in state order, then modes
STRATS=[tuple(int(c) for c in FIX.split(':')[0][1::2])] if FIX else list(itertools.product(range(len(L)),repeat=len(L)))
MODES=[tuple(FIX.split(':')[1].split(','))] if FIX else list(itertools.product(('v','s1','s0','e'),repeat=len(L)))
for strata in STRATS:
    st=dict(zip(L,strata))
    for mode in MODES:
        md=dict(zip(L,mode))
        def mu(q,w):
            m=md[q]
            if m=='v': return (valn(w),0)
            if m=='e': return (len(w),valn(w))
            if m in ('f0','f1'):
                # the near-end run of 0s read as the alternating fill that a B/C descent writes
                u,k=strip(w,0); b=int(m[1]); fill=tuple((b+i)%2 for i in range(k))
                return (valn(fill+u),k)
            u,k=strip(w,1 if m=='s1' else 0); return (valn(u),k)
        bad=0; ex=None
        for e in E:
            a,b=st[e[0]],st[e[3]]
            if b<a: continue
            if b==a and mu(e[3],e[4])<mu(e[0],e[1]): continue
            bad+=1
            if ex is None: ex=e
        res.append((bad,strata,mode,ex))
res.sort(key=lambda r:r[0])
print('edges',len(E))
SHOW=int(os.environ.get('SHOW','0'))
for bad,strata,mode,ex in res[:6]:
    print('bad %4d strata %s mode %s'%(bad,''.join('%s%d'%(S[q],s) for q,s in zip(L,strata)),' '.join('%s:%s'%(S[q],m) for q,m in zip(L,mode))),
          ('e.g. %s:%s -> %s:%s'%(S[ex[0]],''.join(map(str,ex[1]))[::-1],S[ex[3]],''.join(map(str,ex[4]))[::-1])) if ex else '')
