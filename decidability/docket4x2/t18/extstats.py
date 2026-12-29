import itertools, collections, re, sys
from extev import events
def runs(s): return [len(m) if m[0]=='1' else -len(m) for m in re.findall(r'1+|0+',s)]
def stats(pp,cc):
    o=[i for i in cc if cc[i]]; m=min(o); r=max(o)
    s=''.join(str(cc.get(i,0)) for i in range(m,r+1)); rr=runs(s)
    z=[-x for x in rr if x<0]; a=[x for x in rr if x>0]
    d={}
    d['len']=len(s); d['ones']=s.count('1'); d['zeros']=s.count('0'); d['r']=r; d['m']=m
    d['runs1']=len(a); d['z2+']=sum(1 for x in z if x>=2); d['z3+']=sum(1 for x in z if x>=3)
    d['zexcess']=sum(x-1 for x in z); d['a1']=sum(1 for x in a if x==1); d['a2']=sum(1 for x in a if x==2)
    d['maxz']=max(z) if z else 0; d['maxa']=max(a)
    d['ones_minus_len']=d['ones']-d['len']
    d['zexc+a1']=d['zexcess']+d['a1']
    d['zexc+a1+a2']=d['zexcess']+d['a1']+d['a2']
    d['2zexc+a1']=2*d['zexcess']+d['a1']
    d['sparse']=s.count('00')+s.count('010')
    return d
mono=collections.defaultdict(collections.Counter)
Lmax=int(sys.argv[1])
for L in range(1,Lmax+1):
  for bits in itertools.product([0,1],repeat=L):
    if bits[0]==0 or bits[-1]==0: continue
    c={i:b for i,b in enumerate(bits)}
    for mode in 'AC':
      for p in range(-1,L+1):
        res,ev=events(c,mode,p)
        Ls=[stats(pp,cc) for k,pp,cc in ev if k=='L']
        for a,b in zip(Ls,Ls[1:]):
            for k in a:
                mono[k]['up' if b[k]>a[k] else 'dn' if b[k]<a[k] else 'eq']+=1
for k,v in mono.items(): print(k,dict(v))
