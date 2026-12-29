import itertools, collections, sys
from mtrace import mstep
def run(c,mode,p,maxn=10**5):
    c=dict(c); u=None; out=[]; Sb=None
    for n in range(maxn):
        o=[i for i in c if c[i]]
        if mode=='C' and all(c.get(i,0)==0 for i in range(p,max(o+[p])+1)): return out,'escR'
        if mode=='A' and all(c.get(i,0)==0 for i in range(min(o+[p]),p+1)): return out,'escL'
        mn=min(o)
        r,mode,p=mstep(c,mode,p)
        if r=='A2': return out,'halt'
        if r=='A4':
            o2=[i for i in c if c[i]]
            if min(o2)<mn and u is not None:
                Sig=tuple(Sb.get(i,0) for i in range(mn,u))
                out.append((mn,u,Sig,max(o)))
            u=p; Sb=dict(c)
    return out,'run'
st=collections.Counter(); ex={}
Lmax=int(sys.argv[1])
for L in range(1,Lmax+1):
  for bits in itertools.product([0,1],repeat=L):
    if bits[0]==0 or bits[-1]==0: continue
    c={i:b for i,b in enumerate(bits)}
    for mode in 'AC':
      for p in range(-1,L+1):
        out,res=run(c,mode,p)
        for (m1,u1,S1,r1),(m2,u2,S2,r2) in zip(out,out[1:]):
            pre = S2[:len(S1)]==S1
            st['prefix' if pre else 'notprefix']+=1
            if not pre: ex['np']=(bits,mode,p)
            st['u_up' if u2>u1 else 'u_eq' if u2==u1 else 'u_down']+=1
            if u2<u1: ex['ud']=(bits,mode,p,u1,u2)
print(st,ex)
