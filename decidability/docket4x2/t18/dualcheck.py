import random
from mtrace import mstep
def run(c,mode,p,maxn=10**5):
    c=dict(c); res={}
    o=[i for i in c if c[i]]; R0=max(o+[p])+60; L0=min(o+[p])-60
    prev={}
    viol={}
    for n in range(maxn):
        o=[i for i in c if c[i]]
        lo=min(o+[p]); hi=max(o+[p])
        if mode=='C' and all(c.get(i,0)==0 for i in range(p,hi+1)): break
        if mode=='A' and all(c.get(i,0)==0 for i in range(lo,p+1)): break
        r,mode,p=mstep(c,mode,p)
        if r=='A2': break
        if r in ('C3','A4','C2'):
            x=p  # head after
            cands={
             r+'_Rrev_from_p+1': tuple(c.get(i,0) for i in range(R0,x,-1)),
             r+'_Rrev_from_p+2': tuple(c.get(i,0) for i in range(R0,x+1,-1)),
             r+'_Rrev_from_p': tuple(c.get(i,0) for i in range(R0,x-1,-1)),
             r+'_Lfwd_to_p-1': tuple(c.get(i,0) for i in range(L0,x)),
             r+'_Lfwd_to_p': tuple(c.get(i,0) for i in range(L0,x+1)),
            }
            for k,v in cands.items():
                if k in prev:
                    if v<=prev[k]: viol[k+'_notinc']=1
                    if v>=prev[k]: viol[k+'_notdec']=1
                prev[k]=v
    return viol
random.seed(3)
tot={}
for t in range(3000):
    L=random.randint(2,30); c={i:random.randint(0,1) for i in range(L)}
    mode=random.choice('AC'); p=random.randint(0,L-1)
    v=run(c,mode,p)
    for k in v: tot[k]=tot.get(k,0)+1
allk=set()
for r in ('C3','A4','C2'):
  for s in ('_Rrev_from_p+1','_Rrev_from_p+2','_Rrev_from_p','_Lfwd_to_p-1','_Lfwd_to_p'):
    for m in ('_notinc','_notdec'):
      k=r+s+m; print(k, tot.get(k,0))
