import sys, random
from mtrace import mstep
def run(w,mode,p,maxn=10**6):
    c={i:(1 if ch=='1' else 0) for i,ch in enumerate(w)}
    maxp=p; out=[]
    for n in range(maxn):
        o=[i for i in c if c[i]]
        if mode=='C' and all(c.get(i,0)==0 for i in range(p,max(o+[p])+1)): return out,'escR'
        if mode=='A' and all(c.get(i,0)==0 for i in range(min(o+[p]),p+1)): return out,'escL'
        mn=min(o); 
        r,mode,p=mstep(c,mode,p)
        if r=='A2': return out,'halt'
        maxp=max(maxp,p)
        o2=[i for i in c if c[i]]
        if r=='A4' and min(o2)<mn:
            out.append((min(o2),maxp,''.join(str(c.get(i,0)) for i in range(-12,max(o2)+1))))
            maxp=p
    return out,'run'
w=sys.argv[1]; mode=sys.argv[2]; p=int(sys.argv[3])
out,res=run(w,mode,p)
print(res, ' '*12+w)
for m,mp,s in out: print('%3d %3d'%(m,mp),s.replace('0','.'))
