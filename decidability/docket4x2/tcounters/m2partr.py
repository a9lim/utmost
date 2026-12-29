import sys
from m2mac import visit
def runs_from(t,s):
    # zero runs and one runs from position s to the last 1
    L=max([i for i,c in enumerate(t) if c],default=-1)
    out=[]; i=s
    while i<=L:
        z=0
        while i<=L and t[i]==0: z+=1; i+=1
        o=0
        while i<=L and t[i]==1: o+=1; i+=1
        out.append((z,o))
    return out
x=tuple(1 if c=='1' else 0 for c in sys.argv[1])
r,t,log=visit('B',(0,0)+x,True)
for (s0,ti,gr,d,tape) in log:
    tt=[1 if c=='1' else 0 for c in tape]
    if d<0: print('end'); break
    rr=runs_from(tt,d)
    print('%3d %3d %s %s'%(d,ti,'G' if gr else ' ',' '.join(('%d'%z if o==1 else '%d^%d'%(z,o)) for z,o in rr)))
print(r)
