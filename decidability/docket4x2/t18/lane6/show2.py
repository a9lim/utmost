import sys
from sim import *
w=sys.argv[1]; q=int(sys.argv[2]); pos=int(sys.argv[3])
t={i:int(c) for i,c in enumerate(w)}
r=run(t,pos,q)
print(r[0],r[1],'lo',r[3],'hi',r[4],'lo0',r[5],'hi0',r[6])
prevhi=r[6]; HI=r[4]; prev=None; rec=10**9
print('                  ', w)
for (step,p,tt,hi) in r[2]:
    g='G' if hi>prevhi else ' '; prevhi=hi
    if prev is not None:
        d=min([i for i in set(tt)|set(prev) if tt.get(i,0)!=prev.get(i,0)])
    else: d=None
    flag=''
    if d is not None:
        flag='REC' if d<rec else '   '; rec=min(rec,d)
    prev=tt
    s=''.join(('.' if tt.get(i,0)==0 else '1') if i!=p else ('C') for i in range(0,HI+1))
    print(f'{step:5d} {g} {p:3d} d={str(d):4s}{flag:3s} {s}  {runs_of(tt,p,hi)}')
