import sys
from sim import *
S=sys.argv[1]; extra=sys.argv[2] if len(sys.argv)>2 else '11'
w=S[::-1]+'00'+extra
t={i:int(c) for i,c in enumerate(w)}
r=run(t,len(S)+2,2)
print(r[0],r[1],'hi0',r[6],'hi',r[4])
prevhi=r[6]; HI=r[4]; rec=10**9
print('          ', w)
for (step,p,tt,hi) in r[2]:
    g='G' if hi>prevhi else ' '; prevhi=hi
    s=''.join(('.' if tt.get(i,0)==0 else '1') if i!=p else ('C') for i in range(0,HI+1))
    rr=runs_of(tt,p,hi)
    print(f'{step:5d} {g} {p:3d} {s}  {rr}')
