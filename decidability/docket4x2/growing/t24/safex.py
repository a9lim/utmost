from walk7 import *
import itertools,sys
from collections import Counter
U='00010';k=3
def visits(R):
    S=fromword(U*k+R)
    e,S2,x2,mn,tr=stretch(S,0)
    return e=='V'
XL=int(sys.argv[1])
Xs=['']+[''.join(p) for n in range(1,XL+1) for p in itertools.product('01',repeat=n)]
Xs=[x for x in Xs if x=='' or x[-1]=='1']
def test(P):
    bad=[X for X in Xs if visits('0000010'+P+X)]
    return bad
# family: first gap g0, then gaps list, then f
res={}
for g0 in [3,5]:
  for gaps in itertools.chain([()],((a,) for a in range(3,13)),((a,b) for a in range(3,10) for b in range(3,10))):
    for f in [1,2,3]:
        P='0'*g0+'1'+''.join('0'*g+'1' for g in gaps)+'0'*f
        b=test(P)
        if b: print('UNSAFE',g0,gaps,f,len(b),b[:3])
print('done')
