from walk7 import *
import random,sys
from collections import Counter
random.seed(int(sys.argv[1])); T=int(sys.argv[2])
U='00010';k=3
c=Counter(); ex={}
for _ in range(T):
    g0=random.choice([3,5])
    n=random.randint(0,6)
    gaps=[random.randint(3,14) for _ in range(n)]
    f=random.choice([1,2,3])
    P='0'*g0+'1'+''.join('0'*g+'1' for g in gaps)+'0'*f
    X=''.join(random.choice('01') for _ in range(random.randint(0,30)))+'1'
    R='0000010'+P+X
    S=fromword(U*k+R)
    e,S2,x2,mn,tr=stretch(S,0)
    key=(e,g0,tuple(g%4 for g in gaps),f)
    c[e]+=1
    if e=='V':
        ex.setdefault((g0,tuple(gaps),f),X)
print(c)
for kk,v in list(ex.items())[:40]: print(kk,v)
