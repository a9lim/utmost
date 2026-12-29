# do words 00000 1 0000 1 Y settle (no further visit) for all Y up to N? and 0^5 1 Y?
from vmap import *
import sys
from itertools import product
from collections import Counter
N=int(sys.argv[1])
for pre in ['000001000010','00000100001','000001','0000010','00000']:
    c=Counter(); ex=[]
    for n in range(N+1):
        for ws in product('01',repeat=n):
            Y=''.join(ws)
            R=pre+Y
            if R and R[-1]=='0': continue
            r=nxt(R)
            c[r if not isinstance(r,tuple) else 'V']+=1
            if isinstance(r,tuple) and len(ex)<5: ex.append((R,r))
    print(pre,c,ex)
