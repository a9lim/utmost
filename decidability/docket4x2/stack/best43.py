import itertools,sys
from h43 import chain
for n in range(1,int(sys.argv[1])+1):
    m=(0,None)
    for t in itertools.product('01',repeat=n):
        c=chain(''.join(t))
        if len(c)>m[0]: m=(len(c),c)
    print(n,m[0]-1,' -> '.join(m[1][:6]),flush=True)
