import itertools, sys
from h21 import R, chain
best={}
for n in range(1, int(sys.argv[1])+1):
    m=(0,None)
    for t in itertools.product('XY', repeat=n):
        s=''.join(t)
        c,e=chain(s)
        if len(c)>m[0]: m=(len(c),c,e)
    print(n, m[0]-1, m[2], ' -> '.join(m[1]), flush=True)
    R.cache_clear()
