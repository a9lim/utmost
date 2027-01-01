import itertools
from h21 import R
def tag(s):
    r=R(s); return None if r is None else r[0]
M=10
suffixes=[''.join(t) for m in range(0,M+1) for t in itertools.product('XY',repeat=m)]
# left-to-right residuals: prefix p -> (tag(p+v) for v)
for n in range(0,11):
    cls=set()
    for t in itertools.product('XY',repeat=n):
        p=''.join(t)
        cls.add(tuple(tag(p+v) for v in suffixes))
    print('prefix len',n,'classes',len(cls),flush=True)
