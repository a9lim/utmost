import sys, itertools
from passf import passf, TS
from tok import parse
X=sys.argv[1] if len(sys.argv)>1 else '000'
for k in range(0,5):
    for seq in itertools.product('abc',repeat=k):
        for term,ts in (('T110','110'),('T0010','0010')):
            Q='0011'+''.join(TS[t] for t in seq)+ts+X
            P=passf(Q)
            toks,term2,i=parse(P)
            print('c'+''.join(seq),term,' -> ',''.join(toks),term2, '  X-left:',repr(P[i+len(term2)-1:][:8]))
