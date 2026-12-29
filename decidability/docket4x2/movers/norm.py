import sys
from sim import parse
def norm(m):
    tm=parse(m); out={}
    for q in range(4):
        for e in range(2):
            for u in range(2):
                c=u^e; tr=tm[q,c]
                if tr is None: out[q,e,u]='HALT'; continue
                w,d,q2=tr
                out[q,e,u]='%d%s%s%d'%(w^e,'R' if d==1 else 'L','ABCD'[q2],1-e)
    return out
for m in sys.argv[1:]:
    o=norm(m); print(m)
    for q in range(4):
        print('  ', ' '.join('%s%d:%s/%s'%('ABCD'[q],e,o[q,e,0],o[q,e,1]) for e in range(2)))
