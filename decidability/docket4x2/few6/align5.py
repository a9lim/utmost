import sys
from sim5 import *
def align(r):
    tape={i+1:int(c) for i,c in enumerate(r)}
    pos=0; rows=[]
    hi=len(r)
    while True:
        rows.append((pos,dict(tape)))
        o,tape,pos2,t=run_visit(dict(tape),pos)
        if o!='visit':
            rows.append((o,tape)); break
        pos=pos2
    lo=pos-1
    for p,tp in rows:
        if isinstance(p,int):
            print(f"{p:4d} "+''.join(' ' if k<p else ('B' if k==p else '.1'[tp.get(k,0)]) for k in range(lo,hi+1)))
        else: print('  ',p)
for r in sys.argv[1:]: align(r); print()
