import itertools, sys, re
from epoch import epoch, rl
def runs(s): return tuple(len(m) for m in re.findall(r'1+',s)), tuple(len(m) for m in re.findall(r'0+',s))
n=int(sys.argv[1]); K=int(sys.argv[2])
for ks in itertools.product(range(2,K+1),repeat=n):
    D='0'.join('1'*k for k in ks)
    r=epoch(D)
    if r[0]=='ext':
        a,z=runs(r[2])
        dense = all(x==1 for x in z) and all(x>=2 for x in a)
        print(ks,'->',a if dense else rl(r[2]), 'len',len(D)+2,'->',len(r[2])+2, 'rounds',r[1])
