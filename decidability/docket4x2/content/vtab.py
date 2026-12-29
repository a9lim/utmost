import sys, os, itertools
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','ind'))
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from vis import mach, visit, S
spec, side, N, q = sys.argv[1], sys.argv[2], int(sys.argv[3]), S.index(sys.argv[4])
M = mach(spec, side)
for l in range(N+1):
    for w in itertools.product((0,1),repeat=l):
        if w and w[-1]==0: continue
        r,w2=visit(M,q,w)
        a=''.join(map(str,w)) or '-'
        v=sum(x<<i for i,x in enumerate(w))
        if isinstance(r,int):
            v2=sum(x<<i for i,x in enumerate(w2))
            print('%-10s %4d -> %s %-12s %4d  (%+d)'%(a,v,S[r],''.join(map(str,w2)),v2,v2-v))
        else: print('%-10s %4d -> %s'%(a,v,r))
