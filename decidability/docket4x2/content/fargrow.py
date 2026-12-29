import sys, os, itertools, collections
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','ind'))
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from vis import mach, visit, S
spec, side, N, K = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
M=mach(spec,side)
for q in M[2]:
    stat=collections.defaultdict(lambda:[0,0,-9])
    for l in range(K+1,N+1):
        for w in itertools.product((0,1),repeat=l):
            if w[-1]!=1: continue
            s=''.join(map(str,w))
            if '00' in s: continue
            r,w2=visit(M,q,w)
            msb=s[::-1][:K]; st=stat[msb]; st[0]+=1
            if isinstance(r,int):
                g=len(w2)-len(w)
                if g>0: st[1]+=1
                st[2]=max(st[2],g)
    print(S[q], '  '.join('%s:%d/%d(max %d)'%(k,v[1],v[0],v[2]) for k,v in sorted(stat.items())))
