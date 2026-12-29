import sys, os, itertools
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','ind'))
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from vis import mach, visit, S
spec, side, N, q = sys.argv[1], sys.argv[2], int(sys.argv[3]), S.index(sys.argv[4])
M = mach(spec, side)
def ok(w): s=''.join(map(str,w)).rstrip('0'); return '00' not in s
for l in range(N+1):
    for w in itertools.product((0,1),repeat=l):
        if w and w[-1]==0: continue
        if not ok(w): continue
        r,w2=visit(M,q,w)
        a=''.join(map(str,w))[::-1] or '-'; 
        if isinstance(r,int):
            b=''.join(map(str,w2))[::-1]
            print('%14s -> %s %16s  len %+d'%(a,S[r],b,len(w2)-len(w)))
        else: print('%14s -> %s'%(a,r))
