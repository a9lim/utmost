import sys, os, itertools, collections
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','ind'))
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from vis import mach, visit, S
spec, side, N, q, K = sys.argv[1], sys.argv[2], int(sys.argv[3]), S.index(sys.argv[4]), int(sys.argv[5])
M=mach(spec,side)
stat=collections.defaultdict(lambda:[0,0])
for l in range(K+1,N+1):
    for w in itertools.product((0,1),repeat=l):
        if w[-1]!=1: continue
        s=''.join(map(str,w))
        if '00' in s: continue
        r,_=visit(M,q,w)
        msb=s[::-1][:K]
        stat[msb][0]+=1; stat[msb][1]+= (r=='H')
for k,(n,h) in sorted(stat.items()):
    print('%s  %5d  halt %5d  %s'%(k,n,h,'ALL' if n==h else ''))
