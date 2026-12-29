import sys, os, itertools
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','ind'))
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from vis import mach, visit, S
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
M=mach(spec,side)
def ok(w): return '00' not in ''.join(map(str,w))
W=[w for l in range(N+1) for w in itertools.product((0,1),repeat=l) if (not w or w[-1]==1) and ok(w)]
for q in M[2]:
    out={w:(lambda r: r[0] if not isinstance(r[0],int) else S[r[0]])(visit(M,q,w)) for w in W}
    Ws=set(W); res=[]
    for k in range(1,N//2+2):
        rows=set()
        for x in itertools.product((0,1),repeat=k):
            row=tuple(out.get(x+y,'-') for l in range(0,N-k+1) for y in itertools.product((0,1),repeat=l) if (not y or y[-1]==1))
            if any(r!='-' for r in row): rows.add(row)
        res.append(len(rows))
    print(S[q],'outcome classes by near prefix length',res)
