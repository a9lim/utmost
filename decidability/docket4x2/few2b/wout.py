import sys, itertools; sys.path.insert(0,'.')
from collections import Counter, defaultdict
def subwalk(w, maxmv=5000):
    T = {i:c for i,c in enumerate(w)}
    h = 0; front = 0
    hi = max([i for i,c in enumerate(w) if c]+[0])
    for mv in range(maxmv):
        if h < 0:
            return {-1:'E1', -2:'E2'}[h], T, front
        if T.get(h,0) == 0:
            a = 0
            while T.get(h+1+a,0) == 1: a += 1
            front = max(front, h+a+1)
            if h+a+1 > hi: return 'closed', T, front
            T[h] = 1
            for i in range(a): T[h+1+i] = 0
            T[h+a+1] = 1; hi = max(hi,h+a+1)
            h += a+2; front = max(front, h)
        else:
            if h == 0: return 'E3', T, front
            if T.get(h-1,0) == 0: return 'halt', T, front
            T[h] = 0; T[h-1] = 0; h -= 3
    return 'run', T, front
if __name__ == '__main__':
    N=int(sys.argv[1])
    out=defaultdict(Counter)
    for n in range(N+1):
        for bits in itertools.product([0,1],repeat=n):
            if n and bits[-1]==0: continue
            w=[0]+list(bits)
            e,T,front=subwalk(w)
            if e in ('E1','E2','E3'):
                mod=''.join(str(T.get(i,0)) for i in range(0,front+1))
                # check rest untouched
                rest_ok = all(T.get(i,0)==(w[i] if i < len(w) else 0) for i in range(front+1, len(w)+2))
                assert rest_ok
                inp=''.join(str(w[i]) if i<len(w) else '0' for i in range(0,front+1))
                out[e][(inp,mod)]+=1
    for e in out:
        print(e, len(out[e]))
        for (i,m),c in sorted(out[e].items(), key=lambda x:(len(x[0][0]),x[0]))[:40]:
            print('   ', i, '->', m, c)
