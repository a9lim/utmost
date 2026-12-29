import sys, itertools
def confined2(D, ctx, cpos, lim=200000):
    base = 2
    c = list(ctx) + list(D) + [0] * 64
    r = base + len(D) - 1
    while r >= base and c[r] == 0: r -= 1
    mode, p = 'C', base + cpos; ng = 0
    for t in range(lim):
        if mode == 'C':
            if c[p] == 0:
                if not any(c[p+2:]): return ('esc', None)
                c[p+1] ^= 1; p += 2
            elif c[p+1] == 1:
                c[p] = c[p+1] = 0; p -= 1
                if p < 0: return ('exitC', tuple(c[base:]))
            else:
                c[p+1] = 1; mode = 'A'; p -= 1
        else:
            if p < 0: return ('exit', tuple(c[base:]))
            if c[p] == 0: c[p] = 1; p -= 1; continue
            if p - 1 < 0: c[p] = 0; return ('exit', tuple(c[base:]))
            if c[p-1] == 1: return ('halt', None)
            if p - 2 < 0: return ('exit', tuple(c[base:]))
            if c[p-2] == 1: c[p-1] = 1; c[p] = 0; p -= 3
            else: c[p-1] = 1; c[p] = 0; mode = 'C'
    return ('lim', None)
def norm(D):
    D = list(D)
    while D and D[-1] == 0: D.pop()
    return tuple(D)
K = int(sys.argv[1]); depth = int(sys.argv[2]); cap = int(sys.argv[3]) if len(sys.argv) > 3 else 12
start = [tuple(int(ch) for ch in l.split()[0]) for l in open(f'tK{K}.txt')]
Q = set(map(norm, start)); frontier = list(Q)
par = {}
for d in range(depth):
    nf = []
    for D in frontier:
        for ctx in itertools.product((0, 1), repeat=2):
            for cpos in ((-1, 0) if ctx[0] == 0 else (-1,)):
                o = confined2(D, ctx, cpos)
                if o[0] in ('exit', 'exitC'):
                    D2 = norm(o[1])
                    if len(D2) - 1 - K > cap: continue
                    if D2 not in Q:
                        Q.add(D2); nf.append(D2); par[D2] = (D, ctx, cpos)
    frontier = nf
    mx = max(len(x) - 1 - K for x in Q)
    print(d, len(Q), 'new', len(nf), 'max rightmost', mx, flush=True)
    if not nf: break
# show a chain to the max
best = max(Q, key=len)
ch = []
x = best
while x in par: ch.append(x); x = par[x][0]
ch.append(x)
for y in reversed(ch): print(''.join(map(str, y[:K])) + '|' + ''.join(map(str, y[K:])), par.get(y, ('', '', ''))[1:])
