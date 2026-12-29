# #15 C-walk: R: (L,0,1^a 0 y R) -> (1 0^a 1 L, y, R); L: (1 z w L,1,R) -> (L,w,z 0 0 R); (0..|[],1,R) -> halt
# closed: R-move whose right side after the 1-run is all blank.
import sys
def step(L, x, R):
    if x == 0:
        a = 0
        while a < len(R) and R[a] == 1: a += 1
        rest = R[a:]
        if not any(rest[1:]) and (len(rest) <= 1 or True) and not any(rest):
            return 'closed', None
        # rest[0] is the 0 after the run
        rest = rest + [0] * (2 - len(rest)) if len(rest) < 2 else rest
        y = rest[1]
        return 'R%d' % a, ([1] + [0] * a + [1] + L, y, rest[2:])
    else:
        if len(L) < 1 or L[0] == 0: return 'halt', None
        Lp = L + [0, 0]
        z, w = Lp[1], Lp[2]
        return 'L', (Lp[3:] if len(L) > 3 else [], w, [z, 0, 0] + R)
def trim(v):
    v = v[:]
    while v and v[-1] == 0: v.pop()
    return v
def show(L, x, R):
    return ''.join(map(str, reversed(trim(L)))) + '[' + str(x) + ']' + ''.join(map(str, trim(R)))
def walk(L, x, R, n=400, verbose=True):
    out = [show(L, x, R)]
    for i in range(n):
        k, nx = step(L, x, R)
        if nx is None:
            out.append(k); return k, out
        L, x, R = nx; L = trim(L); R = trim(R)
        out.append('%s %s' % (k, show(L, x, R)))
    return 'run', out
if __name__ == '__main__':
    w = [int(c) for c in sys.argv[1]]  # left word nearest first after c1 (c2 c3 ...), start (w,1,[])
    k, out = walk(w, 1, [])
    print('\n'.join(out))
