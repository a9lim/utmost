import sys, random
sys.argv += []
def macro(x, b, show):
    x = dict(x); n = 0
    while True:
        r = b
        while x.get(r, 0) == 1: r -= 1
        x[r] = 1
        k = 1
        while x.get(r + 2 * k, 0) == 1: k += 1
        p = r + 2 * k
        for j in range(r - 1, p, 2): x[j] = 1 - x.get(j, 0)
        x[p] = 1
        n += 1
        show(x, r, p, n)
        if x[p - 1] == 1: return n
        b = p - 2
LO, HI = -30, 40
def show(x, r, p, n):
    s = ''.join(('#' if x.get(i,0) else '.') if i not in (r, p) else ('<' if i == r else '>') for i in range(LO, HI))
    print('%4d %s  k=%d' % (n, s, (p - r)//2))
w = sys.argv[1]; b = int(sys.argv[2])
x = {i: int(c) for i, c in enumerate(w)}
macro(x, b, show)
