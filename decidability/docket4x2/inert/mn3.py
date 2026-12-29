# M4 prefix/suffix classes with E and G merged into one terminal outcome T
import sys, itertools
import a4
from a4 import A
def words(n): return [''.join(p) for p in itertools.product('01', repeat=n)]
mode = sys.argv[1]; L = int(sys.argv[2]); N = int(sys.argv[3])
def o(w):
    r = A(w.rstrip('0'))
    return 'T' if isinstance(r, str) else r[0]
def main():
    C = [c for l in range(0, L+1) for c in words(l)]
    out = []
    for n in range(0, N+1):
        sig = {}
        for w in words(n):
            s = tuple(o(w + y) for y in C) if mode == 'pre' else tuple(o(x + w) for x in C)
            sig.setdefault(s, []).append(w)
        out.append(len(sig))
    print(mode, out)
a4.run(main)
