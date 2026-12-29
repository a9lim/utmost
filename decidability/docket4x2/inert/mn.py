# Myhill-Nerode style classes of suffixes w by the state of A(x w) over prefixes x up to L
import sys, itertools
import a4
from a4 import A
def words(n): return (''.join(p) for p in itertools.product('01', repeat=n))
L = int(sys.argv[1]); N = int(sys.argv[2])
def main():
    X = [''] + [x for l in range(1, L+1) for x in words(l)]
    def st(r): return r if isinstance(r, str) else r[0]
    for n in range(0, N+1):
        sig = {}
        for w in words(n):
            if n and w[-1] == '0': continue
            s = tuple(st(A(x + w)) for x in X)
            sig.setdefault(s, []).append(w)
        print(n, len(sig), flush=True)
a4.run(main)
