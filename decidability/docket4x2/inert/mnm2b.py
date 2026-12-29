import sys, itertools
import m2
def words(n): return [''.join(p) for p in itertools.product('01', repeat=n)]
mode = sys.argv[1]; L = int(sys.argv[2]); N = int(sys.argv[3]); forbid = sys.argv[4]
def o(w): return m2.F(w)[0]
def main():
    C = [c for l in range(0, L+1) for c in words(l)]
    for n in range(0, N+1):
        sig = {}
        for w in words(n):
            if n and w[-1] == '0': continue
            if forbid in w: continue
            s = tuple(o(w + y) for y in C) if mode == 'pre' else tuple(o(x + w) for x in C)
            sig.setdefault(s, []).append(w)
        print(n, len(sig), flush=True)
m2.run(main)
