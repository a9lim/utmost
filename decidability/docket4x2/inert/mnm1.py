import sys, itertools
import m1
def words(n): return [''.join(p) for p in itertools.product('01', repeat=n)]
mode = sys.argv[1]; L = int(sys.argv[2]); N = int(sys.argv[3])
def o(w):
    try: r = m1.D(m1.num(w))
    except m1.Inf: return 'I'
    return 'H' if r is None else r & 1
def main():
    C = [c for l in range(0, L+1) for c in words(l)]
    for n in range(0, N+1):
        sig = {}
        for w in words(n):
            if n and w[-1] == '0': continue
            s = tuple(o(w + y) for y in C) if mode == 'pre' else tuple(o(x + w) for x in C)
            sig.setdefault(s, []).append(w)
        print(n, len(sig), flush=True)
m1.run(main)
