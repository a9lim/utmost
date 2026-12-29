# Myhill-Nerode counts for the outcome function o(w) = (state, growth) of the visit A(w),
# prefix classes (context = suffix y) and suffix classes (context = prefix x).
import sys, itertools
import a4
from a4 import A
def words(n): return [''.join(p) for p in itertools.product('01', repeat=n)]
mode = sys.argv[1]; L = int(sys.argv[2]); N = int(sys.argv[3]); what = sys.argv[4] if len(sys.argv) > 4 else 'sg'
def o(w):
    w = w.rstrip('0')
    r = A(w)
    if isinstance(r, str): return r
    g = len(r[1]) - len(w)
    if what == 'g': return g
    if what == 's': return r[0]
    return (r[0], g)
def main():
    C = [c for l in range(0, L+1) for c in words(l)]
    for n in range(0, N+1):
        sig = {}
        for w in words(n):
            if mode == 'pre': s = tuple(o(w + y) for y in C)
            else: s = tuple(o(x + w) for x in C)
            sig.setdefault(s, []).append(w)
        print(n, len(sig), flush=True)
a4.run(main)
