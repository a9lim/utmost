"""Is a fat halting set regular?  Membership of every queue of length <= L
(at phase 0) by forward runs with cycle detection, then the number of
distinct residuals {v : uv in H, |v| <= b} over prefixes u of length a.
A regular set has a bounded count as a and b grow."""
import sys
from itertools import product
from sys_ipq import push

def fate(prog, q, maxper=3000, cap=400):
    q = tuple(q); seen = set()
    for _ in range(maxper):
        if q in seen:
            return False
        seen.add(q)
        l = list(q)
        for c in prog:
            if c == 0:
                l, _ = push(l)
            else:
                if not l:
                    return True
                l = l[1:]
        q = tuple(l)
        if len(q) > cap:
            return None
    return None

if __name__ == '__main__':
    prog = [0 if ch == 'P' else 1 for ch in sys.argv[1]]
    L = int(sys.argv[2])
    order = sys.argv[3] if len(sys.argv) > 3 else 'front'
    H = {}
    unk = 0
    for n in range(L + 1):
        for w in product((0, 1), repeat=n):
            f = fate(prog, w)
            if f is None:
                unk += 1
            H[w] = f
    print('words', len(H), 'halting', sum(1 for v in H.values() if v), 'unknown', unk)
    def key(w):
        return w if order == 'front' else w[::-1]   # read in this order
    Hs = {key(w): v for w, v in H.items()}
    for a in range(0, L // 2 + 1):
        b = L - a
        sigs = set()
        for u in product((0, 1), repeat=a):
            sig = tuple(Hs[u + v] for n in range(b + 1) for v in product((0, 1), repeat=n))
            sigs.add(sig)
        print('prefix len', a, 'suffix len <=', b, 'distinct residuals', len(sigs))
