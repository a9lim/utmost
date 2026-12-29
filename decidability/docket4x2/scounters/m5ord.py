"""M5: test candidate well-founded orders on D's call edges (parent arg -> child arg), over every
no-00 word to N cells. Each order is a key function; an edge fails if key(child) >= key(parent).
usage: m5ord.py N"""
import sys, itertools, collections
sys.setrecursionlimit(100000)
from m5v import strip, hd, F
from m5bad import no00
E = set(); memo = {}
def D(w):
    w = strip(w)
    if w in memo: return memo[w]
    a, w1 = hd(w)
    def call(x):
        x = strip(x); E.add((w, x)); return D(x)
    if a == 0:
        b, w2 = hd(w1)
        if not w1 or b == 0: res = ('H', None)
        else:
            c, w3 = hd(w2)
            if c == 0: res = ('C', strip((1, 1, 1) + w3))
            else:
                r, u = call(w3); res = (r, None) if r == 'H' else (F[r], strip((1, 1, 1) + u))
    else:
        b, w2 = hd(w1)
        if b == 0: res = ('B', strip((0, 1) + w2))
        else:
            r, u = call(w2)
            if r == 'H': res = ('H', None)
            elif r == 'B': res = ('B', strip((0, 1) + u))
            else:
                r2, u2 = call((1,) + u); res = (r2, None) if r2 == 'H' else (F[r2], strip((1,) + u2))
    memo[w] = res; return res
N = int(sys.argv[1])
for n in range(N + 1):
    for w in no00(n): D(w)
def runs(w):
    s = ''.join(map(str, w)); return [len(r) for r in s.split('0')] if s else []
def kappa(w): return sum(1 for r in runs(w) if r >= 2)
def zeros(w): return sum(1 for x in w if x == 0)
def val(w): return sum(b << i for i, b in enumerate(w))
orders = {
    'len': lambda w: len(w),
    '(kappa,len)': lambda w: (kappa(w), len(w)),
    '(zeros,len)': lambda w: (zeros(w), len(w)),
    '(len-zeros,len)': lambda w: (len(w) - zeros(w), len(w)),
    '(#runs,len)': lambda w: (len(runs(w)), len(w)),
    'len-kappa': lambda w: len(w) - kappa(w),
    'len-2kappa': lambda w: len(w) - 2 * kappa(w),
    '(len, -val)': lambda w: (len(w), -val(w)),
    'ones': lambda w: sum(w),
    '(ones,len)': lambda w: (sum(w), len(w)),
    'sum run//2': lambda w: sum(r // 2 for r in runs(w)),
    '(sum run//2, len)': lambda w: (sum(r // 2 for r in runs(w)), len(w)),
}
print(len(E), 'edges')
for name, k in orders.items():
    bad = [(p, c) for p, c in E if not k(c) < k(p)]
    print('%-20s fails %d' % (name, len(bad)), ('e.g. ' + ''.join(map(str, bad[0][0])) + ' -> ' + ''.join(map(str, bad[0][1]))) if bad else '')
