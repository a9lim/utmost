import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import lp6b
from lp6 import feats
from test_pot import transitions
recs = list(transitions(40000, 14))
T = [(feats(L, R), feats(m[1], m[2])) for L, R, m in recs]
names = sorted(set(k for a, b in T for k in list(a) + list(b)))
res = lp6b.solve(T, names)
print(len(T), res.status)
if res.status == 0:
    for k, v in zip(names, res.x):
        if abs(v) > 1e-9: print('  %-8s %8.3f' % (k, v))
