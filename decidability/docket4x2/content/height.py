"""height of the call DAG: h(q,w) = 1 + max h over all sub-visits (recursively, memoized).
height.py SPEC SIDE N LANG"""
import sys, os, itertools, collections, functools
sys.setrecursionlimit(100000)
sys.argv=sys.argv
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'edges.py')).read().split("cands={")[0])
words=[w for l in range(N+1) for w in itertools.product((0,1),repeat=l) if (not w or w[-1]==1) and ok(w)]
@functools.lru_cache(maxsize=None)
def h(q,w):
    sv,res=subs(q,w)
    return 1+max([h(q2,w2) for q2,w2 in sv]+[0])
rows=collections.defaultdict(list)
for q in lent:
    for w in words:
        rows[(S[q],len(w))].append(h(q,w))
for k in sorted(rows):
    v=rows[k]; print(k, 'max', max(v), 'mean %.2f'%(sum(v)/len(v)))
