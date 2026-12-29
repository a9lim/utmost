"""Look for long or cyclic derivations of a plain SRS under every strategy:
from every word up to length N, the longest derivation (DFS with memo), or a
cycle. A cycle means no interpretation exists."""
import sys, itertools
sys.setrecursionlimit(1000000)
import srs
rules = srs.parse(sys.argv[1])
N = int(sys.argv[2])
alpha = sorted({s for l, r in rules for s in l + r})
memo = {}
onstack = set()
LIM = 60
def succ(w):
    out = []
    for i in range(len(w)):
        for l, r in rules:
            if w[i:i+len(l)] == l:
                out.append(w[:i] + r + w[i+len(l):])
    return out
def longest(w, depth=0):
    if w in memo: return memo[w]
    if w in onstack: raise RuntimeError(('cycle', w))
    if len(w) > LIM: return 0
    onstack.add(w)
    best = 0
    for v in succ(w):
        best = max(best, 1 + longest(v, depth+1))
    onstack.discard(w)
    memo[w] = best
    return best
worst = (0, None)
for n in range(1, N+1):
    for w in itertools.product(alpha, repeat=n):
        try:
            L = longest(tuple(w))
        except RuntimeError as e:
            print('CYCLE through', ' '.join(e.args[0][1])); sys.exit()
        if L > worst[0]: worst = (L, w)
print('alphabet', alpha, 'longest derivation from words to', N, ':', worst[0], ' '.join(worst[1]))
