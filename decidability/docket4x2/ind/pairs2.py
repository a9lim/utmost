import sys, collections
from vis3 import *
spec, side, N, qs, top = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]
M = mach(spec, side); q = S.index(qs)
c = collections.Counter(); ex = collections.defaultdict(list)
for n in range(len(top) + 1, N + 1):
    for u in wordsR(n, ((0,1),(1,1)), {0,1}):
        if ''.join(map(str, u[:len(top)])) != top: continue
        r, w, sv = visit3(M, q, u)
        if len(sv) < 2: continue
        gs = []
        prev = n - 1
        for s in sv:
            if s[3] is None: gs.append('H'); break
            gs.append(s[3] - len(s[1])); 
        key = tuple((S[s[0]], g) for s, g in zip(sv, gs))
        c[key] += 1
        if len(ex[key]) < 3: ex[key].append((''.join(map(str, u)), [''.join(map(str, s[1])) for s in sv]))
for k in sorted(c, key=str): print(k, c[k], ex[k][:2])
