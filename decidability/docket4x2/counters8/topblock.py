"""Adversarial family for 'nothing after a proper crossing': junk J (all subsets of [0, L)),
top block B placed at gap g above max(J), A having just walked down to max(J).
Counts real C-crossings outside A (gcross.run).  Usage: topblock.py L gmin gmax block"""
import sys
import gcross
L = int(sys.argv[1]); gmin = int(sys.argv[2]); gmax = int(sys.argv[3])
block = [int(x) for x in sys.argv[4].split(',')]   # offsets, first 0
cnt = {}; ex = {}
for mask in range(1, 1 << L, 2):
    J = [i for i in range(L) if mask >> i & 1]
    j = max(J)
    for g in range(gmin, gmax + 1):
        S = set(J) | {j + g + b for b in block}
        res, ev, n = gcross.run(S, j)
        k = (res, ev)
        cnt[k] = cnt.get(k, 0) + 1
        if k not in ex: ex[k] = (J, g)
for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]): print(v, k, ex[k])
