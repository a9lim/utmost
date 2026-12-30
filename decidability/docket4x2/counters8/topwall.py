"""E-configurations over a floor: junk J in [0, L) with {0, 1} in J (the floor wall), top at
gap g above max J, A just walked down to max J.  Tally of further crossing words."""
import sys
import gcross
L = int(sys.argv[1]); gmin = int(sys.argv[2]); gmax = int(sys.argv[3])
cnt = {}; ex = {}
for mask in range(1 << (L - 2)):
    J = {0, 1} | {i + 2 for i in range(L - 2) if mask >> i & 1}
    j = max(J)
    for g in range(gmin, gmax + 1):
        res, ev, n = gcross.run(J | {j + g}, j)
        cnt[ev] = cnt.get(ev, 0) + 1
        if ev not in ex: ex[ev] = (sorted(J), g)
for k, v in sorted(cnt.items(), key=lambda kv: (-len(kv[0]), -kv[1])): print(v, repr(k), ex[k])
