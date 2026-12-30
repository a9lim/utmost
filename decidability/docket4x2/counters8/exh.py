"""Exhaustive gap-model starts: every S in [0, L) containing 0, every B-start s in S.
Tally of crossing-kind words; examples of the longest."""
import sys
import gcross
L = int(sys.argv[1])
cnt = {}; ex = {}
for mask in range(1 << (L - 1)):
    S = {0} | {i + 1 for i in range(L - 1) if mask >> i & 1}
    for s in sorted(S):
        res, ev, n = gcross.run(S, s)
        cnt[len(ev)] = cnt.get(len(ev), 0) + 1
        k = (res, ev)
        if k not in ex: ex[k] = (sorted(S), s)
print(cnt)
for k, v in sorted(ex.items(), key=lambda kv: -len(kv[0][1]))[:25]: print(k, v)
