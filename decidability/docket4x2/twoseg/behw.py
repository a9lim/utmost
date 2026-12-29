import sys, collections
from beh import *
spec, side, D, R, c = sys.argv[1], sys.argv[2], eval(sys.argv[3]), set(eval(sys.argv[4])), int(sys.argv[5])
T, m, down = setup(spec, side)
base = allI(down, c); B, k = blank(T, down, c)
start = (0, freeze(B)); seen = {start: (B, ())}; q_ = collections.deque([start]); found = 0
while q_ and found < 6:
    key = q_.popleft(); l, fb = key; b, w = seen[key]
    for x in (0, 1):
        l2 = D[l][x]
        if l == 0 and x == 0: continue
        nb = dict(base); nb.update(F(T, down, c, x, b)); k2 = (l2, freeze(nb))
        if k2 in seen: continue
        seen[k2] = (nb, (x,) + w); q_.append(k2)
        if l2 in R and any(nb[(q,)] == 'O' for q in down):
            print('overflow', ''.join(map(str, (x,) + w)), len((x,) + w), [(q, nb[(q,)]) for q in down]); found += 1
print(len(seen))
