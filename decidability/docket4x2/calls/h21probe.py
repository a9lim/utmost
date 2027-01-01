import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(100000)
X, Y, B, D = 'X', 'Y', 'B', 'D'
@lru_cache(maxsize=None)
def R(s):
    if len(s) >= 2 and s[0] == X and s[1] == Y: return (D, Y + X + s[2:])
    if len(s) >= 2 and s[0] == X and s[1] == X:
        r = R(s[2:])
        return None if r is None else (r[0], Y + r[1])
    if len(s) >= 1 and s[0] == Y:
        r = R(s[1:])
        if r is None: return None
        if r[0] == D: return (B, X * 3 + r[1])
        r2 = R(r[1])
        if r2 is None: return None
        return (D, r2[1]) if r2[0] == B else (B, Y + r2[1])
    return None
def chain(s):
    c = [s]
    while True:
        r = R(s)
        if r is None or r[0] != B: return c
        s = r[1]; c.append(s)
        if len(c) > 200: return c
if len(sys.argv) == 1:
  best = {}
  for n in range(1, 17):
      m = (0, None)
      for t in itertools.product('XY', repeat=n):
          s = ''.join(t)
          c = chain(s)
          if len(c) > m[0]: m = (len(c), c)
      best[n] = m
      print(n, m[0] - 1, ' -> '.join(m[1][:8]))

if __name__ == '__main__' and len(sys.argv) > 1:
    n = int(sys.argv[1])
    for L in range(1, n + 1):
        for t in itertools.product('XY', repeat=L):
            s = ''.join(t)
            r = R(s)
            if r: print(f'{s:>10} -> {r[0]} {r[1]}')
