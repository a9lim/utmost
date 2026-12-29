"""M5: chains whose partial sum of g - 1 reaches +2 or more, printed in run-length form
(runs of 1s split at the single 0s; first run may be 0). usage: m5bad.py N"""
import sys
import m5chain
from m5chain import D, chains
def runs(w):
    s = ''.join(map(str, w)); return '(' + ';'.join(str(len(r)) for r in s.split('0')) + ')' if s else '()'
def no00(n):
    def rec(p):
        if len(p) == n: yield tuple(p); return
        for x in (0, 1):
            if x == 0 and p and p[-1] == 0: continue
            if len(p) == n - 1 and x == 0: continue
            yield from rec(p + [x])
    yield from rec([])
N = int(sys.argv[1]) if __name__ == "__main__" else 0
if __name__ == '__main__':
  for n in range(N + 1):
    for w in no00(n): D(w)
shown = 0 if __name__ == '__main__' else 99
for x0, gs, r in chains:
    cs = gs[:-1] if r == 'B' else gs
    s = 0; worst = 0
    for g in cs: s += g - 1; worst = max(worst, s)
    if worst >= 2 and shown < 12:
        shown += 1
        x = x0; line = []
        for j in range(len(gs)):
            rr, u = D(x)
            line.append('%s g=%d %s' % (runs(x), len(u) - len(x), rr))
            if rr == 'B': break
            x = u[1:]
        print(' | '.join(line))
