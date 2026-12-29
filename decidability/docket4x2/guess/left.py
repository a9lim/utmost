"""Leftover transitions of a partial (sweep) rank, with shortest example words per class."""
import sys
from collections import deque
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a9e9708b2dbf0278c/decidability/docket4x2')
from lplevels import *
c = Cert(open(sys.argv[1]).read().splitlines()[-1])
sweep = '--sweep' in sys.argv
_, _, T = parse_spec(c.spec)
def words(k, d):
    out = [None] * k; out[0] = []
    q = deque([0])
    while q:
        a = q.popleft()
        for x in range(c.n):
            b = d[a * c.n + x]
            if out[b] is None:
                out[b] = out[a] + [x]; q.append(b)
    return out
lw = words(c.kl, c.dl); rw = words(c.kr, c.dr)
def ex(cl):
    a, q, s, b = c.decode(cl)
    return '%s:%s[%d]%s' % (chr(65+q), ''.join(map(str, lw[a])), s, ''.join(map(str, reversed(rw[b]))))
def sweep_ok(t):
    a, q, s, b = c.decode(t[1]); a2, q2, x, b2 = c.decode(t[2])
    act = T[(q2, x)]
    same = True if act is None else (act[1] == bool(t[0]))
    frontier = s == 0 and (b == 0 if t[0] else a == 0)
    return same and not frontier
left = []
for t in c.transitions():
    if any(fall(L, t) == 'S' for L in c.levels): continue
    if sweep and sweep_ok(t): continue
    left.append(t)
print(len(left), 'left', 'of', len(c.transitions()), 'levels', len(c.levels))
for t in left[:int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2].isdigit() else 60]:
    a, q, s, b = c.decode(t[1]); a2, q2, x, b2 = c.decode(t[2])
    print('%s (%d,%s,%d,%d) %-28s -> (%d,%s,%d,%d) %s' % ('R' if t[0] else 'L', a, chr(65+q), s, b, ex(t[1]), a2, chr(65+q2), x, b2, ex(t[2])))
