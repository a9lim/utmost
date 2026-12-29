"""Short cycles among the live transitions after LP levels, with example words for the classes."""
import sys
from collections import deque
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a9e9708b2dbf0278c/decidability/docket4x2')
from lplevels import *
c = Cert(open(sys.argv[1]).read())
feats = sys.argv[2].split(',')
nlev = int(sys.argv[3]) if len(sys.argv) > 3 else 1
FL = std_feats(c.kl, c.n, c.dl, set(feats)); FR = std_feats(c.kr, c.n, c.dr, set(feats))
live = c.transitions()
for _ in range(nlev):
    got = build_level(c, live, FL, FR)
    if not got: break
    lev, st = got
    live = [t for t in live if fall(lev, t) != 'S']
print(len(live), 'live')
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
adj = {}
for t in live: adj.setdefault(t[1], []).append(t)
# shortest cycle through each node (BFS), report a few distinct short ones
seen = set(); found = []
for s0 in sorted(adj):
    prev = {s0: None}; dq = deque([s0]); hit = None
    while dq and hit is None:
        u = dq.popleft()
        for t in adj.get(u, []):
            v = t[2]
            if v == s0: hit = (u, t); break
            if v not in prev: prev[v] = (u, t); dq.append(v)
    if hit:
        path = [hit[1]]; u = hit[0]
        while prev[u] is not None:
            pu, pt = prev[u]; path.append(pt); u = pu
        path.reverse()
        key = frozenset(t[1] for t in path)
        if key not in seen:
            seen.add(key); found.append(path)
found.sort(key=len)
for path in found[:int(sys.argv[4]) if len(sys.argv) > 4 else 8]:
    print('cycle of', len(path), ':', ' '.join(('R' if t[0] else 'L') for t in path))
    for t in path:
        a, q, s, b = c.decode(t[1])
        print('    (%d,%s,%d,%d) %s' % (a, chr(65+q), s, b, ex(t[1])))
