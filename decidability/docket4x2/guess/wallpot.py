"""Is the count of walls (adjacent equal cells) plus a potential on a window of radius r round the
head non-increasing at every step, in the interior of the tape? Context graph: (state, window);
edge weight = change in walls; a positive-weight cycle means no such potential."""
import sys, itertools
from sim import parse
spec = sys.argv[1]; r = int(sys.argv[2]); T = parse(spec)
def walls_delta(win, w):
    # win: cells pos-r..pos+r, head at index r; writing w at r
    c = r
    old = (win[c-1] == win[c]) + (win[c] == win[c+1])
    new = (win[c-1] == w) + (w == win[c+1])
    return new - old
nodes = []
edges = []
for q in range(4):
    for win in itertools.product((0, 1), repeat=2*r+1):
        a = T[(q, win[r])]
        if a is None: continue
        w, d, q2 = a
        dw = walls_delta(win, w)
        nw = list(win); nw[r] = w
        for x in (0, 1):
            if d == 1: nwin = tuple(nw[1:]) + (x,)
            else: nwin = (x,) + tuple(nw[:-1])
            if T[(q2, nwin[r])] is None:  # next step halts: no constraint beyond
                pass
            edges.append(((q, win), (q2, nwin), dw))
# max-weight cycle detection via Bellman-Ford on negated weights (longest path relaxations)
ns = sorted({e[0] for e in edges} | {e[1] for e in edges})
ix = {v: i for i, v in enumerate(ns)}
dist = [0.0] * len(ns)
for it in range(len(ns) + 1):
    ch = False
    for u, v, wgt in edges:
        if dist[ix[u]] + wgt > dist[ix[v]] + 1e-9:
            dist[ix[v]] = dist[ix[u]] + wgt; ch = True
    if not ch: break
print('nodes', len(ns), 'edges', len(edges), 'converged' if not ch else 'POSITIVE CYCLE')
if not ch:
    # potential phi = -dist works: walls + phi non-increasing. Count strict edges.
    strict = sum(1 for u, v, wgt in edges if dist[ix[u]] + wgt < dist[ix[v]] - 1e-9 or wgt + dist[ix[u]] - dist[ix[v]] < -1e-9)
    print('edges where walls+phi falls strictly:', strict)
