#!/usr/bin/env python3
"""T10: is the exempt set acyclic in the class graph outside the closed set?

For side automata given as step functions, gets the product with the closed set from
`utmost rank --sweep` (its partial line; the levels are not used), builds the class graph
between classes outside the closed set, marks E = B or D on a blank with the right half blank
(right moves off the tape's end), and reports the E transitions that lie inside a strongly
connected component. None means a count g (Descent.lean) exists over these automata.

    scc.py LEFT RIGHT [--time S]
"""
import argparse, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
C6 = os.path.join(HERE, '..', 'counters6')
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, C6)
sys.path.insert(0, os.path.join(HERE, '..', 'counters5'))
import lplevels as LPL
from t15lp import project
import f6, t10run as TR, front as FR6
import reach


def sccs(nodes, adj):
    idx = {}; low = {}; on = set(); st = []; comp = {}; c = [0]; k = [0]
    sys.setrecursionlimit(1000000)
    for v0 in nodes:
        if v0 in idx:
            continue
        stack = [(v0, iter(adj.get(v0, ())))]
        idx[v0] = low[v0] = k[0]; k[0] += 1; st.append(v0); on.add(v0)
        while stack:
            v, it = stack[-1]
            nxt = next(it, None)
            if nxt is not None:
                w = nxt
                if w not in idx:
                    idx[w] = low[w] = k[0]; k[0] += 1; st.append(w); on.add(w)
                    stack.append((w, iter(adj.get(w, ()))))
                elif w in on:
                    low[v] = min(low[v], idx[w])
            else:
                stack.pop()
                if stack:
                    u = stack[-1][0]; low[u] = min(low[u], low[v])
                if low[v] == idx[v]:
                    while True:
                        w = st.pop(); on.discard(w); comp[w] = c[0]
                        if w == v:
                            break
                    c[0] += 1
    return comp


def analyse(c, lst, pl, show=12):
    trans = c.transitions()
    adj = {}
    for t in trans:
        adj.setdefault(t[1], set()).add(t[2])
    nodes = sorted({t[1] for t in trans} | {t[2] for t in trans})
    comp = sccs(nodes, adj)
    E = []
    for t in trans:
        right, src, dst, near, far = t
        a, q, s, b = c.decode(src)
        if right and q in (1, 3) and s == 0 and b == 0:
            E.append(t)
    bad = [t for t in E if comp[t[1]] == comp[t[2]]]
    size = {}
    for v, k in comp.items():
        size[k] = size.get(k, 0) + 1
    print('%d x %d classes, %d transitions, %d E, %d E inside an SCC (sizes %s)' % (
        c.kl, c.kr, len(trans), len(E), len(bad), sorted({size[comp[t[1]]] for t in bad})))
    for t in bad[:show]:
        a, q, s, b = c.decode(t[1])
        print('   ', 'ABCD'[q], s, 'left', lst[pl[a]] if lst else a)
    return bad, comp


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('left'); ap.add_argument('right'); ap.add_argument('--time', default='2')
    a = ap.parse_args()
    lst, ldd = LEFT[a.left](); rst, rdd = RIGHT[a.right]()
    line = TR.sweep(ldd, rdd, a.time, None)
    c = LPL.Cert(line)
    pl = project(c.kl, c.dl, ldd)
    analyse(c, lst, pl)


def left_win(k):
    return lambda: f6.build_auto(lambda s, x: (s[0] or x, s[1][1:] + (x,)), (0, (0,) * k))


LEFT = {'w2': left_win(2), 'w3': left_win(3), 'w5': left_win(5), 'f6': lambda: f6.left_auto(2),
        'fr': lambda: FR6.left_auto(2)}
RIGHT = {'w3': lambda: f6.right_auto(3), 'reach': lambda: reach.right_auto(3)}

if __name__ == '__main__':
    main()


def cycle(c, t, adj, comp):
    """Shortest path from t's target back to its source inside the SCC (BFS)."""
    from collections import deque
    src, dst = t[1], t[2]
    prev = {dst: None}; dq = deque([dst])
    while dq:
        v = dq.popleft()
        if v == src:
            break
        for w in adj.get(v, ()):
            if w not in prev and comp.get(w) == comp[src]:
                prev[w] = v; dq.append(w)
    path = []; v = src
    while v is not None:
        path.append(v); v = prev[v]
    return [src] + path[::-1]
