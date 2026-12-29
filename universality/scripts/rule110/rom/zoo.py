"""Item 1 over the whole B family: every two-member B-speed packet of
B, Bw2, Bw10, Bbar (members 0..R cells apart, every relative phase) and the
single compacts, against one Ebar in every class, then the closure under
the left-moving products.  An outcome is *keep* when exactly one Ebar
survives and every other product is a left-mover or a right-mover; its
right-movers are *crossable* when each is A or Aw12 (the only A-speed
objects that cross an Ebar in some class; Aw4 and A~w10 cross none).

Prints a summary: per packet, its outcomes; then the Ebar-keeping graph's
strongly connected part and which of its cycles emit only crossable data.

python3 zoo.py R [maxpk]
"""
import os
import sys
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib                    # noqa: E402
import st                      # noqa: E402
from rlib import LIB, phi, Lval   # noqa: E402

MEMBERS = ['B', 'Bw2', 'Bw10', 'Bbar']
CROSSABLE = {'A', 'Aw12'}


def pairs(R):
    """Two-member packets [(X, (0,0)), (Y, vY)], Y's core 1..R cells right
    of X's at a common time, every ether-consistent relative phase."""
    out = []
    for X in MEMBERS:
        for Y in MEMBERS:
            GY = LIB[Y]
            t = 40
            aX, bX = st.core_at(X, (0, 0), t)
            lpY = (st.left_phase(X, (0, 0)) + LIB[X].width) % 14
            for vt in range(GY.p):
                for vx in range(-200, 300):
                    vY = (vt, vx)
                    if st.left_phase(Y, vY) != lpY:
                        continue
                    aY, bY = st.core_at(Y, vY, t)
                    if bX + 1 <= aY <= bX + R:
                        out.append([(X, (0, 0)), (Y, vY)])
    return out


def classify(vE, out):
    Lm, E, R, U = rlib.split(out)
    eb = [v for n, v in E if n == 'Ebar']
    other = [n for n, v in E if n != 'Ebar'] + [n for n, v in U]
    if len(eb) != 1 or other:
        return 'dead', Lm, [n for n, v in R], None
    d = (eb[0][0] - vE[0], eb[0][1] - vE[1])
    rn = [n for n, v in R]
    kind = 'keep-x' if all(n in CROSSABLE for n in rn) else 'keep'
    return kind, Lm, rn, (Lval(d), phi(d) % 84)


def stable_alone(pk, T=200):
    """Is the packet a stable configuration on its own (members unchanged
    after T steps)?"""
    t0 = max(v[0] for n, v in pk) + 10
    try:
        f = rlib.slib.Field(pk, t0, margin=2 * T + 400, minsep=1)
    except ValueError:
        return False
    f.run(T)
    return bool(rlib.slib.matches(f, pk))


if __name__ == '__main__':
    R = int(sys.argv[1])
    maxpk = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    seeds = [[(m, (0, 0))] for m in MEMBERS] + pairs(R)
    seeds = [s for s in seeds if len(s) == 1 or stable_alone(s)]
    names = {}
    order = []
    queue = list(seeds)
    graph = defaultdict(list)
    tally = defaultdict(int)
    while queue and len(names) < maxpk:
        pk = queue.pop(0)
        try:
            key = rlib.packet_key(pk)
        except ValueError:
            continue
        if key in names:
            continue
        nm = 'P%d' % len(names)
        names[key] = nm
        order.append((nm, pk))
        try:
            seen = rlib.vs_ebar(pk)
        except (ValueError, AssertionError, RuntimeError) as e:
            print(nm, 'error', e)
            continue
        line = []
        for c, (vE, out, ok) in sorted(seen.items()):
            if not ok:   # rerun this class longer before giving up
                items = [('Ebar', vE)] + list(pk)
                out, ok = rlib.catalog.collide(items, 4000, check=1500)
            kind, Lm, rn, dd = classify(vE, out)
            if not ok:
                kind = 'unsettled-' + kind
            tally[kind] += 1
            nxt = None
            if Lm and kind.startswith('keep'):
                try:
                    k2 = rlib.packet_key(Lm)
                    if k2 not in names:
                        queue.append(Lm)
                    nxt = k2
                except ValueError:
                    nxt = None
            graph[key].append((c, kind, nxt, rn, dd, [n for n, v in Lm]))
            line.append('%s:%s' % (kind, ' '.join(rn) or '-'))
        print('%-5s %-30s %s' % (nm, ' '.join('%s%s' % (n, '' if i == 0 else '@%d,%d' % v) for i, (n, v) in enumerate(pk)),
                                 ' | '.join(line)), flush=True)
    print('tally', dict(tally))
    # cycles: strongly connected components of the keep and keep-x graphs
    for want in (('keep-x',), ('keep-x', 'keep'), ('keep-x', 'keep', 'noAw4')):
        def ok_edge(kind, rn):
            return kind in want and not ('noAw4' in want and 'Aw4' in rn)
        adj = defaultdict(set)
        for key, edges in graph.items():
            for c, kind, nxt, rn, dd, lm in edges:
                if ok_edge(kind, rn) and nxt in graph:
                    adj[key].add(nxt)
        idx, low, onst, st_, comps = {}, {}, set(), [], []
        cnt = [0]

        def sc(v):
            idx[v] = low[v] = cnt[0]
            cnt[0] += 1
            st_.append(v)
            onst.add(v)
            for w in adj[v]:
                if w not in idx:
                    sc(w)
                    low[v] = min(low[v], low[w])
                elif w in onst:
                    low[v] = min(low[v], idx[w])
            if low[v] == idx[v]:
                comp = []
                while True:
                    w = st_.pop()
                    onst.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                comps.append(comp)
        for v in list(graph):
            if v not in idx:
                sc(v)
        cyc = [c for c in comps if len(c) > 1 or (c[0] in adj[c[0]])]
        print('cycles using %s: %s' % ('+'.join(want), [sorted(names[k] for k in c) for c in cyc]))
        if not cyc:
            # longest path (in Ebars kept) in the acyclic graph, and its data
            memo = {}

            def lp(v):
                if v in memo:
                    return memo[v]
                best = (0, [])
                for key, edges in [(v, graph.get(v, []))]:
                    for c, kind, nxt, rn, dd, lm in edges:
                        if ok_edge(kind, rn):
                            sub = lp(nxt) if nxt in graph else (0, [])
                            cand = (1 + sub[0], [(names[v], c, ' '.join(rn) or '-')] + sub[1])
                            if cand[0] > best[0]:
                                best = cand
                memo[v] = best
                return best
            top = max((lp(v) for v in graph), key=lambda z: z[0])
            print('  longest path: %d Ebars kept: %s' % (top[0], top[1]))
            for m in MEMBERS:
                k0 = rlib.packet_key([(m, (0, 0))])
                print('  from %s: %d' % (m, lp(k0)[0]))
    # Ebar-keeping graph restricted to keys we expanded
    print('\nEbar-keeping transitions between expanded packets:')
    for key, edges in graph.items():
        for c, kind, nxt, rn, dd, lm in edges:
            if kind.startswith('keep'):
                print('  %s %s -> %s  data %s  dEbar %s %s' % (
                    names[key], c, names.get(nxt, '[%s]' % ' '.join(lm) if lm else '(none)'),
                    ' '.join(rn) or '-', dd, kind))
